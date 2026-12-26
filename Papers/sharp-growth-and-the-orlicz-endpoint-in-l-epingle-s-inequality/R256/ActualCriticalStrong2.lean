import R256.ActualAtomStrong2
import R256.ActualSimpleLabels
import R256.ActualAtomProjectionError
import R256.ActualFiniteLuxL2

/-! Actual arbitrary discrete filtration, finite-horizon strong L²
at the critical Luxemburg gauge, via genuine finite measurable
simple approximation of each conditional mean and exact atom tree
receivers. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actualAtom_prefix_measurable {α:Type*} [Fintype α] [DecidableEq α]
    (p:Ω→List α) (k:ℕ) (hp:∀ x,k≤(p x).length)
    (hA:∀ w,MeasurableSet (actualAtom p w)) (F:List α→H) :
    Measurable (fun x=>F ((p x).take k)) := by
  rw [actualAtom_prefix_eq_sum p k hp F]
  exact Finset.measurable_sum _ (fun w _=>measurable_const.indicator (hA w.val))

theorem actual_condExp_finite_simple_receiver (μ:Measure Ω) [IsFiniteMeasure μ] [Nonempty Ω]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:MemLp f 2 μ) (N:ℕ)
    {ε:ℝ} (hε:0<ε) :
    ∃ z:ℕ→Ω→H,
      (∀ k,Measurable (z k)) ∧ (∀ k≤N,MemLp (z k) 2 μ) ∧
      (∀ k≤N,(∫ x,‖μ[f|filt k] x-z k x‖^2 ∂μ)≤4*ε^2) ∧
      (∫ x,(finiteLuxReal (fun k=>z k x) N)^2 ∂μ)≤binaryCriticalD*∫ x,‖f x‖^2 ∂μ := by
  have hex (i:Fin (N+1)) :
      ∃ g:@SimpleFunc Ω (filt i.val) H,
        MemLp (@SimpleFunc.toFun Ω (filt i.val) H g) 2 μ ∧
          (∫ x,‖μ[f|filt i.val] x-@SimpleFunc.toFun Ω (filt i.val) H g x‖^2 ∂μ)≤ε^2 :=
    actual_condExp_simple_L2_approx μ (filt i.val) (filt.le i.val) f hf hε
  choose g hg using hex
  let α:=SimpleLabel (m:=fun k=>filt k) g
  letI : Fintype α := inferInstance
  letI : DecidableEq α := Classical.decEq _
  let p := simpleLabelPath (m:=fun k=>filt k) g
  have hp (x:Ω) : (p x).length=N+1 := simpleLabelPath_length (m:=fun k=>filt k) g x
  have hA (w:List α) : MeasurableSet (actualAtom p w) := by
    by_cases h:w.length≤N+1
    · exact filt.le N _ (simpleLabelAtom_measurable (m:=fun k=>filt k) g (fun _ _ h=>filt.mono h) N le_rfl w h)
    · have H:actualAtom p w=∅ := by
        ext x
        simp only [actualAtom,mem_setOf_eq,mem_empty_iff_false,iff_false]
        intro he
        have HH:=congrArg List.length he
        rw [List.length_take,hp] at HH
        omega
      rw [H]
      exact MeasurableSet.empty
  let z := fun k x=>actualAtomMean μ p f ((p x).take (min k N+1))
  have hz (k:ℕ) : Measurable (z k) :=
    actualAtom_prefix_measurable p (min k N+1) (fun x=>by rw [hp]; omega) hA _
  have hzLp (k:ℕ) (hk:k≤N) : MemLp (z k) 2 μ :=
    actualAtomMean_memLp μ p (min k N+1) (fun x=>by rw [hp]; omega) hA f
  have hErr (k:ℕ) (hk:k≤N) : (∫ x,‖μ[f|filt k] x-z k x‖^2 ∂μ)≤4*ε^2 := by
    let i:Fin (N+1):=⟨k,by omega⟩
    let b:=adaptedSimpleValue (m:=fun k=>filt k) g i
    have hbLp:MemLp b 2 μ := (hg i).1
    have hbErr : (∫ x,‖μ[f|filt k] x-b x‖^2 ∂μ)≤ε^2 := (hg i).2
    have hAm (x:Ω) : MeasurableSet[filt k] (actualAtom p ((p x).take (k+1))) := by
      apply simpleLabelAtom_measurable (m:=fun k=>filt k) g (fun _ _ h=>filt.mono h) k hk
      exact List.length_take_le _ _
    have hc (x y:Ω) (hy:y∈actualAtom p ((p x).take (k+1))) : b y=b x :=
      simpleLabelAt_constant_on_prefix (m:=fun k=>filt k) g i x y hy
    have H := actual_atom_projection_error μ p (k+1) (fun x=>by rw [hp]; omega) hA
      (filt k) (filt.le k) hAm f b hf hbLp hc
    have H' : (∫ x,‖μ[f|filt k] x-z k x‖^2 ∂μ)=
        ∫ x,‖actualAtomMean μ p f ((p x).take (k+1))-μ[f|filt k] x‖^2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by simp only [z,min_eq_left hk]; rw [norm_sub_rev])
    rw [H']
    exact H.trans (mul_le_mul_of_nonneg_left hbErr (by norm_num))
  let y:= fun k x=>actualAtomMean μ p f ((p x).take (min k (N+1)))
  let a0:α:=simpleLabelAt (m:=fun k=>filt k) g ⟨0,by omega⟩ (Classical.choice (inferInstance:Nonempty Ω))
  have hy (k:ℕ) : Measurable (y k) :=
    actualAtom_prefix_measurable p (min k (N+1)) (fun x=>by rw [hp]; exact min_le_right _ _) hA _
  have hyLp (k:ℕ) (hk:k≤N+1) : MemLp (y k) 2 μ :=
    actualAtomMean_memLp μ p (min k (N+1)) (fun x=>by rw [hp]; exact min_le_right _ _) hA f
  have hyInt : Integrable (fun x=>(finiteLuxReal (fun k=>y k x) (N+1))^2) μ :=
    (memLp_two_iff_integrable_sq (finiteLuxReal_memLp μ y (N+1) hy hyLp).1).mp (finiteLuxReal_memLp μ y (N+1) hy hyLp)
  have hzInt : Integrable (fun x=>(finiteLuxReal (fun k=>z k x) N)^2) μ :=
    (memLp_two_iff_integrable_sq (finiteLuxReal_memLp μ z N hz hzLp).1).mp (finiteLuxReal_memLp μ z N hz hzLp)
  have hyBound := actual_atom_strong2 μ p (N+1) hp hA a0 f hf
  have hYE : (∫ x,(finiteLuxReal (fun k=>y k x) (N+1))^2 ∂μ)=
      ∫ x,(finiteLuxReal (fun k=>actualAtomMean μ p f ((p x).take k)) (N+1))^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [] with x
    unfold finiteLuxReal
    rw [discreteIntervalLux_congr_on orliczPsi _ _ (a:=0) (b:=N+1)]
    intro k hk
    simp [y,min_eq_left hk.2]
  have hZY (x:Ω) : finiteLuxReal (fun k=>z k x) N≤finiteLuxReal (fun k=>y k x) (N+1) := by
    unfold finiteLuxReal
    apply ENNReal.toReal_mono (finiteLux_ne_top _ _)
    apply actual_discreteLux_subsequence_le _ _ (fun k=>k+1) N (N+1)
    · intro i j hij; change i+1<j+1; omega
    · intro k hk; omega
    · intro k hk
      simp [z,y,min_eq_left hk,min_eq_left (show k+1≤N+1 by omega)]
  have hzBound := integral_mono_ae hzInt hyInt
    (Eventually.of_forall (fun x=>pow_le_pow_left₀ (finiteLuxReal_nonneg _ _) (hZY x) 2))
  rw [hYE] at hzBound
  exact ⟨z,hz,hzLp,hErr,hzBound.trans hyBound⟩

theorem actual_critical_strong2_finite_real (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) (f:Ω→H) (hf:MemLp f 2 μ) (N:ℕ) :
    (∫ x,(finiteLuxReal (fun k=>μ[f|filt k] x) N)^2 ∂μ)≤
      binaryCriticalD*∫ x,‖f x‖^2 ∂μ := by
  rcases isEmpty_or_nonempty Ω with h|h
  · letI : IsEmpty Ω:=h
    rw [integral_of_isEmpty,integral_of_isEmpty,mul_zero]
  · letI : Nonempty Ω:=h
    let M := fun k=>μ[f|filt k]
    have hM (k:ℕ) : Measurable (M k) := (stronglyMeasurable_condExp.mono (filt.le k)).measurable
    have hMLp (k:ℕ) (hk:k≤N) : MemLp (M k) 2 μ := hf.condExp
    let U:=fun x=>finiteLuxReal (fun k=>M k x) N
    have hU2 := finiteLuxReal_memLp μ M N hM hMLp
    have hUi:Integrable (fun x=>(U x)^2) μ := (memLp_two_iff_integrable_sq hU2.1).mp hU2
    apply actual_remove_two_error_parameters _ _ (16*(N:ℝ)^2)
    intro η hη ε hε
    obtain ⟨z,hz,hzLp,herr,hzb⟩ := actual_condExp_finite_simple_receiver μ filt f hf N hε
    let V:=fun x=>finiteLuxReal (fun k=>z k x) N
    have hV2 := finiteLuxReal_memLp μ z N hz hzLp
    have hVi:Integrable (fun x=>(V x)^2) μ := (memLp_two_iff_integrable_sq hV2.1).mp hV2
    have hUV:Integrable (fun x=>(U x-V x)^2) μ :=
      (memLp_two_iff_integrable_sq (hU2.sub hV2).1).mp (hU2.sub hV2)
    have Hdiff := finiteLuxReal_diff_sq_integral μ M z N hM hz hMLp hzLp
      (e:=4*ε^2) (by positivity) herr
    have H := integral_mono_ae hUi ((hVi.const_mul (1+η)).add (hUV.const_mul (1+η⁻¹)))
      (Eventually.of_forall (fun x=>actual_square_with_error (U x) (V x) η hη))
    change (∫ x,U x^2 ∂μ)≤∫ x,(1+η)*V x^2+(1+η⁻¹)*(U x-V x)^2 ∂μ at H
    have heq : (∫ x,(1+η)*V x^2+(1+η⁻¹)*(U x-V x)^2 ∂μ)=
      (∫ x,(1+η)*V x^2 ∂μ)+(∫ x,(1+η⁻¹)*(U x-V x)^2 ∂μ) := integral_add (hVi.const_mul _) (hUV.const_mul _)
    rw [heq,integral_const_mul,integral_const_mul] at H
    change (∫ x,V x^2 ∂μ)≤_ at hzb
    change (∫ x,(U x-V x)^2 ∂μ)≤_ at Hdiff
    apply H.trans
    have H' := add_le_add (mul_le_mul_of_nonneg_left hzb (by positivity : 0≤1+η))
      (mul_le_mul_of_nonneg_left Hdiff (by positivity : 0≤1+η⁻¹))
    exact H'.trans_eq (by ring)

end
end R256.Actual
