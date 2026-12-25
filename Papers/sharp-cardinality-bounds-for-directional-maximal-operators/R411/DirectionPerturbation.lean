import R411.MikhlinSharpChart
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Dominated convergence of uniformly bounded actual Fourier symbols on
every completed L² input, without smoothness in the frequency variable. -/
theorem actualMultiplier_tendsto_of_symbols {n : ℕ} (m : ℕ→ActualSymbol n)
    (m₀ : ActualSymbol n) (A : ℝ) (hA : 0≤A)
    (hM : ∀ j,(m j).C≤A) (hM₀ : m₀.C≤A)
    (hconv : ∀ᵐ ξ : DVec n ∂volume,Tendsto (fun j=>(m j).m ξ) atTop (nhds (m₀.m ξ)))
    (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (m j) u) atTop
      (nhds (actualFourierMultiplier m₀ u)) := by
  let U := actualFourierL2 n u
  let F (j : ℕ) (ξ : DVec n) := ‖((m j).m ξ-m₀.m ξ)*U ξ‖ₑ^2
  let B (ξ : DVec n) := ENNReal.ofReal ((2*A)^2)*‖U ξ‖ₑ^2
  have hF (j : ℕ) : Measurable (F j) := by
    unfold F
    exact (((m j).measurable.sub m₀.measurable).mul (Lp.stronglyMeasurable U).measurable).enorm.pow_const 2
  have hB (j : ℕ) : F j≤ᵐ[volume] B := by
    filter_upwards [] with ξ
    unfold F B
    have h: ‖(m j).m ξ-m₀.m ξ‖≤2*A :=
      (norm_sub_le _ _).trans (by linarith [(m j).bound ξ,m₀.bound ξ,hM j,hM₀])
    rw [enorm_mul,mul_pow,ENNReal.ofReal_pow (by positivity)]
    apply mul_le_mul_right'
    apply pow_le_pow_left'
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal h
  have hb : (∫⁻ ξ,B ξ)≠⊤ := by
    unfold B
    rw [lintegral_const_mul _ ((Lp.stronglyMeasurable U).measurable.enorm.pow_const 2),← actualL2_norm_sq_energy]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hFconv : ∀ᵐ ξ : DVec n ∂volume,Tendsto (fun j=>F j ξ) atTop (nhds 0) := by
    filter_upwards [hconv] with ξ hx
    have H := ENNReal.Tendsto.pow (n:=2) ((hx.sub (tendsto_const_nhds (x:=m₀.m ξ))).mul (tendsto_const_nhds (x:=U ξ))).enorm
    simpa [F] using H
  have HH := tendsto_lintegral_of_dominated_convergence B hF hB hb hFconv
  have he (j : ℕ) : (∫⁻ ξ,F j ξ) =
      ENNReal.ofReal (‖actualFourierMultiplier (m j) u-actualFourierMultiplier m₀ u‖^2) := by
    rw [← (actualFourierL2 n).norm_map,actualL2_norm_sq_energy,map_sub]
    apply lintegral_congr_ae
    filter_upwards [Lp.coeFn_sub (actualFourierL2 n (actualFourierMultiplier (m j) u))
      (actualFourierL2 n (actualFourierMultiplier m₀ u)),
      actualFourierMultiplier_freq_ae (m j) u,actualFourierMultiplier_freq_ae m₀ u] with ξ h1 h2 h3
    change F j ξ=‖((actualFourierL2 n (actualFourierMultiplier (m j) u))-(actualFourierL2 n (actualFourierMultiplier m₀ u))) ξ‖ₑ^2
    rw [h1,Pi.sub_apply,h2,h3]
    simp only [F,U,sub_mul]
  simp_rw [he] at HH
  simp only [lintegral_zero] at HH
  have HR := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp HH
  have HR' : Tendsto (fun j=>‖actualFourierMultiplier (m j) u-actualFourierMultiplier m₀ u‖^2) atTop (nhds 0) := by
    simpa [Function.comp_def,ENNReal.toReal_ofReal (sq_nonneg _)] using HR
  have HR'' := (Real.continuous_sqrt.tendsto 0).comp HR'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using HR''

/-- Continuity of the genuine direction-dependent Mikhlin-symbol family
at every nonzero direction. The zero-frequency hyperplane has measure zero. -/
theorem actualMikhlin_direction_tendsto {n : ℕ} (A : ℝ) (m : ℝ→ℂ)
    (hm : ActualMikhlinCondition n A m) (v : ℕ→DVec n) (v₀ : DVec n)
    (hv₀ : v₀≠0) (hv : Tendsto v atTop (nhds v₀)) (u : ActualL2 n) :
    Tendsto (fun j=>actualFourierMultiplier (actualMikhlinSymbol A m hm (v j)) u)
      atTop (nhds (actualFourierMultiplier (actualMikhlinSymbol A m hm v₀) u)) := by
  apply actualMultiplier_tendsto_of_symbols _ _ A (ActualSymbol.C_nonneg (actualMikhlinSymbol A m hm v₀)) (fun j=>le_rfl) le_rfl _ u
  filter_upwards [actual_inner_ne_zero_ae hv₀] with ξ hξ
  have hT : Tendsto (fun j=>inner ℝ ξ (v j)) atTop (nhds (inner ℝ ξ v₀)) :=
    ((continuous_const.inner continuous_id).tendsto v₀).comp hv
  have h0 : ∀ᶠ j in atTop,inner ℝ ξ (v j)≠0 :=
    hT.eventually (eventually_ne_nhds hξ)
  have hC : ContinuousAt m (inner ℝ ξ v₀) := by
    rcases lt_or_gt_of_ne hξ with hneg|hpos
    · exact (hm.2.2.1.continuousOn _ hneg).continuousAt (Iio_mem_nhds hneg)
    · exact (hm.2.1.continuousOn _ hpos).continuousAt (Ioi_mem_nhds hpos)
  have HH := hC.tendsto.comp hT
  change Tendsto (fun j=>if inner ℝ ξ (v j)=0 then 0 else m (inner ℝ ξ (v j))) atTop
    (nhds (if inner ℝ ξ v₀=0 then 0 else m (inner ℝ ξ v₀)))
  rw [if_neg hξ]
  exact HH.congr' (h0.mono fun j hj=>by change m (inner ℝ ξ (v j))=if inner ℝ ξ (v j)=0 then 0 else m (inner ℝ ξ (v j)); rw [if_neg hj])


lemma actualOutputLp_two_eLpNorm {n : ℕ} (f : DVec n→ℝ≥0∞) :
    actualOutputLp 2 f=eLpNorm f 2 volume := by
  rw [actualOutputLp,eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,enorm_eq_self]

/-- Stability of any finite genuine L² maximal-family inequality under
componentwise L² convergence; labels, including duplicated directions,
are not collapsed. -/
theorem actualFamily_bound_closed {n : ℕ} {Q : Type*} [Fintype Q]
    (F : ℕ→Q→ActualL2 n) (F₀ : Q→ActualL2 n)
    (hF : ∀ a,Tendsto (fun j=>F j a) atTop (nhds (F₀ a)))
    (K : ℝ≥0∞) (hK : ∀ j,actualOutputLp 2 (actualFamilyMax (F j))≤K) :
    actualOutputLp 2 (actualFamilyMax F₀)≤K := by
  let e (j : ℕ) (a : Q) (x : DVec n) := ‖(F₀ a-F j a) x‖ₑ
  have heM (j : ℕ) (a : Q) : Measurable (e j a) :=
    (Lp.stronglyMeasurable (F₀ a-F j a)).measurable.enorm
  have hB (j : ℕ) : ∀ᵐ x : DVec n ∂volume,
      actualFamilyMax F₀ x≤actualFamilyMax (F j) x+∑ a : Q,e j a x := by
    filter_upwards [ae_all_iff.mpr (fun a : Q=>Lp.coeFn_sub (F₀ a) (F j a))] with x hx
    unfold actualFamilyMax
    apply iSup_le
    intro a
    calc
      ‖F₀ a x‖ₑ ≤ ‖F j a x‖ₑ + e j a x := by
        change ‖F₀ a x‖ₑ≤‖F j a x‖ₑ+‖(F₀ a-F j a) x‖ₑ
        rw [hx a,Pi.sub_apply]
        calc
          _ = ‖F j a x+(F₀ a x-F j a x)‖ₑ := by congr 1; abel
          _ ≤ _ := enorm_add_le (F j a x) (F₀ a x-F j a x)
      _ ≤ _ := add_le_add (le_iSup (fun a : Q=>‖F j a x‖ₑ) a)
        (Finset.single_le_sum (f:=fun b : Q=>e j b x) (fun _ _=>zero_le _) (Finset.mem_univ a))
  have hBound (j : ℕ) : actualOutputLp 2 (actualFamilyMax F₀)≤
      K+∑ a : Q,ENNReal.ofReal ‖F₀ a-F j a‖ := by
    let s : DVec n→ℝ≥0∞ := ∑ a : Q,e j a
    have heq : s=(fun x=>∑ a : Q,e j a x) := by funext x; simp only [s,Finset.sum_apply]
    have hs : Measurable s := by rw [heq]; exact Finset.measurable_sum Finset.univ (fun a _=>heM j a)
    have hsum : actualOutputLp 2 s≤∑ a : Q,ENNReal.ofReal ‖F₀ a-F j a‖ := by
      rw [actualOutputLp_two_eLpNorm]
      unfold s
      have H : eLpNorm (∑ a : Q,e j a) 2 volume≤∑ a : Q,eLpNorm (e j a) 2 volume :=
        eLpNorm_sum_le (μ:=volume) (p:=2) (f:=e j) (s:=Finset.univ)
          (fun a _=>(heM j a).aestronglyMeasurable) (by norm_num)
      refine H.trans ?_
      apply Finset.sum_le_sum
      intro a _
      rw [← actualOutputLp_two_eLpNorm]
      exact le_of_eq (actualSingle_outputLp (F₀ a-F j a))
    have Hmono : actualOutputLp 2 (actualFamilyMax F₀)≤actualOutputLp 2 (actualFamilyMax (F j)+s) := by
      unfold actualOutputLp
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      apply lintegral_mono_ae
      filter_upwards [hB j] with x hx
      have H : actualFamilyMax F₀ x≤(actualFamilyMax (F j)+s) x := by
        simpa only [Pi.add_apply,s,Finset.sum_apply] using hx
      exact ENNReal.rpow_le_rpow H (by norm_num)
    have Hadd : actualOutputLp 2 (actualFamilyMax (F j)+s)≤actualOutputLp 2 (actualFamilyMax (F j))+actualOutputLp 2 s :=
      ENNReal.lintegral_Lp_add_le (actualFamilyMax_measurable (F j)).aemeasurable hs.aemeasurable (by norm_num)
    exact Hmono.trans (Hadd.trans (add_le_add (hK j) hsum))
  have hD (a : Q) : Tendsto (fun j=>ENNReal.ofReal ‖F₀ a-F j a‖) atTop (nhds 0) := by
    have H := ((tendsto_const_nhds (x:=F₀ a)).sub (hF a)).norm
    exact by simpa using ENNReal.tendsto_ofReal H
  have hS := tendsto_finset_sum Finset.univ (fun a _=>hD a)
  have hS' : Tendsto (fun j=>K+∑ a : Q,ENNReal.ofReal ‖F₀ a-F j a‖) atTop (nhds K) := by
    simpa using (tendsto_const_nhds (x:=K)).add hS
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hS' (Eventually.of_forall hBound)

/-- Genuine generic-direction removal for the Mikhlin maximal family.
The generic receiver may depend on every labelled point, but its norm
constant is uniform. This lemma does not assert a geometric partition
exists. -/
theorem actualMikhlin_family_direction_limit {n : ℕ} {Q : Type*} [Fintype Q]
    (v : ℕ→Q→DVec n) (v₀ : Q→DVec n) (hv₀ : ∀ a,v₀ a≠0)
    (hv : ∀ a,Tendsto (fun j=>v j a) atTop (nhds (v₀ a)))
    (A : ℝ) (m : Q→ℝ→ℂ) (hm : ∀ a,ActualMikhlinCondition n A (m a))
    (u : ActualL2 n) (K : ℝ≥0∞)
    (hK : ∀ j,actualOutputLp 2 (fun x=>⨆ a : Q,
      ‖actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v j a)) u x‖ₑ)≤K) :
    actualOutputLp 2 (fun x=>⨆ a : Q,
      ‖actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v₀ a)) u x‖ₑ)≤K :=
  actualFamily_bound_closed
    (fun j a=>actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v j a)) u)
    (fun a=>actualFourierMultiplier (actualMikhlinSymbol A (m a) (hm a) (v₀ a)) u)
    (fun a=>actualMikhlin_direction_tendsto A (m a) (hm a) (fun j=>v j a) (v₀ a) (hv₀ a) (hv a) u)
    K hK

end
end R411
