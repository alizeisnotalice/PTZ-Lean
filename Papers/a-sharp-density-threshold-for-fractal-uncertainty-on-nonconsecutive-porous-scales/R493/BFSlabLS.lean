import R493.BFMomentEnergy
import R493.BFGeometry
import R493.LSChoice
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

lemma thickSampling_real {d : ℕ} (S : Set (DVec d)) (ν R : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) (hR : 0 < R)
    (hPor : LinePorous S ν R) (x e : DVec d) (he : ‖e‖=1) :
    let W := {τ : ℝ | x+τ•e ∈ capSamplingSet S ν R}
    ν/4*R≤volume.real (W∩Set.Icc 0 R) := by
  dsimp only
  let W := {τ : ℝ | x+τ•e ∈ capSamplingSet S ν R}
  have hh := sampling_line_thick S ν R hν hν' hR hPor x e he 0
  simp only [zero_add] at hh
  have hm : volume (W∩Set.Ico 0 R) ≤ volume (W∩Set.Icc 0 R) :=
    measure_mono (Set.inter_subset_inter_right W Set.Ico_subset_Icc_self)
  have hf : volume (W∩Set.Icc 0 R)≠⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (measure_mono Set.inter_subset_right)
  have hh' : ENNReal.ofReal (ν/4*R) ≤ volume (W∩Set.Icc 0 R) := hh.trans hm
  have h := ENNReal.toReal_mono hf hh'
  rw [ENNReal.toReal_ofReal (by positivity)] at h
  exact h

/-- Integrate the literal loc 1D Taylor/interpolation estimate over
all ambient translations. Exact Fubini cancels the common interval
length and gives a global L² slab estimate without a partial-Fourier
or fiber-integrability hypothesis. -/
theorem slabSampling_energy {d : ℕ} (S : Set (DVec d)) (ν ℓ : ℝ)
    (hν : 0 < ν) (hν' : ν < 1/4) (hℓ : 0 < ℓ) (hPor : LinePorous S ν ℓ)
    (a e : DVec d) (he : ‖e‖=1) (R : ℝ) (hR : 0 ≤ R)
    {h : DVec d→ℂ} (hI : Integrable h) (h2 : MemLp h 2 volume)
    (hs : ∀ᵐ x ∂volume,h x≠0→|inner ℝ (x-a) e| ≤ R) :
    (∫ x,‖h x‖^2) ≤ Real.exp (LS.expC (ν/4)*(1+ℓ*(2*Real.pi*R)))*
      (∫ ξ in capSamplingSet S ν ℓ,‖𝓕 h ξ‖^2) := by
  let γ := ν/4
  let T := 2*Real.pi*R
  let n := LS.chosenOrder γ (ℓ*T)
  let A := LS.interpolantFactor γ n
  let I := Set.Icc (0:ℝ) ℓ
  let Ω := capSamplingSet S ν ℓ
  let F (k : ℕ) (ξ : DVec d) := ‖directionalFourier h a e k ξ‖^2
  let Fsample : DVec d→ℝ := Ω.indicator (F 0)
  let E := ∫ x,‖h x‖^2
  let B := 4*(A+1)^2*(ℓ^(n+1)/(n.factorial:ℝ))^2
  let C := 4*A^2/γ
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ' : γ ≤ 1 := by dsimp [γ]; linarith
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hE : 0 ≤ E := integral_nonneg (fun _=>sq_nonneg _)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hΩ := capSamplingSet_measurable S ν ℓ
  have hIfin : volume I≠⊤ := by dsimp [I]; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hIl : (volume I).toReal=ℓ := by
    dsimp [I]
    rw [Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hℓ.le]
  have hFI : ∀ k,Integrable (F k) volume :=
    fun k=>(directionalFourier_energy hI h2 a e R hR hs k).1
  have hFm : ∀ k,Measurable (F k) := fun k=>
    ((directionalFourier_continuous hI a e R hR hs k).norm.pow 2).measurable
  have hFsI : Integrable Fsample volume := (hFI 0).indicator hΩ
  have hFsm : Measurable Fsample := (hFm 0).indicator hΩ
  have hF0 : (∫ ξ,F 0 ξ)=E := by
    simp only [F,directionalFourier_zero]
    exact (centeredFourier_normSq_integral h a hI h2).2
  have hFs : (∫ ξ,Fsample ξ)=∫ ξ in Ω,‖𝓕 h ξ‖^2 := by
    dsimp only [Fsample]
    rw [integral_indicator hΩ]
    simp only [F,directionalFourier_zero,centeredFourier_norm]
    rfl
  have hBudget : ∀ k,(∫ ξ,F k ξ) ≤ T^(2*k)*E :=
    fun k=>(directionalFourier_energy hI h2 a e R hR hs k).2
  let loc (k : ℕ) (x : DVec d) := ∫ τ in I,F k (x+τ•e)
  let sampled (x : DVec d) := ∫ τ in I,Fsample (x+τ•e)
  have hlI : ∀ k,Integrable (loc k) volume :=
    fun k=>(lineAverage_integrable (F k) (hFI k) (hFm k) e I hIfin).1
  have hsI : Integrable sampled volume := (lineAverage_integrable Fsample hFsI hFsm e I hIfin).1
  have hlEq : ∀ k,(∫ x,loc k x)=ℓ*(∫ ξ,F k ξ) := by
    intro k
    have ht := (lineAverage_integrable (F k) (hFI k) (hFm k) e I hIfin).2
    rwa [hIl] at ht
  have hsEq : (∫ x,sampled x)=ℓ*(∫ ξ,Fsample ξ) := by
    have ht := (lineAverage_integrable Fsample hFsI hFsm e I hIfin).2
    rwa [hIl] at ht
  have hlocal : ∀ x : DVec d,loc 0 x ≤ C*sampled x+B*(loc (n+1) x+ℓ^2*loc (n+2) x) := by
    intro x
    let W := {τ : ℝ |  x+τ•e ∈ Ω}
    let q (τ : ℝ) := centeredFourier h a (x+τ•e)
    have hW : MeasurableSet W := hΩ.preimage (by fun_prop)
    have hth : γ*(ℓ-0) ≤ volume.real (W∩Set.Icc 0 ℓ) := by
      rw [sub_zero]
      exact thickSampling_real S ν ℓ hν hν' hℓ hPor x e he
    have hq := directionalFourier_fiber_smooth hI a e x R hR hs
    have hbound := LS.local_cell_bound hℓ hγ W hW hth q hq n
    have h0 : LS.energy I q=loc 0 x := by
      simp only [LS.energy,loc,F,directionalFourier_zero,q]
    have h1 : LS.energy I (iteratedDeriv (n+1) q)=loc (n+1) x := by
      dsimp only [q]
      rw [directionalFourier_iteratedDeriv hI a e x R hR hs]
      rfl
    have h2' : LS.energy I (iteratedDeriv (n+2) q)=loc (n+2) x := by
      dsimp only [q]
      rw [directionalFourier_iteratedDeriv hI a e x R hR hs]
      rfl
    have hsample : LS.energy (W∩I) q=sampled x := by
      unfold LS.energy sampled
      have hEq : (fun τ : ℝ=>Fsample (x+τ•e))=W.indicator (fun τ=>‖q τ‖^2) := by
        funext τ
        by_cases h : x+τ•e ∈ Ω
        · have hW' : τ ∈ W := h
          simp only [Fsample,Set.indicator_of_mem h,Set.indicator_of_mem hW',F,directionalFourier_zero,q]
        · have hW' : τ ∉ W := h
          simp only [Fsample,Set.indicator_of_notMem h,Set.indicator_of_notMem hW']
      rw [hEq,integral_indicator hW,Measure.restrict_restrict hW]
    simp only [sub_zero] at hbound
    change LS.energy I q ≤ C*LS.energy (W∩I) q+B*(LS.energy I (iteratedDeriv (n+1) q)+ℓ^2*LS.energy I (iteratedDeriv (n+2) q)) at hbound
    rwa [h0,h1,h2',hsample] at hbound
  have hErrI : Integrable (fun x=>loc (n+1) x+ℓ^2*loc (n+2) x) volume :=
    (hlI (n+1)).add ((hlI (n+2)).const_mul (ℓ^2))
  have hErrScaled : Integrable (fun x=>B*(loc (n+1) x+ℓ^2*loc (n+2) x)) volume := hErrI.const_mul B
  have hsScaled : Integrable (fun x=>C*sampled x) volume := hsI.const_mul C
  have hglobal := integral_mono (hlI 0) (hsScaled.add hErrScaled) hlocal
  simp only [Pi.add_apply] at hglobal
  rw [integral_add hsScaled hErrScaled,integral_const_mul,integral_const_mul,
    integral_add (hlI (n+1)) ((hlI (n+2)).const_mul (ℓ^2)),integral_const_mul,
    hlEq,hlEq,hlEq,hsEq,hF0] at hglobal
  have hglobal' : E≤C*(∫ ξ,Fsample ξ)+B*((∫ ξ,F (n+1) ξ)+ℓ^2*(∫ ξ,F (n+2) ξ)) := by
    apply (mul_le_mul_left hℓ).mp
    convert hglobal using 1 <;> ring
  have herr' : B*((∫ ξ,F (n+1) ξ)+ℓ^2*(∫ ξ,F (n+2) ξ)) ≤ 
      B*(T^(2*(n+1))*E+ℓ^2*(T^(2*(n+2))*E)) :=
    mul_le_mul_of_nonneg_left (add_le_add (hBudget (n+1)) (mul_le_mul_of_nonneg_left (hBudget (n+2)) (sq_nonneg _))) hB
  have herr : B*(T^(2*(n+1))*E+ℓ^2*(T^(2*(n+2))*E)) ≤ E/2 := by
    have hc := LS.absorption hγ hγ' (mul_nonneg hℓ.le hT)
    have hmul := mul_le_mul_of_nonneg_right hc hE
    change 4*(A+1)^2*((ℓ*T)^(n+1)/(n.factorial:ℝ))^2*(1+(ℓ*T)^2)*E≤(1/2)*E at hmul
    have heq : B*(T^(2*(n+1))*E+ℓ^2*(T^(2*(n+2))*E))=
      4*(A+1)^2*((ℓ*T)^(n+1)/(n.factorial:ℝ))^2*(1+(ℓ*T)^2)*E := by
      unfold B
      have hT1 : T^(2*(n+1))=(T^(n+1))^2 := by rw [←pow_mul,Nat.mul_comm 2 (n+1)]
      have hT2 : T^(2*(n+2))=(T^(n+1))^2*T^2 := by
        rw [show 2*(n+2)=2*(n+1)+2 by omega,pow_add,hT1]
      rw [hT1,hT2,mul_pow ℓ T (n+1),div_pow,div_pow]
      ring
    rw [heq]
    linarith
  have hEfinal : E≤2*C*(∫ ξ,Fsample ξ) := by linarith [herr'.trans herr,hglobal']
  have hCost := LS.exp_cost hγ hγ' (mul_nonneg hℓ.le hT)
  change 8*A^2/γ ≤ Real.exp (LS.expC γ*(1+ℓ*T)) at hCost
  have hsampleNon : 0 ≤ ∫ ξ,Fsample ξ := integral_nonneg (fun ξ=>by
    by_cases hx : ξ ∈ Ω <;> simp [Fsample,hx,F])
  have h2C : 2*C=8*A^2/γ := by unfold C; ring
  rw [h2C] at hEfinal
  exact hEfinal.trans (by rw [←hFs]; exact mul_le_mul_of_nonneg_right hCost hsampleNon)

end
end R493
