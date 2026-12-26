import R256.ActualGundyEnergy

/-! Genuine finite Gundy martingale path, terminal L² energy, and
pointwise identity on the actual no-crossing event. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [SeparableSpace H]

def gundyGoodPath (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (t:ℕ) (x:Ω) : H :=
  ∑ k∈Finset.range t,gundyGoodInc μ filt f a k x

def gundyCompPath (μ : Measure Ω) (filt : Filtration ℕ m0) (f : Ω→H) (a:ℝ) (t:ℕ) (x:Ω) : H :=
  ∑ k∈Finset.range t,gundyComp μ filt f a k x

theorem gundyGoodPath_integrable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (t:ℕ) : Integrable (gundyGoodPath μ filt f a t) μ :=
  integrable_finset_sum _ (fun k _=>gundyGoodInc_integrable μ filt f a k)

theorem gundyGoodPath_stronglyMeasurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (t:ℕ) : StronglyMeasurable[filt t] (gundyGoodPath μ filt f a t) := by
  have hh (k:ℕ) (hk:k∈Finset.range t) : StronglyMeasurable[filt t] (gundyGoodInc μ filt f a k) :=
    (gundyGoodInc_stronglyMeasurable μ filt f a k).mono (filt.mono (Finset.mem_range.mp hk))
  change StronglyMeasurable[filt t] (fun x=>∑ k∈Finset.range t,gundyGoodInc μ filt f a k x)
  letI : MeasurableSpace Ω := filt t
  exact Finset.stronglyMeasurable_sum _ (fun k hk=>hh k hk)


theorem gundyGoodPath_ae_bdd (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (t:ℕ) :
    ∀ᵐ x ∂μ,‖gundyGoodPath μ filt f a t x‖≤(t:ℝ)*(4*a) := by
  filter_upwards [ae_all_iff.mpr (fun k=>gundyGoodInc_ae_bdd μ filt f hf ha k)] with x hx
  unfold gundyGoodPath
  calc
    _ ≤ ∑ k∈Finset.range t,‖gundyGoodInc μ filt f a k x‖ := norm_sum_le _ _
    _ ≤ ∑ k∈Finset.range t,(4*a:ℝ) := Finset.sum_le_sum (fun k _=>hx k)
    _ = _ := by simp

theorem gundyGoodPath_energy_identity (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (hf : Integrable f μ) {a:ℝ} (ha : 0≤a) (N:ℕ) :
    (∫ x,‖gundyGoodPath μ filt f a N x‖^2 ∂μ)=∑ k∈Finset.range N,∫ x,‖gundyGoodInc μ filt f a k x‖^2 ∂μ := by
  let G := gundyGoodPath μ filt f a
  let d := gundyGoodInc μ filt f a
  induction N with
  | zero => simp [G,gundyGoodPath]
  | succ k ih =>
    have hGm := gundyGoodPath_stronglyMeasurable μ filt f a k
    have hGb := gundyGoodPath_ae_bdd μ filt f hf ha k
    have hdi := gundyGoodInc_integrable μ filt f a k
    have hdb := gundyGoodInc_ae_bdd μ filt f hf ha k
    have hGsq := actual_sq_integrable_bdd μ _
      (hGm.mono (filt.le k)).aestronglyMeasurable hGb
    have hdsq := actual_sq_integrable_bdd μ _ hdi.aestronglyMeasurable hdb
    have hinnerI := actual_inner_integrable_bdd μ (G k) (d k) (hGm.mono (filt.le k)).aestronglyMeasurable hdi hGb
    have hinner := actual_condExp_integral_inner_bdd μ (filt.le k) (G k) (d k) hGm hdi (by positivity : 0≤(k:ℝ)*(4*a)) hGb
    have hinner0 : (∫ x,⟪G k x,d k x⟫_ℝ ∂μ)=0 := by
      rw [←hinner,←integral_zero Ω (μ:=μ) (G:=ℝ)]
      apply integral_congr_ae
      filter_upwards [gundyGoodInc_condExp_zero μ filt f a k] with x hx
      change μ[d k|filt k] x=0 at hx
      rw [hx,inner_zero_right]
    have hsplit (x:Ω) : G (k+1) x=G k x+d k x := by simp [G,d,gundyGoodPath,Finset.sum_range_succ]
    change (∫ x,‖G (k+1) x‖^2 ∂μ)=∑ j∈Finset.range (k+1),∫ x,‖d j x‖^2 ∂μ
    simp_rw [hsplit,norm_add_sq_real]
    rw [integral_add (f:=fun x=>‖G k x‖^2+2*⟪G k x,d k x⟫_ℝ) (hGsq.add (hinnerI.const_mul 2)) hdsq,
      integral_add (f:=fun x=>‖G k x‖^2) hGsq (hinnerI.const_mul 2),integral_const_mul,hinner0,mul_zero,add_zero,
      Finset.sum_range_succ]
    exact congrArg (fun x=>x+_) ih

theorem gundyGoodPath_condExp_terminal (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) {N t:ℕ} (ht:t≤N) :
    μ[gundyGoodPath μ filt f a N|filt t]=ᵐ[μ] gundyGoodPath μ filt f a t := by
  let d := gundyGoodInc μ filt f a
  let G := gundyGoodPath μ filt f a
  have H (k:ℕ) : μ[d k|filt t]=ᵐ[μ] fun x=>if k<t then d k x else 0 := by
    by_cases hk : k<t
    · simp only [hk,if_true]
      exact (condExp_of_stronglyMeasurable (filt.le t)
        ((gundyGoodInc_stronglyMeasurable μ filt f a k).mono (filt.mono (Nat.succ_le_of_lt hk)))
        (gundyGoodInc_integrable μ filt f a k)).eventuallyEq
    · simp only [hk,if_false]
      have H' := (condExp_condExp_of_le (μ:=μ) (f:=d k) (filt.mono (le_of_not_gt hk)) (filt.le k)).symm
      exact H'.trans ((condExp_congr_ae (μ:=μ) (m:=filt t) (gundyGoodInc_condExp_zero μ filt f a k)).trans (by rw [condExp_zero]; rfl))
  have hsum := condExp_finset_sum (μ:=μ) (m:=filt t) (s:=Finset.range N) (f:=d)
     (fun k _=>gundyGoodInc_integrable μ filt f a k)
  filter_upwards [hsum,ae_all_iff.mpr H] with x hx hw
  change μ[G N|filt t] x=G t x
  have he : (∑ k∈Finset.range N,d k)=G N := by funext x; simp [G,gundyGoodPath,d,Finset.sum_apply]
  rw [he,Finset.sum_apply] at hx
  rw [hx]
  simp_rw [hw]
  change (∑ k∈Finset.range N,if k<t then d k x else 0)=∑ k∈Finset.range t,d k x
  rw [←Finset.sum_filter]
  congr 1
  ext k
  simp [Finset.mem_range]
  omega

theorem gundyPath_identity_good (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) {N:ℕ} (x:Ω) (hx : x∈gundyGood μ filt f a N) {t:ℕ} (ht:t≤N) :
    μ[f|filt t] x=gundyGoodPath μ filt f a t x+gundyCompPath μ filt f a t x+μ[f|filt 0] x := by
  have h (t:ℕ) (ht:t≤N) : μ[f|filt t] x=gundyGoodPath μ filt f a t x+gundyCompPath μ filt f a t x+μ[f|filt 0] x := by
    induction t with
    | zero => simp [gundyGoodPath,gundyCompPath]
    | succ t ih =>
      have hgood : x∈gundyGood μ filt f a (t+1) := gundyGood_antitone μ filt f a ht hx
      have H := ih (Nat.le_of_succ_le ht)
      rw [gundyGoodPath,gundyCompPath,Finset.sum_range_succ,Finset.sum_range_succ]
      have H2 : gundyGoodInc μ filt f a t x+gundyComp μ filt f a t x=
          μ[f|filt (t+1)] x-μ[f|filt t] x := by
        simp [gundyGoodInc,gundyClipped,hgood,gundyDiff]
      change μ[f|filt (t+1)] x=(gundyGoodPath μ filt f a t x+gundyGoodInc μ filt f a t x)+
        (gundyCompPath μ filt f a t x+gundyComp μ filt f a t x)+μ[f|filt 0] x
      rw [show (gundyGoodPath μ filt f a t x+gundyGoodInc μ filt f a t x)+
        (gundyCompPath μ filt f a t x+gundyComp μ filt f a t x)+μ[f|filt 0] x=
        (gundyGoodInc μ filt f a t x+gundyComp μ filt f a t x)+
        (gundyGoodPath μ filt f a t x+gundyCompPath μ filt f a t x+μ[f|filt 0] x) by abel,H2,←H]
      abel
  exact h t ht

theorem gundyPath_variation_good (μ : Measure Ω) (filt : Filtration ℕ m0)
    (f : Ω→H) (a:ℝ) (N:ℕ) (x:Ω) (hx : x∈gundyGood μ filt f a N) :
    discreteIntervalLux orliczPsi (fun t=>μ[f|filt t] x) 0 N≤
      discreteIntervalLux orliczPsi (fun t=>gundyGoodPath μ filt f a t x) 0 N+
      ENNReal.ofReal (∑ k∈Finset.range N,‖gundyComp μ filt f a k x‖) := by
  let G := fun t=>gundyGoodPath μ filt f a t x
  let B := fun t=>gundyCompPath μ filt f a t x
  have H := discreteIntervalLux_congr_on orliczPsi (fun t=>μ[f|filt t] x) (fun t=>G t+B t+μ[f|filt 0] x)
    (a:=0) (b:=N) (fun t ht=>gundyPath_identity_good μ filt f a x hx ht.2)
  rw [H,discreteIntervalLux_translate]
  apply (discreteIntervalLux_add_paths G B 0 N).trans
  apply add_le_add_left
  have H' := discreteIntervalLux_le_totalVariation B N
  apply H'.trans
  have he (k:ℕ) : B (k+1)-B k=gundyComp μ filt f a k x := by simp [B,gundyCompPath,Finset.sum_range_succ]
  simp_rw [he]
  exact le_rfl
end
end R256.Actual
