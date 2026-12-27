import Caloric.ActualLabeledRefinementEnergy

/-! Literal binary parent splitting of the canonical actual
conditional time density. The contraction of the isolated pair
acts on the SUM of the two child input densities; that sum equals
the actual old parent density a.e., not merely a convexity
upper bound. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

variable {W I:Type*}[MeasurableSpace W][MeasurableSpace I][Countable I][MeasurableSingletonClass I]

def parentBinaryFiber (i:I):((Prod.fst:I×Bool→I)⁻¹'({i}:Set I))≃Bool where
  toFun v:=v.val.2
  invFun b:=⟨(i,b),rfl⟩
  left_inv v:=by
    apply Subtype.ext
    exact Prod.ext (Set.mem_singleton_iff.mp v.property).symm rfl
  right_inv b:=rfl

theorem actualBinaryParentDensity_ae (κ:Kernel W (ℝ×(I×Bool)))[IsFiniteKernel κ]
    (w:W)(hAC:κ.fst w≪(volume:Measure ℝ))(i:I):
    (fun t=>actualLabelTimeDensity (actualCoarseLabelKernel κ Prod.fst) (w,t,i))=ᵐ[volume]
      (fun t=>actualLabelTimeDensity κ (w,t,i,false)+actualLabelTimeDensity κ (w,t,i,true)):=by
  have h:=actualCoarseLabelDensity_sum_ae κ Prod.fst measurable_fst w hAC i
  filter_upwards [h] with t ht
  rw [ht]
  let F:((Prod.fst:I×Bool→I)⁻¹'({i}:Set I))→ℝ≥0∞:=fun v=>actualLabelTimeDensity κ (w,t,v.val)
  change (∑'v,F v)=_
  rw [←(parentBinaryFiber i).symm.tsum_eq F,tsum_fintype,Fintype.sum_bool]
  exact add_comm _ _

/-- Integrating sum-of-siblings energy against all previous
clock realizations gives EXACTLY the old parent-labelled energy. -/
theorem actualBinaryParentEnergy_averaged (μ:Measure W)
    (κ:Kernel W (ℝ×(I×Bool)))[IsFiniteKernel κ]
    (hAC:∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ))(q:ℝ):
    (∫⁻w,∫⁻t,∫⁻i,
      (actualLabelTimeDensity κ (w,t,i,false)+actualLabelTimeDensity κ (w,t,i,true))^q
      ∂(Measure.count:Measure I)∂volume∂μ)=
      ∫⁻w,actualGroupTimeEnergy (actualCoarseLabelKernel κ Prod.fst) w q∂μ:=by
  apply lintegral_congr_ae
  filter_upwards [hAC] with w hw
  let H:ℝ×I→ℝ≥0∞:=fun v=>actualLabelTimeDensity (actualCoarseLabelKernel κ Prod.fst) (w,v)^q
  have hH:Measurable H:=((actualLabelTimeDensity_measurable (actualCoarseLabelKernel κ Prod.fst)).comp
    (measurable_const.prodMk measurable_id)).pow_const q
  have hAE:∀ᵐt∂(volume:Measure ℝ),∀i:I,
      actualLabelTimeDensity (actualCoarseLabelKernel κ Prod.fst) (w,t,i)=
        actualLabelTimeDensity κ (w,t,i,false)+actualLabelTimeDensity κ (w,t,i,true):=
    ae_all_iff.mpr (fun i=>actualBinaryParentDensity_ae κ w hw i)
  change _=∫⁻v,H v∂(volume:Measure ℝ).prod Measure.count
  rw [lintegral_prod _ hH.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hAE] with t ht
  apply lintegral_congr
  intro i
  change _=(actualLabelTimeDensity (actualCoarseLabelKernel κ Prod.fst) (w,t,i))^q
  rw [ht i]

/-- The actual k-th binary word is exactly a parent prefix
and a final bit. This label map preserves every binary group,
with no choice of an ordering. -/
def actualBinaryWordSplit (k:ℕ):(Fin (k+1)→Bool)≃((Fin k→Bool)×Bool) where
  toFun e:=(fun i=>e i.castSucc,e (Fin.last k))
  invFun v:=Fin.lastCases v.2 v.1
  left_inv e:=by
    funext i
    induction i using Fin.lastCases with
    | last => simp
    | cast j => simp
  right_inv v:=by
    apply Prod.ext
    · funext i
      simp
    · simp

end Caloric.Actual
