import R366.TorusBoundary
import R366.TorusFiniteRange
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
attribute [local instance] Real.fact_zero_lt_one
local instance zakTorusRangeMS : MeasureSpace UnitAddCircle := ⟨torusHaar⟩
local instance zakTorusRangeHaar : Measure.IsAddHaarMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance zakTorusRangeProb : IsProbabilityMeasure (volume:Measure UnitAddCircle):=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

lemma torusRad_le_one (z:Torus2):torusRad z≤1 := by
  have hS:=torusRad_sq z
  have h0:=centerRep_abs (z 0)
  have h1:=centerRep_abs (z 1)
  have h0':(centerRep (z 0))^2≤(1/2:ℝ)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have h1':(centerRep (z 1))^2≤(1/2:ℝ)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [torusRad_nonneg z]

def zakSquareRep (z:Torus2):ℂ := ((centerRep (z 0)+1/2:ℝ):ℂ)+((centerRep (z 1)+1/2:ℝ):ℂ)*I
lemma zakSquareRep_mem (z:Torus2):zakSquareRep z∈zakSquare := by
  have h0:=centerRep_mem (z 0)
  have h1:=centerRep_mem (z 1)
  unfold zakSquareRep zakSquare
  change (_:ℝ)∈Icc 0 1 ∧ (_:ℝ)∈Icc 0 1
  simp only [add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,zero_mul,mul_one,sub_zero,zero_sub,add_zero,zero_add,neg_zero]
  exact ⟨⟨by linarith [h0.1],by linarith [h0.2]⟩,⟨by linarith [h1.1],by linarith [h1.2]⟩⟩

lemma zakSquareRep_dist (z:Torus2):‖zakSquareRep z-zakStar‖=torusRad z := by
  have H:=Complex.normSq_eq_norm_sq (zakSquareRep z-zakStar)
  rw [Complex.normSq_apply,sub_re,sub_im,zakStar_coords.1,zakStar_coords.2] at H
  have hr:=torusRad_sq z
  simp only [zakSquareRep,add_re,add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im,mul_zero,zero_mul,mul_one,sub_zero,zero_sub,add_zero,zero_add,neg_zero] at H
  change (centerRep (z 0)+1/2-1/2)*(centerRep (z 0)+1/2-1/2)+(centerRep (z 1)+1/2-1/2)*(centerRep (z 1)+1/2-1/2)=‖zakSquareRep z-zakStar‖^2 at H
  nlinarith [norm_nonneg (zakSquareRep z-zakStar),torusRad_nonneg z]

lemma zakSquareRep_measurable:Measurable zakSquareRep := by
  have h0:Measurable (fun z:Torus2=>centerRep (z 0)+1/2):=(centerRep_measurable.comp (measurable_pi_apply (0:Fin 2))).add_const _
  have h1:Measurable (fun z:Torus2=>centerRep (z 1)+1/2):=(centerRep_measurable.comp (measurable_pi_apply (1:Fin 2))).add_const _
  exact (Complex.continuous_ofReal.measurable.comp h0).add ((Complex.continuous_ofReal.measurable.comp h1).mul_const _)

def torusZakWindow (C γ:ℂ)(z:Torus2):ℂ := conj (gaussianZakC C γ (zakSquareRep z))
lemma torusZakWindow_measurable (C:ℂ) {γ:ℂ}(hγ:0<γ.re):Measurable (torusZakWindow C γ) := by
  have hτ:0<(I*γ).im:=by simpa using hγ
  have hT:Continuous (gaussianZakC C γ):=by
    have h₁:Continuous (fun z:ℂ=>C*Complex.exp (-Real.pi*γ*(z.re:ℂ)^2)):=by fun_prop
    exact h₁.mul ((theta_entire _ hτ).continuous.comp (zakW_continuous _))
  exact Complex.continuous_conj.measurable.comp (hT.measurable.comp zakSquareRep_measurable)

theorem torusZakWindow_bounds {C γ:ℂ} (hC:C≠0)(hγ:0<γ.re):
    ∃ a b:ℝ,0<a ∧ 0<b ∧ ∀ z:Torus2,
      a*torusRad z≤‖torusZakWindow C γ z‖ ∧ ‖torusZakWindow C γ z‖≤b*torusRad z := by
  obtain ⟨a,b,ha,hb,h⟩:=gaussianZakC_comparable hC hγ
  exact ⟨a,b,ha,hb,fun z=>by simpa only [torusZakWindow,Complex.norm_conj,zakSquareRep_dist] using h _ (zakSquareRep_mem z)⟩

lemma torusBoundedMul_memLp {W:Torus2→ℂ} (hW:Measurable W) {B:ℝ} (hB:∀ z,‖W z‖≤B)
    (f:TorusL2):MemLp (fun z=>W z*f z) 2 volume :=
  MemLp.of_le_mul (g:=fun z=>f z) (c:=B) (Lp.memLp f)
    (hW.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall (fun z=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)))

/-- Generic actual bounded multiplier on torus L²; no assumed range property. -/
def torusBoundedMul {W:Torus2→ℂ} (hW:Measurable W) {B:ℝ} (hb:0≤B) (hB:∀ z,‖W z‖≤B):
    TorusL2→L[ℂ] TorusL2 := by
  let F(f:TorusL2):TorusL2 := (torusBoundedMul_memLp hW hB f).toLp (fun z=>W z*f z)
  have hF(f:TorusL2):F f=ᵐ[volume] fun z=>W z*f z:=MemLp.coeFn_toLp _
  let L:TorusL2→ₗ[ℂ] TorusL2:={
    toFun:=F
    map_add' :=fun f g=>by
      apply Lp.ext
      filter_upwards [hF (f+g),hF f,hF g,Lp.coeFn_add f g,Lp.coeFn_add (F f) (F g)] with z h₁ h₂ h₃ h₄ h₅
      simp only [Pi.add_apply] at h₄ h₅
      rw [h₁,h₅,h₂,h₃,h₄];ring
    map_smul' :=fun c f=>by
      apply Lp.ext
      filter_upwards [hF (c•f),hF f,Lp.coeFn_smul c f,Lp.coeFn_smul c (F f)] with z h₁ h₂ h₃ h₄
      change F (c•f) z=(c•F f) z
      simp only [Pi.smul_apply,smul_eq_mul] at h₃ h₄
      rw [h₁,h₄,h₂,h₃];ring
  }
  exact L.mkContinuous B (fun f=>Lp.norm_le_mul_norm_of_ae_le_mul (f:=F f) (g:=f) (c:=B) (by
    filter_upwards [hF f] with z hz
    change ‖F f z‖≤B*‖f z‖
    rw [hz,norm_mul];exact mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)))

lemma torusBoundedMul_ae {W:Torus2→ℂ} (hW:Measurable W) {B:ℝ} (hb:0≤B) (hB:∀ z,‖W z‖≤B)
    (f:TorusL2):torusBoundedMul hW hb hB f=ᵐ[volume] fun z=>W z*f z:=by
  change (torusBoundedMul_memLp hW hB f).toLp (fun z=>W z*f z)=ᵐ[volume] _
  exact MemLp.coeFn_toLp _

/-- Exact weighted range for every measurable multiplier whose modulus is
comparable to the actual distance of the torus from zero. -/
theorem torusWeightedMultiplierRange {W:Torus2→ℂ} (hW:Measurable W) {a b:ℝ} (ha:0<a) (hb:0<b)
    (h:∀ z:Torus2,a*torusRad z≤‖W z‖ ∧ ‖W z‖≤b*torusRad z):
    ∃ M:TorusL2→L[ℂ] TorusL2, (∀ f:TorusL2,M f=ᵐ[volume] fun z=>W z*f z) ∧
      Function.Injective M ∧ ∀ f:TorusL2,(∃ u:TorusL2,M u=f) ↔ ToroidalWeightedRange f := by
  have hB:∀ z:Torus2,‖W z‖≤b:=fun z=>(h z).2.trans (mul_le_of_le_one_right hb.le (torusRad_le_one z))
  let M:=torusBoundedMul hW hb.le hB
  have hM:∀f:TorusL2,M f=ᵐ[volume] fun z=>W z*f z:=torusBoundedMul_ae hW hb.le hB
  have hW0:∀ᵐ z:Torus2 ∂volume,W z≠0:=by
    filter_upwards [torusRad_ae_nonzero] with z hz
    have hR:0<torusRad z:=lt_of_le_of_ne (torusRad_nonneg _) (Ne.symm hz)
    exact norm_pos_iff.mp ((mul_pos ha hR).trans_le (h z).1)
  refine ⟨M,hM,?_,fun f=>?_⟩
  · intro f g hfg
    apply Lp.ext
    filter_upwards [hM f,hM g,hW0] with z hf hg hn
    exact mul_left_cancel₀ hn (hf.symm.trans (by rw [hfg,hg]))
  · constructor
    · rintro ⟨u,rfl⟩
      unfold ToroidalWeightedRange weightedQuot
      apply MemLp.of_le_mul (g:=fun z=>u z) (c:=b) (Lp.memLp u)
      · exact ((Lp.aestronglyMeasurable (M u)).aemeasurable.div (Complex.continuous_ofReal.measurable.comp torusRad_measurable).aemeasurable).aestronglyMeasurable
      · filter_upwards [hM u,torusRad_ae_nonzero] with z hz hR
        rw [hz,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg (torusRad_nonneg _)]
        have hr:0<torusRad z:=lt_of_le_of_ne (torusRad_nonneg _) (Ne.symm hR)
        apply (div_le_iff₀ hr).mpr
        have H:=mul_le_mul_of_nonneg_right (h z).2 (norm_nonneg (u z))
        convert H using 1 <;> ring
    · intro hf
      let g(z:Torus2):ℂ:=f z/W z
      have hgM:AEStronglyMeasurable g volume:=((Lp.aestronglyMeasurable f).aemeasurable.div hW.aemeasurable).aestronglyMeasurable
      have hg:MemLp g 2 volume:=by
        apply MemLp.of_le_mul (g:=weightedQuot f) (c:=1/a) hf hgM
        filter_upwards [hW0,torusRad_ae_nonzero] with z hz hr
        have hPos:0<torusRad z:=lt_of_le_of_ne (torusRad_nonneg _) (Ne.symm hr)
        dsimp[g,weightedQuot]
        rw [norm_div,norm_div,Complex.norm_real,Real.norm_of_nonneg (torusRad_nonneg _)]
        have hZ:=norm_pos_iff.mpr hz
        apply (div_le_iff₀ hZ).mpr
        have H:0< a*torusRad z:=mul_pos ha hPos
        calc
          _=(1/a*(‖f z‖/torusRad z))*(a*torusRad z):=by field_simp [ne_of_gt ha,hr]
          _≤(1/a*(‖f z‖/torusRad z))*‖W z‖:=mul_le_mul_of_nonneg_left (h z).1 (by positivity)
      refine ⟨hg.toLp g,?_⟩
      apply Lp.ext
      filter_upwards [hM (hg.toLp g),MemLp.coeFn_toLp hg,hW0] with z h₁ h₂ h₃
      rw [h₁,h₂]
      dsimp[g]
      field_simp [h₃]

/-- Actual critical weighted torus sampling satisfies the complete
finite-phase receiver assumptions without assuming any of them. -/
theorem actual_critical_torus_range {C γ:ℂ} (hC:C≠0)(hγ:0<γ.re):
    ∃ S:TorusL2→L[ℂ] SampleLp,
      (∀ f:TorusL2,∀ k:Z2,S f k=∫ z:Torus2,
         UnitAddTorus.mFourier (-z2Fin k) z*(torusZakWindow C γ z*f z)) ∧ CriticalSampleRange S := by
  obtain ⟨a,b,ha,hb,h⟩:=torusZakWindow_bounds hC hγ
  obtain ⟨M,hM,hInj,hRange⟩:=torusWeightedMultiplierRange (torusZakWindow_measurable C hγ) ha hb h
  let S:=torusFourier.toContinuousLinearMap.comp M
  refine ⟨S,?_,⟨?_,?_,?_⟩⟩
  · intro f k
    change torusFourier (M f) k=_
    rw [torusFourier_apply,UnitAddTorus.mFourierCoeff]
    apply integral_congr_ae
    filter_upwards [hM f] with z hz
    rw [smul_eq_mul,hz]
  · exact torusFourier.injective.comp hInj
  · intro f
    exact toroidal_abel_boundary (M f) ((hRange _).mp ⟨f,rfl⟩)
  · intro F δ hδ hsum
    let P: TorusL2 := (finitePoly F δ).toLp 2 volume ℂ
    have hp:ToroidalWeightedRange P:=by
      unfold ToroidalWeightedRange weightedQuot
      refine (finitePoly_weighted_memLp F δ hsum).ae_eq ?_
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) volume (finitePoly F δ)] with z hz
      rw [show P z=finitePoly F δ z from hz]
    obtain ⟨u,hu⟩:=(hRange P).mpr hp
    refine ⟨u,fun k=>?_⟩
    change torusFourier (M u) k=δ k
    rw [hu]
    exact finitePoly_samples F δ hδ k

end
end R366
