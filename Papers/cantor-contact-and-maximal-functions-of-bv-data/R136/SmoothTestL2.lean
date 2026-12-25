import R136.SmoothTestIBP
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Isomorphisms
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def BVTestSpace (d:ℕ):Submodule ℝ (BVSpace d→ℝ) where
  carrier:={φ|ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ ∧ HasCompactSupport φ}
  zero_mem':=⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem':=fun h k=>⟨h.1.add k.1,h.2.add k.2⟩
  smul_mem':=by
    intro c φ h
    change ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) (fun x=>c*φ x) ∧ HasCompactSupport (fun x=>c*φ x)
    exact ⟨contDiff_const.mul h.1,(show HasCompactSupport ((fun _:BVSpace d=>c)*φ) from h.2.mul_left)⟩

lemma BVTestSpace_memLp {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] (φ:BVTestSpace d):
    MemLp (φ:BVSpace d→ℝ) 2 μ:=by
  obtain ⟨C,hC⟩:=φ.2.2.exists_bound_of_continuous φ.2.1.continuous
  exact MemLp.of_bound φ.2.1.continuous.aestronglyMeasurable C (Eventually.of_forall hC)

def BVTestL2 {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]:BVTestSpace d→ₗ[ℝ] Lp ℝ 2 μ where
  toFun φ:=(BVTestSpace_memLp μ φ).toLp (φ:BVSpace d→ℝ)
  map_add' φ ψ:=by
    change (BVTestSpace_memLp μ (φ+ψ)).toLp ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ))=_
    exact MemLp.toLp_add (BVTestSpace_memLp μ φ) (BVTestSpace_memLp μ ψ)
  map_smul' c φ:=by
    change (BVTestSpace_memLp μ (c•φ)).toLp (↑(c•φ):BVSpace d→ℝ)=c • (BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (BVTestSpace_memLp μ (c•φ)),
      Lp.coeFn_smul (c:ℝ) (((BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)):Lp ℝ 2 μ),MemLp.coeFn_toLp (BVTestSpace_memLp μ φ)] with x h1 h2 h3
    rw [h1,h2]
    change c*φ.1 x=c*(((BVTestSpace_memLp μ φ).toLp (↑φ:BVSpace d→ℝ)):Lp ℝ 2 μ) x
    rw [h3]

def BVTestAction {d:ℕ} (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume) (v:BVSpace d):BVTestSpace d→ₗ[ℝ] ℝ where
  toFun φ:= -(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x v)
  map_add' φ ψ:=by
    have hφ:ContDiff ℝ 1 (φ:BVSpace d→ℝ):=φ.2.1.of_le (by norm_num)
    have hψ:ContDiff ℝ 1 (ψ:BVSpace d→ℝ):=ψ.2.1.of_le (by norm_num)
    change -(∫ x,u x*fderiv ℝ ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ)) x v)=_
    have HD(x:BVSpace d):fderiv ℝ ((φ:BVSpace d→ℝ)+(ψ:BVSpace d→ℝ)) x v=
        fderiv ℝ (φ:BVSpace d→ℝ) x v+fderiv ℝ (ψ:BVSpace d→ℝ) x v:=by
      rw [fderiv_add' (hφ.differentiable (le_refl 1) x) (hψ.differentiable (le_refl 1) x),ContinuousLinearMap.add_apply]
    simp_rw [HD,mul_add]
    rw [integral_add (local_test_product_integrable hu φ hφ φ.2.2 v)
      (local_test_product_integrable hu ψ hψ ψ.2.2 v)]
    ring

  map_smul' c φ:=by
    change -(∫ x,u x*fderiv ℝ (c • (φ:BVSpace d→ℝ)) x v)=c*-(∫ x,u x*fderiv ℝ (φ:BVSpace d→ℝ) x v)
    have HD(x:BVSpace d):fderiv ℝ (c•(φ:BVSpace d→ℝ)) x v=c*fderiv ℝ (φ:BVSpace d→ℝ) x v:=by
      rw [fderiv_const_smul' (φ.2.1.differentiable (by norm_num) x) c,ContinuousLinearMap.smul_apply,smul_eq_mul]
    simp_rw [HD,mul_left_comm (u _) c,integral_const_mul,mul_neg]

/-- The exact distribution action, when bounded by the actual L² norm for
a finite reference measure, is represented by a genuine real L² density.
The proof descends to the range and uses Hahn–Banach and Hilbert Riesz. -/
theorem BVTestAction_representation {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (u:BVSpace d→ℝ) (hu:LocallyIntegrable u volume) (v:BVSpace d) {C:ℝ} (hC:0≤C)
    (hBound:∀ φ:BVTestSpace d,‖BVTestAction u hu v φ‖≤C*‖BVTestL2 μ φ‖):
    ∃ F:Lp ℝ 2 μ,∀ φ:BVTestSpace d,BVTestAction u hu v φ=∫ x,φ.1 x*F x ∂μ:=by
  let T:=BVTestL2 μ
  let A:=BVTestAction u hu v
  have hk:LinearMap.ker T≤LinearMap.ker A:=by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    have hb:=hBound φ
    change ‖A φ‖≤C*‖T φ‖ at hb
    rw [hφ,norm_zero,mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  let Q:LinearMap.range T→ₗ[ℝ] ℝ:=((LinearMap.ker T).liftQ A hk).comp T.quotKerEquivRange.symm.toLinearMap
  have hQ(φ:BVTestSpace d):Q ⟨T φ,LinearMap.mem_range_self _ _⟩=A φ:=by simp [Q]
  have hQB(ψ:LinearMap.range T):‖Q ψ‖ ≤ C*‖ψ‖:=by
    obtain ⟨φ,hφ⟩:=ψ.2
    have he:ψ= ⟨T φ,LinearMap.mem_range_self _ _⟩:=Subtype.ext hφ.symm
    rw [he,hQ]
    exact hBound φ
  obtain ⟨E,hE,hEn⟩:=Real.exists_extension_norm_eq (LinearMap.range T) (Q.mkContinuous C hQB)
  let F:= (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ)).symm E
  refine ⟨F,?_⟩
  intro φ
  have he:E (T φ)=A φ:=by
    rw [←hQ φ]
    exact hE ⟨T φ,LinearMap.mem_range_self _ _⟩
  rw [←he,←InnerProductSpace.toDual_symm_apply (𝕜:=ℝ),L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (BVTestSpace_memLp μ φ)] with x hx
  change @inner ℝ ℝ _ (F x) ((BVTestL2 μ φ) x)=φ.1 x*F x
  change @inner ℝ ℝ _ (F x) (((BVTestSpace_memLp μ φ).toLp ↑φ) x)=φ.1 x*F x
  rw [hx]
  rfl

end
end R136
