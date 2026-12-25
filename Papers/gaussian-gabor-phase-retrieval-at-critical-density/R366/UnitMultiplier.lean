import Mathlib
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1600000
variable {X:Type*}[MeasurableSpace X] {μ:Measure X}

lemma unitMul_memLp {W:X→ℂ}(hW:Measurable W)(h :∀x,‖W x‖=1)
    (f:Lp ℂ 2 μ):MemLp (fun x=>W x*f x) 2 μ:=
  (Lp.memLp f).congr_norm (hW.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall (fun x=>by rw [norm_mul,h,one_mul]))

def unitMul {W:X→ℂ}(hW:Measurable W)(h :∀x,‖W x‖=1):
    Lp ℂ 2 μ→ₗᵢ[ℂ] Lp ℂ 2 μ := by
  let F(f:Lp ℂ 2 μ):Lp ℂ 2 μ:=(unitMul_memLp hW h f).toLp (fun x=>W x*f x)
  have hF:∀ f:Lp ℂ 2 μ,F f=ᵐ[μ] fun x=>W x*f x:=fun f=>MemLp.coeFn_toLp _
  let L:Lp ℂ 2 μ→ₗ[ℂ] Lp ℂ 2 μ:={
    toFun:=F
    map_add':=fun f g=>by
      apply Lp.ext
      filter_upwards [hF (f+g),hF f,hF g,Lp.coeFn_add f g,Lp.coeFn_add (F f) (F g)] with x h1 h2 h3 h4 h5
      simp only [Pi.add_apply] at h4 h5
      rw [h1,h5,h2,h3,h4];ring
    map_smul':=fun c f=>by
      apply Lp.ext
      filter_upwards [hF (c•f),hF f,Lp.coeFn_smul c f,Lp.coeFn_smul c (F f)] with x h1 h2 h3 h4
      change F (c•f) x=(c•F f) x
      simp only [Pi.smul_apply,smul_eq_mul] at h3 h4
      rw [h1,h4,h2,h3];ring }
  refine ⟨L,fun f=>?_⟩
  have hN:∀ᵐ x ∂μ,‖F f x‖=‖f x‖:=by
    filter_upwards [hF f] with x hx
    rw [hx,norm_mul,h,one_mul]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (f:=F f) (g:=f) (hN.mono fun _ h=>h.le))
    (Lp.norm_le_norm_of_ae_le (f:=f) (g:=F f) (hN.mono fun _ h=>h.symm.le))

lemma unitMul_ae {W:X→ℂ}(hW:Measurable W)(h :∀x,‖W x‖=1)(f:Lp ℂ 2 μ):
    unitMul hW h f=ᵐ[μ] fun x=>W x*f x:=by
  change (unitMul_memLp hW h f).toLp (fun x=>W x*f x)=ᵐ[μ] _
  exact MemLp.coeFn_toLp _

lemma unitMul_surjective {W:X→ℂ}(hW:Measurable W)(h :∀x,‖W x‖=1):
    Function.Surjective (unitMul (μ:=μ) hW h):=by
  let V(x:X):ℂ:=conj (W x)
  have hV:Measurable V:=Complex.continuous_conj.measurable.comp hW
  have hV1:∀x,‖V x‖=1:=fun x=>by simp [V,h]
  intro f
  refine ⟨unitMul hV hV1 f,?_⟩
  apply Lp.ext
  filter_upwards [unitMul_ae hW h (unitMul hV hV1 f),unitMul_ae hV hV1 f] with x h1 h2
  rw [h1,h2,←mul_assoc]
  have hEq:W x*V x=1:=by
    unfold V
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
    norm_num
  rw [hEq,one_mul]

def unitMulIso {W:X→ℂ}(hW:Measurable W)(h :∀x,‖W x‖=1):
    Lp ℂ 2 μ≃ₗᵢ[ℂ] Lp ℂ 2 μ:=
  LinearIsometryEquiv.ofSurjective (unitMul hW h) (unitMul_surjective hW h)

lemma unitMulIso_ae {W:X→ℂ}(hW:Measurable W)(h :∀x,‖W x‖=1)(f:Lp ℂ 2 μ):
    unitMulIso hW h f=ᵐ[μ] fun x=>W x*f x:=unitMul_ae hW h f

end
end R366
