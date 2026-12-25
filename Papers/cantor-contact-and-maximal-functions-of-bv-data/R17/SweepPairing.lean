import R17.SweptKernel

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma integrable_bounded_kernel_product {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ:Measure A} {ν:Measure B} [SFinite μ] [SFinite ν]
    {f:A→ℝ} {g:B→ℝ} {K:A×B→ℝ} {C:ℝ}
    (hf:Integrable f μ) (hg:Integrable g ν) (hfm:Measurable f) (hgm:Measurable g)
    (hK:Measurable K) (hC:0≤C) (hKb:∀ p,‖K p‖≤C):
    Integrable (fun p:A×B=>f p.1*g p.2*K p) (μ.prod ν) := by
  have hI : Integrable (fun p:A×B=>‖f p.1‖*‖g p.2‖*C) (μ.prod ν) :=
    (hf.norm.mul_prod hg.norm).mul_const C
  apply hI.mono'
  · exact (((hfm.comp measurable_fst).mul (hgm.comp measurable_snd)).mul hK).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro p
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb p) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

variable {d:ℕ}

/-- Actual Fubini identity for one averaged spatial-directional term.
It permits arbitrary bounded measurable averaging density, and actual
integrable measurable test densities. -/
theorem centerKernel_pair_swap {f H κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hfm:Measurable f)
    (hH:Integrable H volume) (hHm:Measurable H)
    (hκ:Measurable κ) (hB:0≤B) (hKb:∀y,‖κ y‖≤B)
    (u:ℝ) (c:X d):
    (∫ y,H y*centerKernel f κ u (y+c) ∂volume) =
      ∫ z,f z*(∫ y,H y*κ (y+c+u • z) ∂volume) ∂volume := by
  have hK : Measurable (fun p:X d×X d=>κ (p.1+c+u • p.2)) :=
    hκ.comp (by fun_prop)
  have hi:=integrable_bounded_kernel_product hH hf hHm hfm hK hB
    (fun p=>hKb (p.1+c+u • p.2))
  unfold centerKernel
  have he1 : (fun y=>H y*(∫ z,f z*κ (y+c+u • z) ∂volume)) =
      (fun y=>∫ z,H y*f z*κ (y+c+u • z) ∂volume) := by
    funext y
    rw [←integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro z;ring
  have he2 : (fun z=>f z*(∫ y,H y*κ (y+c+u • z) ∂volume)) =
      (fun z=>∫ y,H y*f z*κ (y+c+u • z) ∂volume) := by
    funext z
    rw [←integral_const_mul]
    apply integral_congr_ae (Filter.Eventually.of_forall _)
    intro y;ring
  rw [he1,he2]
  exact integral_integral_swap hi

/-- Literal full time/centre/spatial Fubini identity for the swept kernel.
The actual kernel is paired with H and the two integrations are exchanged
using an explicit integrable majorant. -/
theorem sweptKernel_pair_swap {f H κ:X d→ℝ} {B:ℝ}
    (hf:Integrable f volume) (hfm:Measurable f)
    (hH:Integrable H volume) (hHm:Measurable H)
    (hκ:Measurable κ) (hB:0≤B) (hKb:∀y,‖κ y‖≤B)
    (ε:ℝ) (v:X d) (t:ℝ):
    (∫ y,H y*sweptKernel f κ ε v y t ∂volume) =
      ∫ l in Ioc 0 t, ∫ z,f z*
        (∫ y,H y*κ (y+l • v+(ε*l) • z) ∂volume) ∂volume := by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let K:X d×ℝ→ℝ:=fun p=>centerKernel f κ (ε*p.2) (p.1+p.2 • v)
  let C:ℝ:=B*(∫ z,‖f z‖ ∂volume)
  have hK:Measurable K := (centerKernel_measurable_param hfm hκ).comp
    (show Measurable (fun p:X d×ℝ=>(ε*p.2,p.1+p.2 • v)) by fun_prop)
  have hC:0≤C:=mul_nonneg hB (integral_nonneg fun _=>norm_nonneg _)
  have hKb' : ∀p,‖K p‖≤C:=by
    intro p
    rw [Real.norm_eq_abs]
    exact centerKernel_abs_le hf hκ hB hKb _ _
  have h1:Integrable (fun (_:ℝ)=> (1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=volume) (ν:=μ)
    hH h1 hHm measurable_const hK hC hKb'
  have hi' : Integrable (fun p:X d×ℝ=>H p.1*K p) (volume.prod μ) := by
    simpa only [mul_one] using hi
  have he : (fun y=>H y*sweptKernel f κ ε v y t) =
      (fun y=>∫ l,H y*K (y,l) ∂μ) := by
    funext y
    exact (integral_const_mul _ _).symm
  rw [he,integral_integral_swap hi']
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro l
  exact centerKernel_pair_swap hf hfm hH hHm hκ hB hKb (ε*l) (l • v)

end
end R17
