import R324.ActualSphereLaw
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def polarCoord (n:ℕ)(a:ℝ):Vec (n+2):=a • e0 n+Real.sqrt (1-a^2) • e1 n

lemma dot_self_nonneg {d:ℕ}(v:Vec d):0≤v⬝ᵥv:=by
  unfold dotProduct
  exact Finset.sum_nonneg fun i _=>mul_self_nonneg _
lemma unit_coord_bound {w:Vec (n+2)}(hw:w⬝ᵥw=1):w 0^2≤1:=by
  rw [←hw]
  change w 0^2≤∑ i,w i*w i
  rw [pow_two]
  exact Finset.single_le_sum (f:=fun i=>w i*w i) (fun i _=>mul_self_nonneg _) (Finset.mem_univ 0)

lemma polarCoord_unit {a:ℝ}(ha:a^2≤1):polarCoord n a⬝ᵥpolarCoord n a=1:=by
  unfold polarCoord
  rw [add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,e0_unit,e1_unit,e01_orth,e10_orth,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr ha)]

lemma polarCoord_e0 (a:ℝ):polarCoord n a⬝ᵥe0 n=a:=by
  unfold polarCoord
  simp [add_dotProduct,smul_dotProduct,smul_eq_mul,e0,e1,Fin.zero_ne_one,Ne.symm Fin.zero_ne_one]

/-- Fixed stabilizer completion mapping the canonical polar vector
to any actual sphere point, without any measurable-selection premise. -/
lemma orthogonal_polar_completion {w:Vec (n+2)}(hw:w⬝ᵥw=1):
    ∃ R:O (n+2),R.val *ᵥ e0 n=e0 n∧R.val *ᵥ polarCoord n (w 0)=w:=by
  let v:=polarCoord n (w 0)
  have hv:v⬝ᵥv=1:=polarCoord_unit (unit_coord_bound hw)
  have hve:v⬝ᵥe0 n=w 0:=polarCoord_e0 _
  by_cases he:v=w
  · exact ⟨1,by simp,by simpa using he⟩
  · have hA:(v-w)⬝ᵥe0 n=0:=by rw [sub_dotProduct,hve,dot_e0,sub_self]
    exact ⟨reflection (v-w) (sub_ne_zero.mpr he),dot_reflection_fixed _ _ _ hA,reflection_maps_unit hv hw he⟩

def cosineLaw (n:ℕ):Measure ℝ:=Measure.map (fun w:Vec (n+2)=>w 0) (sphereLaw n)
instance cosineLaw_probability (n:ℕ):IsProbabilityMeasure (cosineLaw n):=
  isProbabilityMeasure_map (measurable_pi_apply _).aemeasurable

lemma polarCoord_measurable:Measurable (polarCoord n):=by
  apply Continuous.measurable
  unfold polarCoord
  fun_prop

/-- The two independent uniform sphere vectors are represented by an
actual Haar frame and independently distributed polar coordinate. -/
theorem actual_independent_plane_lintegral
    (f:Vec (n+2)×Vec (n+2)→ℝ≥0∞)(hf:Measurable f):
    (∫⁻Q:O (n+2),∫⁻a:ℝ,f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n a) ∂cosineLaw n ∂orthoHaar (n+2))=
      ∫⁻u:Vec (n+2),∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n ∂sphereLaw n:=by
  have hA:Measurable (fun p:O (n+2)×ℝ=>f (p.1.val *ᵥ e0 n,p.1.val *ᵥ polarCoord n p.2)):=hf.comp
    (((ortho_fixed_vec_measurable (e0 n)).comp measurable_fst).prodMk
      (ortho_mulVec_measurable.comp (measurable_fst.prodMk (polarCoord_measurable.comp measurable_snd))))
  unfold cosineLaw
  have hSwap:∀Q:O (n+2),(∫⁻a:ℝ,f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n a) ∂Measure.map (fun w:Vec (n+2)=>w 0) (sphereLaw n))=
      ∫⁻w:Vec (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n (w 0)) ∂sphereLaw n:=by
    intro Q
    exact lintegral_map (hf.comp (measurable_const.prodMk ((ortho_vec_fixed_measurable Q).comp polarCoord_measurable))) (measurable_pi_apply _)
  simp_rw [hSwap]
  have hB:Measurable (fun p:O (n+2)×Vec (n+2)=>f (p.1.val *ᵥ e0 n,p.1.val *ᵥ polarCoord n (p.2 0))):=
    hA.comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  rw [lintegral_lintegral_swap hB.aemeasurable]
  have hE:∀ᵐw∂sphereLaw n,(∫⁻Q:O (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n (w 0)) ∂orthoHaar (n+2))=
      ∫⁻Q:O (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ w) ∂orthoHaar (n+2):=by
    filter_upwards [sphereLaw_ae_unit n] with w hw
    obtain ⟨R,hR0,hRw⟩:=orthogonal_polar_completion hw
    have hComp(Q:O (n+2)):f (Q.val *ᵥ e0 n,Q.val *ᵥ w)=
        f ((Q*R).val *ᵥ e0 n,(Q*R).val *ᵥ polarCoord n (w 0)):=by
      change f (Q.val *ᵥ e0 n,Q.val *ᵥ w)=f ((Q.val*R.val) *ᵥ e0 n,(Q.val*R.val) *ᵥ polarCoord n (w 0))
      rw [←mulVec_mulVec,←mulVec_mulVec,hR0,hRw]
    simp_rw [hComp]
    exact (lintegral_mul_right_eq_self (μ:=orthoHaar (n+2)) (fun Q=>f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n (w 0))) R).symm
  rw [lintegral_congr_ae hE]
  have hC:Measurable (fun p:Vec (n+2)×O (n+2)=>f (p.2.val *ᵥ e0 n,p.2.val *ᵥ p.1)):=
    hf.comp (((ortho_fixed_vec_measurable (e0 n)).comp measurable_snd).prodMk
      (ortho_mulVec_measurable.comp measurable_swap))
  rw [lintegral_lintegral_swap hC.aemeasurable]
  have hLast(Q:O (n+2)):(∫⁻w:Vec (n+2),f (Q.val *ᵥ e0 n,Q.val *ᵥ w) ∂sphereLaw n)=
      ∫⁻v:Vec (n+2),f (Q.val *ᵥ e0 n,v) ∂sphereLaw n:=by
    have hm:Measurable (fun w:Vec (n+2)=>f (Q.val *ᵥ e0 n,w)):=hf.comp (measurable_const.prodMk measurable_id)
    exact (lintegral_map hm (ortho_vec_fixed_measurable Q)).symm.trans (by rw [sphereLaw_rotate n Q])
  simp_rw [hLast]
  have hm:Measurable (fun u:Vec (n+2)=>∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n):=Measurable.lintegral_prod_right (f:=fun u v=>f (u,v)) hf
  exact (lintegral_map hm (ortho_fixed_vec_measurable (e0 n))).symm
end
end R324
