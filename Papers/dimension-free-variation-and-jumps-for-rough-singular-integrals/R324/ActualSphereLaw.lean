import R324.ActualReflection
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def e0 (n:ℕ):Vec (n+2):=Pi.single (0:Fin (n+2)) 1
def e1 (n:ℕ):Vec (n+2):=Pi.single (1:Fin (n+2)) 1
@[simp] lemma e0_unit (n:ℕ):e0 n⬝ᵥe0 n=1:=by simp [e0,dotProduct_single_one]
@[simp] lemma e1_unit (n:ℕ):e1 n⬝ᵥe1 n=1:=by simp [e1,dotProduct_single_one]
@[simp] lemma e01_orth (n:ℕ):e0 n⬝ᵥe1 n=0:=by simp [e0,e1,dotProduct_single_one,Fin.zero_ne_one]
@[simp] lemma e10_orth (n:ℕ):e1 n⬝ᵥe0 n=0:=by rw [dotProduct_comm,e01_orth]
@[simp] lemma dot_e0 (w:Vec (n+2)):w⬝ᵥe0 n=w 0:=by simp [e0,dotProduct_single]
@[simp] lemma e0_dot (w:Vec (n+2)):e0 n⬝ᵥw=w 0:=by rw [dotProduct_comm,dot_e0]

lemma ortho_mulVec_continuous {d:ℕ}:Continuous (fun p:O d×Vec d=>p.1.val *ᵥ p.2):=by
  apply continuous_pi
  intro i
  simp only [Matrix.mulVec,dotProduct]
  apply continuous_finset_sum _
  intro j _
  have hQ:Continuous (fun Q:O d=>Q.val i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  exact (hQ.comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)

lemma ortho_mulVec_measurable {d:ℕ}:Measurable (fun p:O d×Vec d=>p.1.val *ᵥ p.2):=
  ortho_mulVec_continuous.measurable

def sphereLaw (n:ℕ):Measure (Vec (n+2)):=
  Measure.map (fun Q:O (n+2)=>Q.val *ᵥ e0 n) (orthoHaar (n+2))

lemma ortho_fixed_vec_measurable {d:ℕ}(v:Vec d):Measurable (fun Q:O d=>Q.val *ᵥ v):=
  ortho_mulVec_measurable.comp (measurable_id.prodMk measurable_const)

lemma ortho_vec_fixed_measurable {d:ℕ}(Q:O d):Measurable (fun v:Vec d=>Q.val *ᵥ v):=
  ortho_mulVec_measurable.comp (measurable_const.prodMk measurable_id)

instance sphereLaw_probability (n:ℕ):IsProbabilityMeasure (sphereLaw n):=
  isProbabilityMeasure_map (ortho_fixed_vec_measurable (e0 n)).aemeasurable

lemma sphereLaw_ae_unit (n:ℕ):∀ᵐ w∂sphereLaw n,w⬝ᵥw=1:=by
  unfold sphereLaw
  rw [ae_map_iff (ortho_fixed_vec_measurable (e0 n)).aemeasurable]
  · exact Eventually.of_forall fun Q=>by rw [ortho_preserves_dot,e0_unit]
  · exact measurableSet_eq_fun (by unfold dotProduct;fun_prop) measurable_const

lemma sphereLaw_rotate (n:ℕ)(Q:O (n+2)):
    Measure.map (fun w:Vec (n+2)=>Q.val *ᵥ w) (sphereLaw n)=sphereLaw n:=by
  unfold sphereLaw
  rw [Measure.map_map (ortho_vec_fixed_measurable Q) (ortho_fixed_vec_measurable (e0 n))]
  have he:(fun R:O (n+2)=>Q.val *ᵥ R.val *ᵥ e0 n)=(fun R:O (n+2)=>(Q*R).val *ᵥ e0 n):=by
    funext R
    change Q.val *ᵥ R.val *ᵥ e0 n=(Q.val*R.val) *ᵥ e0 n
    rw [mulVec_mulVec]
  change Measure.map (fun R:O (n+2)=>Q.val *ᵥ R.val *ᵥ e0 n) _=_
  rw [he]
  change Measure.map ((fun R:O (n+2)=>R.val *ᵥ e0 n)∘ (fun R=>Q*R)) _=_
  rw [←Measure.map_map (ortho_fixed_vec_measurable (e0 n)) (show Measurable (fun R:O (n+2)=>Q*R) from measurable_const.mul measurable_id),
    map_mul_left_eq_self]

lemma sphereLaw_of_unit (n:ℕ){w:Vec (n+2)}(hw:w⬝ᵥw=1):
    Measure.map (fun Q:O (n+2)=>Q.val *ᵥ w) (orthoHaar (n+2))=sphereLaw n:=by
  obtain ⟨R,hR⟩:=ortho_transitive_unit (e0_unit n) hw
  unfold sphereLaw
  rw [←hR]
  have he:(fun Q:O (n+2)=>Q.val *ᵥ R.val *ᵥ e0 n)=
      ((fun Q:O (n+2)=>Q.val *ᵥ e0 n) ∘ fun Q=>Q*R):=by
    funext Q
    change Q.val *ᵥ R.val *ᵥ e0 n=(Q.val*R.val) *ᵥ e0 n
    rw [mulVec_mulVec]
  rw [he,←Measure.map_map (ortho_fixed_vec_measurable (e0 n)) (show Measurable (fun Q:O (n+2)=>Q*R) from measurable_id.mul_const R),
    map_mul_right_eq_self]

/-- Haar pushforward is the unique invariant probability measure carried by
the real Euclidean unit sphere. This characterizes normalized surface law. -/
theorem sphereLaw_unique (n:ℕ)(μ:Measure (Vec (n+2))) [IsProbabilityMeasure μ]
    (hs:∀ᵐw∂μ,w⬝ᵥw=1)
    (hInv:∀Q:O (n+2),Measure.map (fun w:Vec (n+2)=>Q.val *ᵥ w) μ=μ):
    μ=sphereLaw n:=by
  ext s hsM
  let f:O (n+2)×Vec (n+2)→ℝ≥0∞:=
    fun p=>s.indicator (fun _=>1) (p.1.val *ᵥ p.2)
  have hf:Measurable f:=((measurable_const:Measurable (fun _:Vec (n+2)=>(1:ℝ≥0∞))).indicator hsM).comp ortho_mulVec_measurable
  have h1(Q:O (n+2)):(∫⁻w,f (Q,w) ∂μ)=μ s:=by
    change (∫⁻w,s.indicator (fun _=>1) (Q.val *ᵥ w) ∂μ)=_
    rw [←lintegral_map ((measurable_const:Measurable (fun _:Vec (n+2)=>(1:ℝ≥0∞))).indicator hsM) (ortho_vec_fixed_measurable Q),hInv Q]
    exact lintegral_indicator_one hsM
  have h2:∀ᵐ w∂μ,(∫⁻Q,f (Q,w) ∂orthoHaar (n+2))=sphereLaw n s:=by
    filter_upwards [hs] with w hw
    change (∫⁻Q,s.indicator (fun _=>1) (Q.val *ᵥ w) ∂orthoHaar (n+2))=_
    rw [←lintegral_map ((measurable_const:Measurable (fun _:Vec (n+2)=>(1:ℝ≥0∞))).indicator hsM) (ortho_fixed_vec_measurable w),sphereLaw_of_unit n hw]
    exact lintegral_indicator_one hsM
  have h:=lintegral_lintegral_swap (μ:=orthoHaar (n+2)) (ν:=μ) (f:=fun Q w=>f (Q,w)) hf.aemeasurable
  simp_rw [h1,lintegral_const,measure_univ,mul_one] at h
  rw [lintegral_congr_ae h2,lintegral_const,measure_univ,mul_one] at h
  exact h
end
end R324
