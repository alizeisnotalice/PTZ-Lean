import R411.MainActualAssembly
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

lemma thinProjectedRows_measurableSet {r k m : ℕ} (J : DVec m→L[ℝ] DVec k) :
    MeasurableSet {z : Fin r→DVec m|LinearIndependent ℝ (fun i=>J (z i))} := by
  have hC : Continuous (fun z : Fin r→DVec m=>fun i=>J (z i)) :=
    continuous_pi (fun i=>J.continuous.comp (continuous_apply i))
  exact (isOpen_setOf_linearIndependent.preimage hC).measurableSet

lemma thinProjectedRows_one_new {r k m : ℕ} (J : DVec m→L[ℝ] DVec k)
    (hJ : Function.Surjective J) {w : Fin r→DVec m}
    (hInd : LinearIndependent ℝ (fun i=>J (w i))) (hr : r<k) :
    ∀ᵐ x : DVec m ∂volume, LinearIndependent ℝ (fun i=>J ((Fin.cons x w : Fin (r+1)→DVec m) i)) := by
  let S := Submodule.span ℝ (range (fun i=>J (w i)))
  have hS : S≠⊤ := by
    have hfin : Module.finrank ℝ S=r := by
      unfold S
      rw [finrank_span_eq_card hInd,Fintype.card_fin]
    intro H
    rw [H,finrank_top,finrank_euclideanSpace_fin] at hfin
    omega
  let A := S.comap J.toLinearMap
  have hA : A≠⊤ := by
    intro H
    apply hS
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x,rfl⟩ := hJ y
    have hx : x∈A := by rw [H]; trivial
    exact hx
  have hNull : ∀ᵐ x : DVec m ∂volume,x∉A := by
    rw [ae_iff]
    simp only [not_not,setOf_mem_eq]
    exact Measure.addHaar_submodule volume A hA
  filter_upwards [hNull] with x hx
  have H : (fun i : Fin (r+1)=>J ((Fin.cons x w : Fin (r+1)→DVec m) i))=Fin.cons (J x) (fun i=>J (w i)) := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i <;> simp
  rw [H]
  exact hInd.fin_cons (show J x∉S from hx)

/-- Actual a.e. full row rank after any surjective linear projection.
Precisely the finite-dimensional probability-null ingredient required
for simultaneous generic Haar intersections, not a symbolic determinant
assumption. Lebesgue product rows can later be replaced by any absolutely
continuous row distribution. -/
theorem thinProjectedRows_independent_ae {r k m : ℕ} (J : DVec m→L[ℝ] DVec k)
    (hJ : Function.Surjective J) (hr : r≤k) :
    ∀ᵐ w : Fin r→DVec m ∂Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))),
      LinearIndependent ℝ (fun i=>J (w i)) := by
  induction r with
  | zero =>
    filter_upwards with w
    exact linearIndependent_empty_type
  | succ r IH =>
    let μ : Measure (Fin r→DVec m) := Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))
    have hTail := IH (by omega)
    have hInd : ∀ᵐ w ∂μ,∀ᵐ x : DVec m ∂volume,LinearIndependent ℝ (fun i=>J ((Fin.cons x w : Fin (r+1)→DVec m) i)) := by
      filter_upwards [hTail] with w hw
      exact thinProjectedRows_one_new J hJ hw (by omega)
    have hMeas : MeasurableSet {z : DVec m×(Fin r→DVec m)|LinearIndependent ℝ (fun i=>J ((Fin.cons z.1 z.2 : Fin (r+1)→DVec m) i))} := by
      have HC : Continuous (fun z : DVec m×(Fin r→DVec m)=>(Fin.cons z.1 z.2 : Fin (r+1)→DVec m)) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j=>?_) i
        · exact continuous_fst
        · exact (continuous_apply j).comp continuous_snd
      exact (thinProjectedRows_measurableSet J).preimage HC.measurable
    have hProd : ∀ᵐ z : DVec m×(Fin r→DVec m) ∂(volume:Measure (DVec m)).prod μ,
        LinearIndependent ℝ (fun i=>J ((Fin.cons z.1 z.2 : Fin (r+1)→DVec m) i)) :=
      (Measure.ae_prod_iff_ae_ae hMeas).mpr ((Measure.ae_ae_comm hMeas).mpr hInd)
    have hMap := measurePreserving_piFinSuccAbove (fun _ : Fin (r+1)=>(volume:Measure (DVec m))) (0:Fin (r+1))
    have hMapEq := hMap.map_eq
    rw [← hMapEq] at hProd
    have hAE := ae_of_ae_map hMap.measurable.aemeasurable hProd
    filter_upwards [hAE] with w hw
    have H : (Fin.cons ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1)=>DVec m) 0) w).1
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1)=>DVec m) 0) w).2 : Fin (r+1)→DVec m)=w := by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i <;> simp [MeasurableEquiv.piFinSuccAbove,Fin.succAbove_zero,Fin.tail]
    change LinearIndependent ℝ (fun i=>J ((Fin.cons ((MeasurableEquiv.piFinSuccAbove _ 0) w).1
        ((MeasurableEquiv.piFinSuccAbove _ 0) w).2 : Fin (r+1)→DVec m) i)) at hw
    rw [H] at hw
    exact hw

lemma thinOrthogonal_span_rows {r m : ℕ} (w : Fin r→DVec m) (y : DVec m) :
    y∈(Submodule.span ℝ (range w))ᗮ ↔ ∀ i,inner ℝ (w i) y=0 := by
  constructor
  · intro h i
    exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self i)) h
  · intro h
    have H : Submodule.span ℝ (range w)≤(Submodule.span ℝ {y})ᗮ := by
      apply Submodule.span_le.mpr
      rintro u ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h i)
    apply (Submodule.mem_orthogonal _ y).mpr
    intro u hu
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (H hu)

lemma thinFrame_adjoint_left_inverse {k m : ℕ} (L : DVec k→ₗᵢ[ℝ] DVec m) (x : DVec k) :
    ContinuousLinearMap.adjoint L.toContinuousLinearMap (L x)=x := by
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self L.toContinuousLinearMap).mp L.norm_map
  exact congrArg (fun A : DVec k→L[ℝ] DVec k=>A x) h

/-- Exact intersection dimension and row-space orthogonal nullspace transfer
for a genuine a priori fixed k-plane. No general position assumption is
hidden: all it needs is linear independence of the projected rows. -/
theorem thinIntersection_dimension_of_rank {r k m : ℕ} (W : ActualGrassmannian k m)
    (w : Fin r→DVec m)
    (hInd : LinearIndependent ℝ (fun i=>ContinuousLinearMap.adjoint (actualPlaneFrame W).toContinuousLinearMap (w i))) :
    Module.finrank ℝ ↥(W.val ⊓ (Submodule.span ℝ (range w))ᗮ)=k-r := by
  let L := actualPlaneFrame W
  let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
  let P := Submodule.span ℝ (range (fun i=>J (w i)))
  have hD : Module.finrank ℝ Pᗮ=k-r := by
    have H := P.finrank_add_finrank_orthogonal
    rw [show Module.finrank ℝ P=r by unfold P; rw [finrank_span_eq_card hInd,Fintype.card_fin],
      finrank_euclideanSpace_fin] at H
    omega
  have hEq : Pᗮ.map L.toLinearMap=W.val ⊓ (Submodule.span ℝ (range w))ᗮ := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨?_,?_⟩
      · rw [← actualPlaneFrame_range W]
        exact ⟨z,rfl⟩
      · apply (thinOrthogonal_span_rows w _).mpr
        intro i
        have H := (thinOrthogonal_span_rows (fun i=>J (w i)) z).mp hz i
        rw [ContinuousLinearMap.adjoint_inner_left] at H
        exact H
    · rintro ⟨hW,hU⟩
      rw [← actualPlaneFrame_range W] at hW
      obtain ⟨z,rfl⟩ := hW
      refine ⟨z,?_,rfl⟩
      apply (thinOrthogonal_span_rows (fun i=>J (w i)) z).mpr
      intro i
      have H := (thinOrthogonal_span_rows w (L z)).mp hU i
      change inner ℝ (ContinuousLinearMap.adjoint L.toContinuousLinearMap (w i)) z=0
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact H
  rw [← hEq]
  exact (LinearEquiv.finrank_eq (Pᗮ.equivMapOfInjective L.toLinearMap L.injective)).symm.trans hD

/-- Genuine simultaneously full-rank common intersection for every
fixed finite k-plane family. The random rows are Lebesgue product
variables; every absolutely continuous finite law inherits this full
measure event. In the paper r=k−1, every resulting intersection is a line. -/
theorem thinCommon_intersections_ae {r k m : ℕ} (hr : r≤k)
    (V : Finset (ActualGrassmannian k m)) :
    ∀ᵐ w : Fin r→DVec m ∂Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))),
      ∀ W∈V,Module.finrank ℝ ↥(W.val ⊓ (Submodule.span ℝ (range w))ᗮ)=k-r := by
  have hW (W : {W//W∈V}) :
      ∀ᵐ w : Fin r→DVec m ∂Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))),
      Module.finrank ℝ ↥(W.val.val ⊓ (Submodule.span ℝ (range w))ᗮ)=k-r := by
    let L := actualPlaneFrame W.val
    let J := ContinuousLinearMap.adjoint L.toContinuousLinearMap
    have hJ : Function.Surjective J := fun x=>⟨L x,thinFrame_adjoint_left_inverse L x⟩
    filter_upwards [thinProjectedRows_independent_ae J hJ hr] with w hw
    exact thinIntersection_dimension_of_rank W.val w hw
  filter_upwards [ae_all_iff.mpr hW] with w hw
  exact fun W hW=>hw ⟨W,hW⟩

def thinRandomRowsBall (r m : ℕ) : Set (Fin r→DVec m) :=
  Set.univ.pi (fun _=>ball (0:DVec m) 1)

def thinRandomRowsMeasure (r m : ℕ) : Measure (Fin r→DVec m) :=
  let μ := Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))
  (μ (thinRandomRowsBall r m))⁻¹ • μ.restrict (thinRandomRowsBall r m)

lemma thinRandomRowsBall_mass (r m : ℕ) :
    Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))) (thinRandomRowsBall r m)=
      volume (ball (0:DVec m) 1)^r := by
  unfold thinRandomRowsBall
  rw [Measure.pi_pi]
  simp

instance thinRandomRowsMeasure_prob (r m : ℕ) : IsProbabilityMeasure (thinRandomRowsMeasure r m) := by
  constructor
  unfold thinRandomRowsMeasure
  rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter,thinRandomRowsBall_mass]
  exact ENNReal.inv_mul_cancel (pow_ne_zero _ ((measure_ball_pos volume (0:DVec m) zero_lt_one).ne'))
    (ENNReal.pow_ne_top measure_ball_lt_top.ne)

theorem thinRandomRowsMeasure_ac (r m : ℕ) :
    thinRandomRowsMeasure r m≪Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m))) := by
  intro s hs
  unfold thinRandomRowsMeasure
  rw [Measure.smul_apply,smul_eq_mul]
  have H := (Measure.restrict_le_self (s:=thinRandomRowsBall r m) (μ:=Measure.pi (fun _ : Fin r=>(volume:Measure (DVec m)))) ) s
  rw [hs] at H
  rw [le_zero_iff.mp H,mul_zero]

/-- The paper's common random subspace has the stated dimension and its
intersection with every actual fixed k-plane is a line almost surely,
under a rotationally natural normalized bounded product of full-volume
row balls. This is a genuine probability measure, not an unspecified
generic-position premise. Direction marginal law remains separate. -/
theorem thinRandomRows_common_line_ae {k m : ℕ} (hk : 1 ≤ k) (hm : k ≤ m)
    (V : Finset (ActualGrassmannian k m)) :
    ∀ᵐ w : Fin (k-1)→DVec m ∂thinRandomRowsMeasure (k-1) m,
      Module.finrank ℝ ↥((Submodule.span ℝ (range w))ᗮ)=m-k+1 ∧
      ∀ W∈V,Module.finrank ℝ ↥(W.val ⊓ (Submodule.span ℝ (range w))ᗮ)=1 := by
  have hR : k-1 ≤ m := by omega
  let J : DVec m→L[ℝ] DVec m := ContinuousLinearMap.id ℝ _
  have hJ : Function.Surjective J := fun x=>⟨x,rfl⟩
  apply (thinRandomRowsMeasure_ac (k-1) m).ae_le
  filter_upwards [thinProjectedRows_independent_ae J hJ hR,
    thinCommon_intersections_ae (r:=k-1) (by omega : k-1≤k) V] with w hw hW
  have hw' : LinearIndependent ℝ w := hw
  refine ⟨?_,?_⟩
  · have H := (Submodule.span ℝ (range w)).finrank_add_finrank_orthogonal
    rw [finrank_span_eq_card hw',Fintype.card_fin,finrank_euclideanSpace_fin] at H
    omega
  · intro W hWV
    have H := hW W hWV
    rw [show k-(k-1)=1 by omega] at H
    exact H

end
end R411
