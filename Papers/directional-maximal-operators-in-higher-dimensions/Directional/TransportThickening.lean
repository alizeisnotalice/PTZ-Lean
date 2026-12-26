import Directional.FiniteThickening
import Mathlib.MeasureTheory.Measure.Haar.Unique

namespace Directional
open Set MeasureTheory Bornology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000

section Haar
variable {X Y:Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

def scaleEquiv (b:ℝ) (hb:b≠0):Y≃ₗ[ℝ]Y where
  toFun y:=b•y
  invFun y:=b⁻¹•y
  map_add' x y:=smul_add _ _ _
  map_smul' a y:=smul_comm _ _ _
  left_inv y:=by dsimp only; rw [smul_smul,inv_mul_cancel₀ hb,one_smul]
  right_inv y:=by dsimp only; rw [smul_smul,mul_inv_cancel₀ hb,one_smul]

/-- Under an arbitrary invertible linear change between the actual
finite-dimensional spaces, both true Haar volumes are multiplied by
the same positive scalar. -/
theorem actual_haar_image_scaling (U:X≃ₗ[ℝ]Y)
    (μ:Measure X) (ν:Measure Y) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]:
    ∃ c:ℝ,0<c ∧ ∀ E:Set X,MeasurableSet E→ν.real (U '' E)=c*μ.real E:=by
  let L:=U.symm.toContinuousLinearEquiv
  let ν':Measure X:=ν.map L
  letI : ν'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L ν
  let c:=Measure.addHaarScalarFactor ν' μ
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν' μ
  have he:ν'=c•μ:=Measure.isAddLeftInvariant_eq_smul ν' μ
  refine ⟨(c:ℝ),by exact_mod_cast hc,fun E hE=>?_⟩
  have hp:L ⁻¹' E=U '' E:=by
    ext y;constructor
    · intro hy;exact ⟨U.symm y,hy,U.apply_symm_apply y⟩
    · rintro ⟨x,hx,rfl⟩
      change U.symm (U x)∈E
      simpa using hx
  have hh:=congrArg (fun m:Measure X=>m E) he
  change ν.map L E=(c•μ) E at hh
  rw [Measure.map_apply L.continuous.measurable hE,hp,Measure.smul_apply] at hh
  simp only [measureReal_def,hh]
  change (((c:ℝ≥0∞)*μ E).toReal)=(c:ℝ)*(μ E).toReal
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal]

lemma actual_segment_image (U:X≃ₗ[ℝ]Y) (c v:X):
    U '' centeredSegment c v=centeredSegment (U c) (U v):=by
  ext y
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,by simp⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨c+t•v,⟨t,ht,rfl⟩,by simp⟩

lemma linear_image_open (U:X≃ₗ[ℝ]Y) {E:Set X} (hE:IsOpen E):IsOpen (U '' E):=
  U.toContinuousLinearEquiv.isOpenMap E hE

lemma linear_image_bounded (U:X≃ₗ[ℝ]Y) {E:Set X} (hE:IsBounded E):IsBounded (U '' E):=
  U.toContinuousLinearEquiv.toContinuousLinearMap.lipschitz.isBounded_image hE
end Haar

section Transport
variable {X V:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Literal thickening after transportation (arbitrary invertible U),
with an extra explicit common dilation b and preservation of all
allowed axes. Each direction is a true transformed segment
displacement, not a coordinate approximation. -/
theorem actual_thickening_transport {I:Type*} [Fintype I]
    (μ:Measure X) (ν:Measure V) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    (U:X≃ₗ[ℝ]V) (v:I→X) (hv:∀ i,v i≠0)
    {E F:Set X} (hE:IsOpen E) (hF:IsOpen F) (hEb:IsBounded E) (hFb:IsBounded F)
    (hEp:0<μ.real E) (hFp:0<μ.real F) {A δ γ:ℝ} (hA:1≤A) (hδ:0<δ)
    (hγ:0<γ) (hγ1:γ<1)
    (hseg:∀ z∈F,∃ i c,centeredSegment c (v i)⊆E ∧ ∃ t:ℝ,|t|<A/2 ∧ z=c+t•v i):
    ∃ b:ℝ,0<b ∧ ∃ S:Finset (ActualTube V),S.Nonempty ∧
      (∀ P∈S,P.admissible δ ∧ ∃ i,P.displacement=b•U (v i)) ∧
      0<ν.real (tubeUnion S 1) ∧
      (1-γ)*(μ.real F/μ.real E)≤ν.real (tubeUnion S A)/ν.real (tubeUnion S 1):=by
  classical
  let b:ℝ:=1+∑ i,‖U (v i)‖⁻¹
  have hb:0<b:=by dsimp [b];positivity
  have hvp (i:I):0<‖U (v i)‖:=norm_pos_iff.mpr
    (fun he=>hv i (U.injective (he.trans U.map_zero.symm)))
  have hbnd (i:I):‖U (v i)‖⁻¹≤b:=by
    dsimp [b]
    exact (Finset.single_le_sum (fun j _=>inv_nonneg.mpr (norm_nonneg (U (v j)))) (Finset.mem_univ i)).trans
      (by linarith)
  let L:X≃ₗ[ℝ]V:=U.trans (scaleEquiv b hb.ne')
  have hL (u:X):L u=b•U u:=rfl
  have hvL (i:I):1≤‖L (v i)‖:=by
    rw [hL,norm_smul,Real.norm_eq_abs,abs_of_pos hb]
    have H:=mul_le_mul_of_nonneg_right (hbnd i) (hvp i).le
    rw [inv_mul_cancel₀ (hvp i).ne'] at H
    exact H
  obtain ⟨c,hcp,hc⟩:=actual_haar_image_scaling L μ ν
  have hE':ν.real (L '' E)=c*μ.real E:=hc E hE.measurableSet
  have hF':ν.real (L '' F)=c*μ.real F:=hc F hF.measurableSet
  have hseg':∀ z∈L '' F,∃ i q,centeredSegment q (L (v i))⊆L '' E ∧
      ∃ t:ℝ,|t|<A/2 ∧ z=q+t•L (v i):=by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨i,q,hqe,t,ht,rfl⟩:=hseg x hx
    refine ⟨i,L q,?_,t,ht,by simp⟩
    rw [←actual_segment_image]
    exact image_mono hqe
  obtain ⟨S,hS,hAdm,hSpos,hgain⟩:=actual_finite_thickening ν (fun i=>L (v i)) hvL
    (linear_image_open L hE) (linear_image_open L hF) (linear_image_bounded L hEb)
    (linear_image_bounded L hFb) (by rw [hE'];exact mul_pos hcp hEp)
    (by rw [hF'];exact mul_pos hcp hFp) hA hδ hγ hγ1 hseg'
  rw [hE',hF',mul_div_mul_left _ _ hcp.ne'] at hgain
  refine ⟨b,hb,S,hS,?_,hSpos,hgain⟩
  intro P hP
  obtain ⟨hadm,i,hi⟩:=hAdm P hP
  exact ⟨hadm,i,hi.trans (hL _)⟩
end Transport
end
end Directional
