import R407.ActualTraceSemifinite
import Mathlib.LinearAlgebra.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (E:Set (RealMat d)) (hE:MeasurableSet E)

def localizedMatrixUnit (t s:Γ) : OrbitOp (Γ:=Γ) D :=
  orbitMatrixUnit D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t s

lemma localizedMatrixUnit_ae (t s:Γ) (f:orbitHilbert (Γ:=Γ) D) :
    (localizedMatrixUnit D hD E hE t s f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈E∧p.1.2=t then f ((p.1.1,s),p.2) else 0 := by
  have he:=orbitMatrixUnit_ae D hD (fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val)
    ((measurable_const.indicator hE).comp measurable_subtype_coe) (by norm_num:0≤(1:ℝ))
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]) t s f
  filter_upwards [he] with p hp
  change localizedMatrixUnit D hD E hE t s f p=_ at hp
  rw [hp]
  by_cases h1:p.1.1.val∈E <;> by_cases h2:p.1.2=t <;> simp [h1,h2]

lemma localizedMatrixUnit_mem (t s:Γ) :
    localizedMatrixUnit D hD E hE t s∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.subset_centralizer_centralizer
  exact ⟨fun x:D=>E.indicator (fun _=>(1:ℂ)) x.val,
    (measurable_const.indicator hE).comp measurable_subtype_coe,1,by norm_num,
    (fun x=>by by_cases hx:x.val∈E <;> simp [hx]),t,s,rfl⟩

/-- True matrix-unit multiplication in the spatial representation. -/
lemma localizedMatrixUnit_mul (t s u v:Γ) :
    localizedMatrixUnit D hD E hE t s*localizedMatrixUnit D hD E hE u v=
      if s=u then localizedMatrixUnit D hD E hE t v else 0 := by
  ext f
  let U:=localizedMatrixUnit (Γ:=Γ) D hD E hE u v
  let V:=localizedMatrixUnit D hD E hE t s
  have hs:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      p.1.2=t → U f ((p.1.1,s),p.2)=
        if p.1.1.val∈E∧s=u then f ((p.1.1,v),p.2) else 0 := by
    have h:= (orbitShiftMap_preserving D hD (t*s⁻¹)).quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD E hE u v f)
    filter_upwards [h] with p hp hpt
    have hts:(t*s⁻¹)⁻¹*t=s:=by group
    simpa only [orbitShiftMap,hpt,hts] using hp
  by_cases hsu:s=u
  · rw [if_pos hsu]
    filter_upwards [localizedMatrixUnit_ae D hD E hE t s (U f),hs,
      localizedMatrixUnit_ae D hD E hE t v f] with p h1 h2 h3
    change V (U f) p=localizedMatrixUnit D hD E hE t v f p
    rw [h1,h3]
    by_cases hp:p.1.1.val∈E∧p.1.2=t
    · rw [if_pos hp,if_pos hp,h2 hp.2,if_pos ⟨hp.1,hsu⟩]
    · simp [hp]
  · rw [if_neg hsu,ContinuousLinearMap.zero_apply]
    filter_upwards [localizedMatrixUnit_ae D hD E hE t s (U f),hs,
      Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2 hz
    change V (U f) p=(0:orbitHilbert (Γ:=Γ) D) p
    rw [h1,hz]
    by_cases hp:p.1.1.val∈E∧p.1.2=t
    · rw [if_pos hp,h2 hp.2,if_neg (fun h=>hsu h.2)];rfl
    · simp [hp]

/-- True adjoint relation, proved by changing the counting/Haar Hilbert
variables with the measure-preserving orbit index shift. -/
lemma localizedMatrixUnit_star (t s:Γ) :
    star (localizedMatrixUnit D hD E hE t s)=localizedMatrixUnit D hD E hE s t := by
  let U:=localizedMatrixUnit (Γ:=Γ) D hD E hE t s
  let V:=localizedMatrixUnit D hD E hE s t
  change ContinuousLinearMap.adjoint U=V
  apply ContinuousLinearMap.ext
  intro g
  apply ext_inner_left ℂ
  intro f
  rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  let μ:=orbitProductMeasure (Γ:=Γ) D
  let R:=orbitShiftMap D (s*t⁻¹)
  have hR:=orbitShiftMap_preserving D hD (s*t⁻¹)
  let Q:((D×Γ)×Γ)≃ᵐ((D×Γ)×Γ):=
    {toFun:=R,invFun:=orbitShiftMap D (s*t⁻¹)⁻¹,
     left_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     right_inv:=by intro p;ext <;> simp [R,orbitShiftMap,mul_assoc],
     measurable_toFun:=hR.measurable,
     measurable_invFun:=(orbitShiftMap_preserving D hD (s*t⁻¹)⁻¹).measurable}
  have hEmb:MeasurableEmbedding R:=Q.measurableEmbedding
  rw [←hR.integral_comp hEmb (fun p=>⟪U f p,g p⟫_ℂ)]
  apply integral_congr_ae
  have hU:=hR.quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD E hE t s f)
  filter_upwards [hU,localizedMatrixUnit_ae D hD E hE s t g] with p hp hq
  change ⟪U f (R p),g (R p)⟫_ℂ=⟪f p,V g p⟫_ℂ
  rw [hp,hq]
  have hts:(s*t⁻¹)⁻¹*s=t:=by group
  have hlabel:((s*t⁻¹)⁻¹*p.1.2=t)↔p.1.2=s := by
    constructor
    · intro h
      have hh:=congrArg (fun a:Γ=>(s*t⁻¹)*a) h
      simpa [mul_assoc] using hh
    · rintro rfl
      exact hts
  change ⟪(if p.1.1.val∈E∧(s*t⁻¹)⁻¹*p.1.2=t then f ((p.1.1,s),p.2) else 0),
    g ((p.1.1,(s*t⁻¹)⁻¹*p.1.2),p.2)⟫_ℂ=
    ⟪f p,(if p.1.1.val∈E∧p.1.2=s then g ((p.1.1,t),p.2) else 0)⟫_ℂ
  rw [hlabel]
  by_cases hx:p.1.1.val∈E∧p.1.2=s
  · rw [if_pos hx,if_pos hx,hx.2,hts]
    have he:((p.1.1,s),p.2)=p:=Prod.ext (Prod.ext rfl hx.2.symm) rfl
    rw [he]
  · simp only [if_neg hx,inner_zero_right,inner_zero_left]

variable {I:Type*} [Fintype I] (ι:I↪Γ)
def finiteBlockOp (A:Matrix I I ℂ) : OrbitOp (Γ:=Γ) D :=
  ∑i:I,∑j:I,A i j • localizedMatrixUnit D hD E hE (ι i) (ι j)

lemma finiteBlockOp_add (A B:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (A+B)=finiteBlockOp D hD E hE ι A+finiteBlockOp D hD E hE ι B := by
  simp only [finiteBlockOp,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
lemma finiteBlockOp_zero : finiteBlockOp D hD E hE ι 0=0 := by simp [finiteBlockOp]
lemma finiteBlockOp_smul (c:ℂ) (A:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (c • A)=c • finiteBlockOp D hD E hE ι A := by
  simp only [finiteBlockOp,Matrix.smul_apply,smul_eq_mul,MulAction.mul_smul,Finset.smul_sum]
lemma finiteBlockOp_star (A:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (star A)=star (finiteBlockOp D hD E hE ι A) := by
  unfold finiteBlockOp
  simp only [Matrix.star_apply,star_sum,star_smul,localizedMatrixUnit_star]
  rw [Finset.sum_comm]
lemma finiteBlockOp_mul (A B:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι (A*B)=
      finiteBlockOp D hD E hE ι A * finiteBlockOp D hD E hE ι B := by
  classical
  let U:=localizedMatrixUnit (Γ:=Γ) D hD E hE
  have hUnit(i j:I):U (ι i) (ι j)*finiteBlockOp D hD E hE ι B=
      ∑l:I,B j l • U (ι i) (ι l) := by
    unfold finiteBlockOp
    simp only [Finset.mul_sum,mul_smul_comm]
    change (∑k:I,∑l:I,B k l • (localizedMatrixUnit D hD E hE (ι i) (ι j)*
       localizedMatrixUnit D hD E hE (ι k) (ι l)))=_
    simp only [localizedMatrixUnit_mul, ι.injective.eq_iff,smul_ite,smul_zero]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.sum_eq_single j]
    · simp [U]
    · intro k hk hne; simp [Ne.symm hne]
    · simp
  symm
  calc
    _=∑i:I,∑j:I,A i j • (U (ι i) (ι j)*finiteBlockOp D hD E hE ι B):=by
      unfold finiteBlockOp
      simp only [Finset.sum_mul,smul_mul_assoc,U]
    _=∑i:I,∑j:I,∑l:I,(A i j*B j l) • U (ι i) (ι l):=by
      simp_rw [hUnit,Finset.smul_sum,smul_smul]
    _=finiteBlockOp D hD E hE ι (A*B):=by
      unfold finiteBlockOp
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      simp only [Matrix.mul_apply,Finset.sum_smul,U]

/-- Actual finite matrix *-representation (not normalized, not unital;
the image of the identity is the finite corner projection). -/
def finiteBlockHom : Matrix I I ℂ →⋆ₙₐ[ℂ] OrbitOp (Γ:=Γ) D where
  toFun := finiteBlockOp D hD E hE ι
  map_zero' := finiteBlockOp_zero D hD E hE ι
  map_add' := finiteBlockOp_add D hD E hE ι
  map_mul' := finiteBlockOp_mul D hD E hE ι
  map_smul' := finiteBlockOp_smul D hD E hE ι
  map_star' := finiteBlockOp_star D hD E hE ι

end
end R407
