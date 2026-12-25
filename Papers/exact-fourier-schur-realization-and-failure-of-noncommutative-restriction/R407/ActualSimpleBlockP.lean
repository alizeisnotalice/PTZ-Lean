import R407.ActualBlockTraceP
import R407.ActualSimpleSchur
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable {I K:Type*} [Fintype I] [Fintype K] (ι:I↪Γ)
local instance : CStarAlgebra (Matrix I I ℂ) where

lemma localizedMatrixUnit_disjoint (E S:Set (RealMat d)) (hE:MeasurableSet E)
    (hS:MeasurableSet S) (hES:Disjoint E S) (t s u v:Γ) :
    localizedMatrixUnit D hD E hE t s*localizedMatrixUnit D hD S hS u v=0 := by
  ext f
  let U:=localizedMatrixUnit D hD S hS u v
  let V:=localizedMatrixUnit D hD E hE t s
  have hs:∀ᵐ p∂orbitProductMeasure (Γ:=Γ) D,
      p.1.2=t → U f ((p.1.1,s),p.2)=
        if p.1.1.val∈S∧s=u then f ((p.1.1,v),p.2) else 0 := by
    have h:=(orbitShiftMap_preserving D hD (t*s⁻¹)).quasiMeasurePreserving.ae (localizedMatrixUnit_ae D hD S hS u v f)
    filter_upwards [h] with p hp hpt
    have hts:(t*s⁻¹)⁻¹*t=s:=by group
    simpa only [orbitShiftMap,hpt,hts] using hp
  filter_upwards [localizedMatrixUnit_ae D hD E hE t s (U f),hs,
    Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p h1 h2 hz
  change V (U f) p=(0:orbitHilbert (Γ:=Γ) D) p
  rw [h1,hz]
  by_cases hp:p.1.1.val∈E∧p.1.2=t
  · rw [if_pos hp,h2 hp.2,if_neg (fun h=>Set.disjoint_left.mp hES hp.1 h.1)]
    rfl
  · simp [hp]

lemma finiteBlockOp_disjoint (E S:Set (RealMat d)) (hE:MeasurableSet E)
    (hS:MeasurableSet S) (hES:Disjoint E S) (A B:Matrix I I ℂ) :
    finiteBlockOp D hD E hE ι A*finiteBlockOp D hD S hS ι B=0 := by
  simp [finiteBlockOp,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    localizedMatrixUnit_disjoint D hD E S hE hS hES]

variable (S:K→Set (RealMat d)) (hm:∀k,MeasurableSet (S k))
variable (hS:Pairwise (fun a b=>Disjoint (S a) (S b)))

def simpleBlockOp (A:K→Matrix I I ℂ) : OrbitOp (Γ:=Γ) D :=
  ∑k:K,finiteBlockOp D hD (S k) (hm k) ι (A k)

include hS in
lemma simpleBlockOp_mul (A B:K→Matrix I I ℂ) :
    simpleBlockOp D hD ι S hm (A*B)=simpleBlockOp D hD ι S hm A*simpleBlockOp D hD ι S hm B := by
  classical
  symm
  calc
    _=∑i:K,∑j:K,finiteBlockOp D hD (S i) (hm i) ι (A i)*finiteBlockOp D hD (S j) (hm j) ι (B j):=by
      unfold simpleBlockOp
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _=simpleBlockOp D hD ι S hm (A*B):=by
      unfold simpleBlockOp
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · exact (finiteBlockOp_mul D hD (S i) (hm i) ι (A i) (B i)).symm
      · intro j hj hji
        exact finiteBlockOp_disjoint D hD ι (S i) (S j) (hm i) (hm j) (hS (Ne.symm hji)) (A i) (B j)
      · simp

include hS in
def simpleBlockHom : (K→Matrix I I ℂ)→⋆ₙₐ[ℂ] OrbitOp (Γ:=Γ) D where
  toFun:=simpleBlockOp D hD ι S hm
  map_zero':=by simp [simpleBlockOp,finiteBlockOp_zero]
  map_add':=by intro A B;simp [simpleBlockOp,finiteBlockOp_add,Finset.sum_add_distrib]
  map_mul':=simpleBlockOp_mul D hD ι S hm hS
  map_smul':=by intro c A;simp [simpleBlockOp,finiteBlockOp_smul,Finset.smul_sum]
  map_star':=by intro A;simp [simpleBlockOp,finiteBlockOp_star,star_sum]

include hS in
lemma simpleBlockOp_cfc (A:K→Matrix I I ℂ) (hA:∀k,IsSelfAdjoint (A k)) (f:ℝ→ℝ)
    (hf:Continuous f) (hf0:f 0=0) :
    simpleBlockOp D hD ι S hm (fun k=>cfc f (A k))=
      cfc f (simpleBlockOp D hD ι S hm A) := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let L:(K→Matrix I I ℂ)→ₗ[ℂ] OrbitOp (Γ:=Γ) D :=
    {toFun:=φ,map_add':=fun A B=>map_add φ A B,map_smul':=fun c A=>map_smul φ c A}
  have hφ:Continuous φ:=L.continuous_of_finiteDimensional
  have hA':IsSelfAdjoint A:=by
    change star A=A
    funext k
    exact (hA k).star_eq
  have hφA:IsSelfAdjoint (φ A):=hA'.map φ
  have hh:=φ.map_cfcₙ f A hf.continuousOn hf0 hφ hA' hφA
  rw [cfcₙ_map_pi (S:=ℂ) f A hf.continuousOn hA' hA] at hh
  simp_rw [cfcₙ_eq_cfc hf.continuousOn hf0] at hh
  exact hh

lemma actual_trace_nonnegative_sum {J:Type*} (F:Finset J) (B:J→OrbitOp (Γ:=Γ) D)
    (hMem:∀j∈F,B j∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)))
    (hPos:∀j∈F,orbitNonnegative D (B j)):
    localizedTraceWeight D hD (∑j∈F,B j)=∑j∈F,localizedTraceWeight D hD (B j) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [localizedTraceWeight_zero]
  | @insert j F hj ih =>
    simp only [Finset.sum_insert hj]
    have hmF(k: J)(hk:k∈F):B k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
      hMem k (Finset.mem_insert_of_mem hk)
    have hpF(k:J)(hk:k∈F):orbitNonnegative D (B k):=hPos k (Finset.mem_insert_of_mem hk)
    have hsumMem:(∑k∈F,B k)∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
      simpa only [one_smul] using actual_bicomm_sum_smul D hD F (fun _=>(1:ℂ)) B hmF
    have hsumPos:orbitNonnegative D (∑k∈F,B k):=by
      intro v
      simp only [ContinuousLinearMap.sum_apply,inner_sum,Complex.re_sum]
      exact Finset.sum_nonneg (fun k hk=>hpF k hk v)
    rw [localizedTraceWeight_add D hD _ _ (hMem j (Finset.mem_insert_self _ _)) hsumMem
       (hPos j (Finset.mem_insert_self _ _)) hsumPos,ih hmF hpF]

/-- Real-valued p norm expression on the finite-trace core only. The
full weight remains ENNReal; this is never used for infinite-trace inputs. -/
def finiteOrbitTracePNorm (p:ℝ) (A:OrbitOp (Γ:=Γ) D) : ℝ :=
  (localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star A*A))).toReal^(1/p)

include ρ hDX hU hdis hS in
/-- The full actual operator trace norm on every finite disjoint simple
matrix field, all p>0, equals the integrated Schatten expression. -/
theorem actual_simpleBlock_pnorm (A:K→Matrix I I ℂ) {p:ℝ} (hp:0<p)
    (hSD:∀k,S k⊆D) (hSf:∀k,volume (S k)<∞) :
    finiteOrbitTracePNorm D hD p (simpleBlockOp D hD ι S hm A)=
      actualSimpleSchatten (volume:Measure (RealMat d)) S A p := by
  let φ:=simpleBlockHom D hD ι S hm hS
  let B:K→Matrix I I ℂ:=star A*A
  let f:ℝ→ℝ:=fun t=>t^(p/2)
  have hf:Continuous f:=Real.continuous_rpow_const (by positivity)
  have hf0:f 0=0:=Real.zero_rpow (by positivity)
  have hB(k:K):IsSelfAdjoint (B k):=IsSelfAdjoint.star_mul_self (A k)
  have hφB:φ B=star (φ A)*φ A:=by rw [show B=star A*A from rfl,map_mul,map_star]
  have he:cfc f (star (φ A)*φ A)=∑k:K,cfc f
      (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k)) := by
    rw [←hφB]
    change cfc f (simpleBlockOp D hD ι S hm B)=_
    rw [←simpleBlockOp_cfc D hD ι S hm hS B hB f hf hf0]
    unfold simpleBlockOp
    apply Finset.sum_congr rfl
    intro k hk
    rw [finiteBlockOp_cfc D hD (S k) (hm k) ι (B k) (hB k) f hf hf0]
    change cfc f (finiteBlockOp D hD (S k) (hm k) ι (star (A k)*A k))=_
    rw [finiteBlockOp_mul,finiteBlockOp_star]
  let V:=fun k:K=>cfc f (star (finiteBlockOp D hD (S k) (hm k) ι (A k))*finiteBlockOp D hD (S k) (hm k) ι (A k))
  have hVMem(k:K):V k∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
    have hM:=finiteBlockOp_mem D hD (S k) (hm k) ι (A k)
    apply tensor_cfc_mem_of_bicommutant
    · exact actual_bicomm_mul _ (tensorVN_star_mem D hD ρ hDX hU hdis _ hM) hM
    · exact IsSelfAdjoint.star_mul_self _
    · exact hf
  have hVPos(k:K):0≤V k := by
    apply cfc_nonneg
    intro x hx
    exact Real.rpow_nonneg (spectrum_nonneg_of_nonneg (star_mul_self_nonneg _) hx) _
  change ((localizedTraceWeight D hD (cfc f (star (φ A)*φ A))).toReal)^(1/p)=_
  rw [he,actual_trace_nonnegative_sum D hD Finset.univ V (fun k _=>hVMem k)
    (fun k _ v=>actual_positive_quad (V k) (hVPos k) v)]
  simp_rw [V,show f=(fun t:ℝ=>t^(p/2)) from rfl,finiteBlock_actual_trace_pow ρ D hD hDX hU hdis _ _ ι _ hp (hSD _) (hSf _)]
  rw [actualSimpleSchatten_eq volume S A hp hS hm hSf]
  congr 1
  rw [ENNReal.toReal_sum (fun k hk=>ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hSf k).ne)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [ENNReal.toReal_mul]
  let w:ℝ:=∑i:I,Real.rpow ((Matrix.posSemidef_conjTranspose_mul_self (A k)).1.eigenvalues i) (p/2)
  have hw:0≤w:=Finset.sum_nonneg (fun i _=>Real.rpow_nonneg
    ((Matrix.posSemidef_conjTranspose_mul_self (A k)).eigenvalues_nonneg i) _)
  change (ENNReal.ofReal w).toReal*(volume (S k)).toReal=(volume (S k)).toReal*(w^(1/p))^p
  rw [ENNReal.toReal_ofReal hw,←Real.rpow_mul hw,show (1/p)*p=1 by field_simp,Real.rpow_one,mul_comm]


end
end R407
