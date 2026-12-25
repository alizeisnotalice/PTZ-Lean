import R407.ActualTraceExhaustion
import R407.ActualTraceFaithful
import R407.ActualTraceCFC
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]
variable (D:Set (RealMat d)) (hD:MeasurableSet D)
variable (hDX:D⊆nonsingular d)
variable (hU:∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→
      ∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)

lemma actual_bicomm_mul {R:Type*} [Monoid R] (S:Set R) {A B:R}
    (hA:A∈Set.centralizer (Set.centralizer S)) (hB:B∈Set.centralizer (Set.centralizer S)) :
    A*B∈Set.centralizer (Set.centralizer S) := by
  apply Set.mem_centralizer_iff.mpr
  intro T hT
  have h1:Commute T A:=Set.mem_centralizer_iff.mp hA T hT
  have h2:Commute T B:=Set.mem_centralizer_iff.mp hB T hT
  exact h1.mul_right h2

lemma actual_real_smul_trace (c:ℝ) (hc:0≤c) (A:OrbitOp (Γ:=Γ) D) :
    localizedTraceWeight D hD ((c:ℂ) • A)=ENNReal.ofReal c*localizedTraceWeight D hD A := by
  rw [localizedTraceWeight_eq,localizedTraceWeight_eq,ENNReal.mul_iSup]
  congr 1
  funext S
  rw [ENNReal.mul_iSup]
  congr 1
  funext F
  unfold localTraceSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul,ENNReal.ofReal_mul hc]

section Generic
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
lemma actual_square_inner (T:HOp H) (v:H) :
    Complex.re ⟪v,(star T*T) v⟫_ℂ=‖T v‖^2 := by
  change Complex.re ⟪v,ContinuousLinearMap.adjoint T (T v)⟫_ℂ=_
  rw [ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  change Complex.re ((↑(‖T v‖:ℝ):ℂ)^(2:ℕ))=_
  rw [←Complex.ofReal_pow,Complex.ofReal_re]

lemma actual_projection_norm (P:HOp H) (hP:P^2=P) (hS:IsSelfAdjoint P) (v:H) :
    ‖P v‖≤‖v‖ := by
  have h1:star P*P=P:=by rw [hS.star_eq,←pow_two,hP]
  have h2:star (1-P)*(1-P)=1-P := by
    rw [star_sub,star_one,hS.star_eq]
    calc
      _=1-P-P+P*P:=by noncomm_ring
      _=1-P:=by rw [←pow_two,hP];abel
  have hI:=actual_square_inner P v
  rw [h1] at hI
  have hJ:=actual_square_inner (1-P) v
  rw [h2,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,inner_sub_right,Complex.sub_re] at hJ
  have hs:Complex.re ⟪v,v⟫_ℂ=‖v‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) v
  rw [hs] at hJ
  rw [hI] at hJ
  nlinarith [sq_nonneg ‖(1-P) v‖,norm_nonneg (P v),norm_nonneg v]

lemma actual_positive_quad (A:HOp H) (hA:0≤A) (v:H) :
    0≤Complex.re ⟪v,A v⟫_ℂ :=
  ((ContinuousLinearMap.nonneg_iff_isPositive A).mp hA).inner_nonneg_right v

lemma actual_positive_of_selfadj_quad (A:HOp H) (hS:IsSelfAdjoint A)
    (hA:∀v:H,0≤Complex.re ⟪v,A v⟫_ℂ) : 0≤A := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  exact ⟨hS,fun v=>by
    change 0≤Complex.re ⟪A v,v⟫_ℂ
    have he:Complex.re ⟪A v,v⟫_ℂ=Complex.re ⟪v,A v⟫_ℂ:=inner_re_symm (𝕜:=ℂ) _ _
    rw [he]
    exact hA v⟩
end Generic

include ρ hDX hU hdis in
/-- Genuine semifiniteness of the actual localized trace on the entire
spatial group VN algebra. Finite-trace positive compressions are constructed
from genuine finite measure and finite orbit coordinate cuts; the trace bound
uses the actual tracial square theorem and their proved strong exhaustion. -/
theorem localizedTraceWeight_semifinite_square (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) :
    ∃ Y:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,Y n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) ∧
      (∀n,0≤Y n ∧ Y n≤star T*T ∧ localizedTraceWeight D hD (Y n)<∞) ∧
      (∀v,Tendsto (fun n=>Y n v) atTop (𝓝 ((star T*T) v))) ∧
      localizedTraceWeight D hD (star T*T)=⨆n,localizedTraceWeight D hD (Y n) := by
  let P:=orbitFiniteP (Γ:=Γ) D hD
  let V:ℕ→OrbitOp (Γ:=Γ) D:=fun n=>P n*T
  let Y:ℕ→OrbitOp (Γ:=Γ) D:=fun n=>star (V n)*V n
  have hV(n:ℕ):V n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (orbitFiniteP_mem D hD n) hT
  have hY(n:ℕ):Y n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)):=
    actual_bicomm_mul _ (tensorVN_star_mem D hD ρ hDX hU hdis (V n) (hV n)) (hV n)
  have hYeq(n:ℕ):Y n=star T*(P n*T) := by
    unfold Y V
    rw [StarMul.star_mul,(orbitFiniteP_proj D hD n).2.star_eq,←mul_assoc, mul_assoc (star T) (P n) (P n),
      ←pow_two,(orbitFiniteP_proj D hD n).1,mul_assoc]
  have hLeQ(n:ℕ)(v:orbitHilbert (Γ:=Γ) D):Complex.re ⟪v,Y n v⟫_ℂ≤Complex.re ⟪v,(star T*T) v⟫_ℂ := by
    rw [show Y n=star (V n)*V n from rfl,actual_square_inner,actual_square_inner]
    change ‖P n (T v)‖^2≤‖T v‖^2
    exact pow_le_pow_left₀ (norm_nonneg _) (actual_projection_norm (P n)
      (orbitFiniteP_proj D hD n).1 (orbitFiniteP_proj D hD n).2 (T v)) 2
  have hLe(n:ℕ):Y n≤star T*T := by
    rw [ContinuousLinearMap.le_def,←ContinuousLinearMap.nonneg_iff_isPositive]
    apply actual_positive_of_selfadj_quad
    · exact (IsSelfAdjoint.star_mul_self T).sub (IsSelfAdjoint.star_mul_self (V n))
    · intro v
      rw [ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
      exact sub_nonneg.mpr (hLeQ n v)
  have hFinite(n:ℕ):localizedTraceWeight D hD (Y n)<∞ := by
    rw [show Y n=star (V n)*V n from rfl,localizedTraceWeight_tracial ρ D hD hDX hU hdis (V n) (hV n)]
    have hTraceLe:localizedTraceWeight D hD (V n*star (V n))≤
        localizedTraceWeight D hD (((‖T‖^2:ℝ):ℂ) • P n) := by
      apply localizedTraceWeight_mono D hD
      intro v
      rw [show V n*star (V n)=star (star (V n))*star (V n) by simp,actual_square_inner,
        ContinuousLinearMap.smul_apply,inner_smul_right,Complex.re_ofReal_mul]
      have hPs:star (P n)=P n:=(orbitFiniteP_proj D hD n).2.star_eq
      have hP2:star (P n)*P n=P n:=by rw [hPs,←pow_two];exact (orbitFiniteP_proj D hD n).1
      rw [←hP2,actual_square_inner]
      have he:star (V n) v=star T (P n v):=by
        unfold V
        rw [StarMul.star_mul,hPs]
        rfl
      rw [he]
      have hn:‖star T (P n v)‖≤‖T‖*‖P n v‖:=by
        have hnstar:‖star T‖=‖T‖:=(ContinuousLinearMap.adjoint.norm_map T)
        rw [←hnstar]
        exact (star T).le_opNorm (P n v)
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    apply hTraceLe.trans_lt
    rw [actual_real_smul_trace D hD _ (sq_nonneg _) (P n)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (orbitFiniteP_trace_finite D hD n)
  have hStrong(v:orbitHilbert (Γ:=Γ) D):Tendsto (fun n=>Y n v) atTop (𝓝 ((star T*T) v)) := by
    have hconv:=((star T).continuous.tendsto (T v)).comp (orbitFiniteP_strong D hD (T v))
    exact hconv.congr (fun n=>by change star T (P n (T v))=Y n v;rw [hYeq];rfl)
  refine ⟨Y,hY,fun n=>⟨star_mul_self_nonneg (V n),hLe n,hFinite n⟩,hStrong,?_⟩
  exact localizedTraceWeight_normal D hD atTop _ _ hLeQ hStrong

include ρ hDX hU hdis in
theorem localizedTraceWeight_semifinite (A:OrbitOp (Γ:=Γ) D)
    (hA:A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (hPos:0≤A) :
    ∃Y:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,Y n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) ∧
      (∀n,0≤Y n ∧ Y n≤A ∧ localizedTraceWeight D hD (Y n)<∞) ∧
      (∀v,Tendsto (fun n=>Y n v) atTop (𝓝 (A v))) ∧
      localizedTraceWeight D hD A=⨆n,localizedTraceWeight D hD (Y n) := by
  obtain ⟨T,hT,_,hEq⟩:=tensor_positive_sqrt (tensorUnitSet (Γ:=Γ) D hD) A hA hPos
  rw [←hEq]
  exact localizedTraceWeight_semifinite_square ρ D hD hDX hU hdis T hT

theorem localizedTraceWeight_faithful_positive (A:OrbitOp (Γ:=Γ) D)
    (hA:A∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) (hPos:0≤A)
    (hZero:localizedTraceWeight D hD A=0) : A=0 := by
  obtain ⟨T,hT,_,hEq⟩:=tensor_positive_sqrt (tensorUnitSet (Γ:=Γ) D hD) A hA hPos
  rw [←hEq] at hZero ⊢
  rw [localizedTraceWeight_faithful D hD T hT hZero,star_zero,zero_mul]

end
end R407
