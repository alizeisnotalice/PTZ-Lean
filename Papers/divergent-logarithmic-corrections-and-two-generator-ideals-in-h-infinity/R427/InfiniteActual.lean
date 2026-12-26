import R427.InfiniteColumn
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
variable (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t)

def infTau (z : ℂ) : ℂ→L[ℂ] InfOutput := columnOp (infTauVector ψ hp z)
lemma infTau_diff : DifferentiableOn ℂ (infTau ψ hp) unitDisk :=
  (ContinuousLinearMap.smulRightL ℂ ℂ InfOutput (ContinuousLinearMap.id ℂ ℂ)).differentiable.comp_differentiableOn
    (infTauVector_diff ψ hp)
lemma infTau_norm {z : ℂ} (hz : z∈unitDisk) : ‖infTau ψ hp z‖≤ infTauBound ψ hp := by
  apply ContinuousLinearMap.opNorm_le_bound _ (infTauBound_nonneg ψ hp)
  intro a
  rw [infTau,columnOp_apply,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (infTauVector_norm ψ hp hz) (norm_nonneg a)

lemma infF_single {z : ℂ} (hz : z∈unitDisk) (i : ℕ) (u : TwoHilbert) :
    infF ψ hp z (lp.single 2 i u)=lp.single 2 i (infRow ψ hp i z u) := by
  apply lp.ext
  funext j
  rw [infF_apply ψ hp hz,lp.single_apply,lp.single_apply,Pi.single_apply,Pi.single_apply]
  split <;> simp_all
lemma infF_adjoint_apply {z : ℂ} (hz : z∈unitDisk) (v : InfOutput) (i : ℕ) :
    (infF ψ hp z).adjoint v i=(infRow ψ hp i z).adjoint (v i) := by
  apply ext_inner_right ℂ
  intro u
  have H := (infF ψ hp z).adjoint_inner_left (lp.single 2 i u) v
  rw [lp.inner_single_right,infF_single ψ hp hz,lp.inner_single_right,
    ← (infRow ψ hp i z).adjoint_inner_left] at H
  exact H
lemma row_comp_adj_eq_mass (T : TwoHilbert→L[ℂ] ℂ) (a : ℂ) : T (T.adjoint a)=(‖T‖^2:ℝ)*a := by
  have ha : T.adjoint a=a • rowRieszMap T := by rw [rowRieszMap_apply,← map_smul]; simp
  rw [ha,map_smul,smul_eq_mul,mul_comm]
  have H := T.adjoint_inner_left (T.adjoint 1) 1
  rw [inner_self_eq_norm_sq_to_K,RCLike.inner_apply] at H
  simp only [map_one,mul_one] at H
  rw [← rowRieszMap_apply,rowRiesz_norm] at H
  rw [← H,Complex.ofReal_pow]; rfl
lemma infA_diagonal {z : ℂ} (hz : z∈unitDisk) (v : InfOutput) (i : ℕ) :
    ((infF ψ hp z).comp (infF ψ hp z).adjoint) v i=(infMass ψ hp i z:ℂ)*v i := by
  rw [ContinuousLinearMap.comp_apply,infF_apply ψ hp hz,infF_adjoint_apply ψ hp hz,row_comp_adj_eq_mass,infRow_sq]
/-- True quadratic-form order of the bounded diagonal operator obtained from
the pointwise functional calculus of A=F F*. No inverse of A is assumed. -/
lemma infTau_matrix_order {z : ℂ} (hz : z∈unitDisk) (v : InfOutput) :
    ‖(infTau ψ hp z).adjoint v‖^2≤∑' i,(infWeight ψ hp i z)^2*‖v i‖^2 := by
  let s := fun i=>(infWeight ψ hp i z)^2
  have hs : ∀ i,0<s i := fun i=>sq_pos_of_pos (infWeight_pos ψ hp i hz)
  have hsum : Summable (fun i=>s i*‖v i‖^2) := by
    apply ((l2Seq_summable v).mul_left ((ψ 0)^2)).of_nonneg_of_le
    · intro i; exact mul_nonneg (hs i).le (sq_nonneg _)
    · intro i
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (infWeight_pos ψ hp i hz).le (infWeight_le ψ hp i hz) 2) (sq_nonneg _)
  have hfin : ∀ K : ℕ,‖∑ i∈range K,inner ℂ (v i) (infTauVector ψ hp z i)‖^2≤∑ i∈range K,s i*‖v i‖^2 := by
    intro K
    have H := finite_weighted_inner_CS (range K) s (fun i=>infTauVector ψ hp z i) (fun i=>v i)
      (fun i=>(hs i).le) (fun i hi=>((ne_of_gt (hs i)) hi).elim)
    have hfilter : (range K).filter (fun i=>0<s i)=range K := Finset.filter_true_of_mem (fun i _=>hs i)
    rw [hfilter] at H
    exact H.trans (by
      have H' := infNormalized_budget ψ hp hz (range K)
      exact mul_le_of_le_one_left (sum_nonneg (fun i _=>mul_nonneg (hs i).le (sq_nonneg _))) H')
  have H1 := (lp.hasSum_inner (𝕜:=ℂ) v (infTauVector ψ hp z)).tendsto_sum_nat.norm.pow 2
  have H2 := hsum.tendsto_sum_tsum_nat
  have H := le_of_tendsto_of_tendsto H1 H2 (Filter.Eventually.of_forall hfin)
  rw [infTau,columnOp_adjoint,norm_inner_symm]
  exact H

def infFirstProjection (i : ℕ) : InfDomain→L[ℂ] ℂ := (hfst : TwoHilbert→L[ℂ] ℂ).comp (l2Projection i)
def infSecondProjection (i : ℕ) : InfDomain→L[ℂ] ℂ := (hsnd : TwoHilbert→L[ℂ] ℂ).comp (l2Projection i)
@[simp] lemma infFirstProjection_apply (i : ℕ) (v : InfDomain) : infFirstProjection i v=(v i).1 := rfl
@[simp] lemma infSecondProjection_apply (i : ℕ) (v : InfDomain) : infSecondProjection i v=(v i).2 := rfl
lemma infSolution_forced {g : ℂ→InfDomain} (hg : DifferentiableOn ℂ g unitDisk)
    (hEq : ∀ z∈unitDisk,infF ψ hp z (g z)=infTauVector ψ hp z) (i : ℕ) :
    (vectorTaylorCoeff g (infN ψ hp i-1) i).1=
      (twoRowForcedCoeff (infDelta ψ hp i) 2 (infScale ψ hp*infQ ψ hp i) (infN ψ hp i):ℂ) := by
  let g1 := fun z=>infFirstProjection i (g z)
  let g2 := fun z=>infSecondProjection i (g z)
  have hg1 := (infFirstProjection i).differentiable.comp_differentiableOn hg
  have hg2 := (infSecondProjection i).differentiable.comp_differentiableOn hg
  have hN := show 1≤ infN ψ hp i from by have := infN_ge_two ψ hp i; omega
  have he := monomial_forced_coefficient (infDelta_pos ψ hp i) hN hg1 hg2
      (p:=2) (c:=infScale ψ hp*infQ ψ hp i) ?_
  · have H := vectorTaylorCoeff_scalar_projection hg (infFirstProjection i) (infN ψ hp i-1)
    have H' : vectorTaylorCoeff g1 (infN ψ hp i-1)=actualTaylorCoeff g1 (infN ψ hp i-1) := by
      simp [vectorTaylorCoeff,actualTaylorCoeff,smul_eq_mul]
    change actualTaylorCoeff g1 (infN ψ hp i-1)=_ at he
    rw [H',he] at H
    exact H.symm
  · intro z hz
    have H := congrArg (fun u : InfOutput=>u i) (hEq z hz)
    simpa [infF_apply ψ hp hz,infRow,twoMonomialRow_apply,infTauVector_apply ψ hp hz,infTauScalar,infBaseTau,g1,g2] using H

def infForcedConst : ℝ := infScale ψ hp*(2:ℝ)^(-(1/2:ℝ))*Real.exp (-(1/4:ℝ))
lemma infForcedConst_pos : 0< infForcedConst ψ hp := by
  unfold infForcedConst
  exact mul_pos (mul_pos (infScale_pos ψ hp) (Real.rpow_pos_of_pos (by norm_num) _)) (Real.exp_pos _)
lemma infForced_lower (i : ℕ) : infForcedConst ψ hp*infQ ψ hp i≤
    twoRowForcedCoeff (infDelta ψ hp i) 2 (infScale ψ hp*infQ ψ hp i) (infN ψ hp i) := by
  let δ := infDelta ψ hp i
  let N := infN ψ hp i
  let L := infL ψ hp i
  have hδ := infDelta_pos ψ hp i
  have hδ1 := infDelta_le_one ψ hp i
  have hN := infN_ge_two ψ hp i
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have : 2≤N := hN; omega)
  have hL := infL_pos ψ hp i
  have hlarge : 4*L≤N := separatedDegree_large (infL ψ hp) (infL_pos ψ hp) i
  have hbase : (2:ℝ)^(-(1/2:ℝ))≤(1+δ^2)^((1-2:ℝ)/2) := by
    rw [show -(1/2:ℝ)=(1-2)/2 by norm_num]
    exact Real.rpow_le_rpow_of_exponent_nonpos (by positivity) (by nlinarith) (by norm_num)
  have hpow : δ^((2:ℝ)-radialSharpAlpha N-1)=Real.exp (-L/N) := by
    rw [sharpAlpha_exact (by omega),show (2:ℝ)-(1-1/(N:ℝ))-1=1/(N:ℝ) by ring,Real.rpow_def_of_pos hδ]
    change Real.exp (Real.log (Real.exp (-L))*(1/(N:ℝ)))=_
    rw [Real.log_exp]
    congr 1; ring
  have hE : Real.exp (-(1/4:ℝ))≤Real.exp (-L/N) := by
    apply Real.exp_le_exp.mpr
    have H := (div_le_iff₀ hN0).2 (show L≤(1/4:ℝ)*N by linarith)
    rw [neg_div]; linarith
  unfold twoRowForcedCoeff infForcedConst
  change _≤(infScale ψ hp*infQ ψ hp i)*(1+δ^2)^((1-2:ℝ)/2)*δ^((2:ℝ)-radialSharpAlpha N-1)
  rw [hpow]
  have hc : 0≤ infScale ψ hp*infQ ψ hp i := mul_nonneg (infScale_pos ψ hp).le (infQ_pos ψ hp i).le
  calc
    _ = (infScale ψ hp*infQ ψ hp i)*(2:ℝ)^(-(1/2:ℝ))*Real.exp (-(1/4:ℝ)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hbase hc) hE (Real.exp_nonneg _)
      (mul_nonneg hc (Real.rpow_nonneg (by positivity) _))

lemma inf_no_coeff_solution {g : ℂ→InfDomain} (hg : DifferentiableOn ℂ g unitDisk)
    (hEq : ∀ z∈unitDisk,infF ψ hp z (g z)=infTauVector ψ hp z) :
    ¬ Summable (fun n=>‖vectorTaylorCoeff g n‖^2) := by
  intro hs
  let C := infForcedConst ψ hp
  let y := vectorTaylorCoeff g
  have hC : 0<C := infForcedConst_pos ψ hp
  have H : ∀ J : ℕ,∑ i∈range J,C^2*infQ ψ hp i^2≤∑' n,‖y n‖^2 := by
    intro J
    let K := infN ψ hp J+1
    have hK : ∀ i∈range J,infN ψ hp i-1<K := by
      intro i hi
      have H := (infN_strict ψ hp).monotone (Nat.le_of_lt (mem_range.mp hi))
      unfold K; omega
    calc
      _ ≤ ∑ i∈range J,‖(y (infN ψ hp i-1) i).1‖^2 := by
        apply sum_le_sum
        intro i hi
        rw [infSolution_forced ψ hp hg hEq i,Complex.norm_real,Real.norm_eq_abs,sq_abs,← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hC.le (infQ_pos ψ hp i).le) (infForced_lower ψ hp i) 2
      _ ≤ ∑ i∈range J,∑ n∈range K,‖y n i‖^2 := by
        apply sum_le_sum
        intro i hi
        apply le_trans _ (single_le_sum (f:=fun n=>‖y n i‖^2) (fun _ _=>sq_nonneg _) (mem_range.mpr (hK i hi)))
        change ‖(y (infN ψ hp i-1) i).1‖^2≤‖y (infN ψ hp i-1) i‖^2
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ = ∑ n∈range K,∑ i∈range J,‖y n i‖^2 := by rw [sum_comm]
      _ ≤ ∑ n∈range K,‖y n‖^2 := by
        apply sum_le_sum
        intro n _
        rw [l2Seq_norm_sq]
        exact (l2Seq_summable (y n)).sum_le_tsum _ (fun _ _=>sq_nonneg _)
      _ ≤ _ := hs.sum_le_tsum _ (fun _ _=>sq_nonneg _)
  exact infQ_not_summable ψ hp ((summable_mul_left_iff (pow_ne_zero _ (ne_of_gt hC))).mp
    (summable_of_sum_range_le (fun _=>by positivity) H))
end
end R427
