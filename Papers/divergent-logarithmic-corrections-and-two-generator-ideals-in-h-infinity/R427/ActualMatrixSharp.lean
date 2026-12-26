import R427.SeparatedPeaks

/-! Finite-sharp matrix lower construction with actual analytic operator data. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
local notation "conj" => starRingEnd ℂ
set_option maxHeartbeats 1500000

def columnOp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (v : W) : ℂ→L[ℂ] W :=
  (ContinuousLinearMap.smulRightL ℂ ℂ W (ContinuousLinearMap.id ℂ ℂ)) v
@[simp] lemma columnOp_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (v : W) (u : ℂ) :
    columnOp v u=u • v := rfl
lemma columnOp_diff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {v : ℂ→W}
    (hv : Differentiable ℂ v) : Differentiable ℂ (fun z=>columnOp (v z)) :=
  (ContinuousLinearMap.smulRightL ℂ ℂ W (ContinuousLinearMap.id ℂ ℂ)).differentiable.comp hv
lemma columnOp_adjoint {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (v w : W) : (columnOp v).adjoint w=⟪v,w⟫ := by
  have h := (columnOp v).adjoint_inner_left (1:ℂ) w
  rw [columnOp_apply,one_smul,RCLike.inner_apply,one_mul] at h
  have H := congrArg (starRingEnd ℂ) h
  simpa [inner_conj_symm] using H

lemma column_diagonal_order {d : ℕ} (v : ℂ→Output (d:=d)) (A : Fin d→ℂ→ℝ) (p : ℝ)
    (hA : ∀ i z,z∈unitDisk → 0<A i z)
    (hbudget : ∀ z∈unitDisk,∑ i,‖v z i‖^2/(A i z)^p≤1) :
    DiagonalOrder (fun z=>columnOp (v z)) A p := by
  classical
  intro z hz u
  rw [columnOp_adjoint,PiLp.inner_apply]
  let s := fun i=>(A i z)^p
  have hs : ∀ i,0<s i := fun i=>Real.rpow_pos_of_pos (hA i z hz) _
  have hS : Finset.filter (fun i : Fin d=>0<s i) (univ:Finset (Fin d))=(univ:Finset (Fin d)) := by
    ext i; simp [hs i]
  have H := finite_weighted_inner_CS (univ:Finset (Fin d)) s (fun i=>v z i) (fun i=>u i)
    (fun i=>(hs i).le) (fun i he=>False.elim (ne_of_gt (hs i) he))
  rw [hS] at H
  have he : ‖∑ i,⟪v z i,u i⟫‖=‖∑ i,⟪u i,v z i⟫‖ := by
    rw [← Complex.norm_conj, map_sum]
    simp only [inner_conj_symm]
  rw [he]
  exact H.trans (mul_le_of_le_one_left (sum_nonneg (fun i _=>mul_nonneg (hs i).le (sq_nonneg _))) (hbudget z hz))

def matrixSharpL (p : ℝ) (d : ℕ) : ℝ := Real.log (d+1)/(2*(p-1))
def matrixSharpDelta (p : ℝ) (d : ℕ) : ℝ := Real.exp (-matrixSharpL p d)
def matrixSharpDegree (p : ℝ) (d : ℕ) (i : ℕ) : ℕ := separatedDegree (fun _=>matrixSharpL p d) i
def matrixSharpBudget (p : ℝ) : ℝ := (2*Real.exp (1/2))^p+2
def matrixSharpScale (p : ℝ) : ℝ := (Real.sqrt (matrixSharpBudget p))⁻¹

lemma matrixSharpL_pos {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d) : 0<matrixSharpL p d := by
  unfold matrixSharpL
  apply div_pos (Real.log_pos _) (by linarith)
  have h : (1:ℝ)≤d := by exact_mod_cast hd
  linarith
lemma matrixSharpDelta_pos (p : ℝ) (d : ℕ) : 0<matrixSharpDelta p d := Real.exp_pos _
lemma matrixSharpDelta_le_one {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d) :
    matrixSharpDelta p d≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (matrixSharpL_pos hp hd).le)
lemma matrixSharpDelta_power (p : ℝ) (hp : 2≤p) (d : ℕ) :
    (matrixSharpDelta p d)^(2*(p-1))=(d+1:ℝ)⁻¹ := by
  rw [matrixSharpDelta,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
  unfold matrixSharpL
  rw [show -(Real.log (d+1)/(2*(p-1)))*(2*(p-1))= -Real.log (d+1) by
    field_simp [show p-1≠0 by linarith]]
  rw [Real.exp_neg,Real.exp_log (by positivity)]

lemma matrixSharp_budget_pos (p : ℝ) : 0<matrixSharpBudget p := by unfold matrixSharpBudget; positivity
lemma matrixSharp_scale_pos (p : ℝ) : 0<matrixSharpScale p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (matrixSharp_budget_pos p))

lemma matrixSharp_ratio_sum {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d) {z : ℂ} (hz : z∈unitDisk) :
    ∑ i : Fin d,(‖radialSharpTau (matrixSharpDelta p d) p (matrixSharpDegree p d i) z‖/
      (peakMass (matrixSharpDelta p d) ‖z‖ (matrixSharpDegree p d i))^(p/2))^2≤matrixSharpBudget p := by
  classical
  let δ := matrixSharpDelta p d
  let L := fun _ : ℕ=>matrixSharpL p d
  let N := matrixSharpDegree p d
  let f := fun i : ℕ=>(‖radialSharpTau δ p (N i) z‖/(peakMass δ ‖z‖ (N i))^(p/2))^2
  have hL : ∀ i,0<L i := fun _=>matrixSharpL_pos hp hd
  have hδ : 0<δ := matrixSharpDelta_pos _ _
  have hN : ∀ i,2≤N i := fun i=>separatedDegree_ge_two L i
  change ∑ i : Fin d,f i≤matrixSharpBudget p
  rw [Fin.sum_univ_eq_sum_range]
  by_cases hzero : z=0
  · have hf : ∀ i,f i=0 := by
      intro i
      dsimp [f]
      simp [hzero,radialSharpTau,zero_pow (show N i-1≠0 by have := hN i; omega)]
    simp [hf,(matrixSharp_budget_pos p).le]
  · let x := -Real.log ‖z‖
    have hr0 : 0<‖z‖ := norm_pos_iff.mpr hzero
    have hr1 := (mem_unitDisk_iff _).mp hz
    have hx : 0≤x := neg_nonneg.mpr (Real.log_neg hr0 hr1).le
    have hr : ‖z‖=Real.exp (-x) := by dsimp [x]; rw [neg_neg,Real.exp_log hr0]
    let e := fun _ : ℕ=>(2*Real.exp (1/2))^p*δ^(2*(p-1))
    have hB := separated_peak_budget L hL hx f e (fun i=>sq_nonneg _)
      (fun i=>by dsimp [e]; positivity) (fun i=>peak_ratio_le_one hδ hp (hN i) z)
      (fun i he=>low_peak_bound hδ (matrixSharpDelta_le_one hp hd) hp (hN i) hr hx he)
      (fun i hl=>late_peak_bound (hL i) hp (hN i) hr hl) (range d)
    have he : ∑ i∈range d,e i≤(2*Real.exp (1/2))^p := by
      unfold e
      rw [sum_const,card_range,nsmul_eq_mul,show δ^(2*(p-1))=(d+1:ℝ)⁻¹ from matrixSharpDelta_power p hp d]
      have hd0 : (0:ℝ)≤d := by positivity
      have hdiv : (d:ℝ)*((d:ℝ)+1)⁻¹≤1 := by rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr (by linarith)
      calc
        _ = (2*Real.exp (1/2))^p*((d:ℝ)*((d:ℝ)+1)⁻¹) := by ring
        _ ≤ _ := mul_le_of_le_one_right (by positivity) hdiv
    exact hB.trans (by unfold matrixSharpBudget; linarith)

def matrixSharpRows (p : ℝ) (d : ℕ) (i : Fin d) : ℂ→(TwoHilbert→L[ℂ] ℂ) :=
  twoMonomialRow (matrixSharpDelta p d) (matrixSharpDegree p d i)

def matrixSharpVector (p : ℝ) (d : ℕ) (z : ℂ) : Output (d:=d) :=
  (EuclideanSpace.equiv (Fin d) ℂ).symm (fun i=>(matrixSharpScale p:ℂ)*
    radialSharpTau (matrixSharpDelta p d) p (matrixSharpDegree p d i) z)

def matrixSharpColumn (p : ℝ) (d : ℕ) (z : ℂ) : ℂ→L[ℂ] Output (d:=d) :=
  columnOp (matrixSharpVector p d z)

@[simp] lemma matrixSharpVector_apply (p : ℝ) (d : ℕ) (z : ℂ) (i : Fin d) :
    matrixSharpVector p d z i=(matrixSharpScale p:ℂ)*radialSharpTau (matrixSharpDelta p d) p (matrixSharpDegree p d i) z := rfl
lemma matrixSharpColumn_diff (p : ℝ) (d : ℕ) : Differentiable ℂ (matrixSharpColumn p d) := by
  apply columnOp_diff
  apply (differentiable_piLp 2).2
  intro i
  simp only [matrixSharpVector_apply]
  exact (differentiable_const _).mul (radialSharpTau_diff _ _ _)

/-- Full actual sharpness matrix data, including matrix order for every
output vector, not diagonal inequalities alone. -/
theorem actual_matrix_sharp_data {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d) :
    (∀ i : Fin d,DifferentiableOn ℂ (matrixSharpRows p d i) unitDisk) ∧
    (∀ i : Fin d,IsRadialNorm (matrixSharpRows p d i)) ∧
    (∀ (i : Fin d) z,z∈unitDisk → ‖matrixSharpRows p d i z‖≤1) ∧
    DifferentiableOn ℂ (matrixSharpColumn p d) unitDisk ∧
    DiagonalOrder (matrixSharpColumn p d) (fun i z=>‖matrixSharpRows p d i z‖^2) p := by
  refine ⟨fun i=>(twoMonomialRow_diff _ _).differentiableOn,?_,?_,(matrixSharpColumn_diff p d).differentiableOn,?_⟩
  · intro i z hz t ht he
    unfold matrixSharpRows
    rw [twoMonomialRow_norm,twoMonomialRow_norm]
    have h1 := radialSharpRow_sq (matrixSharpDelta p d) (matrixSharpDegree p d i) z
    have h2 := radialSharpRow_sq (matrixSharpDelta p d) (matrixSharpDegree p d i) t
    rw [he] at h1
    nlinarith [rowNorm_nonneg (radialSharpF1 (matrixSharpDelta p d)) (radialSharpF2 (matrixSharpDelta p d) (matrixSharpDegree p d i)) z,
      rowNorm_nonneg (radialSharpF1 (matrixSharpDelta p d)) (radialSharpF2 (matrixSharpDelta p d) (matrixSharpDegree p d i)) t]
  · intro i z hz
    rw [matrixSharpRows,twoMonomialRow_norm]
    exact radialSharp_row_le_one _ hz
  · apply column_diagonal_order
    · intro i z hz
      rw [matrixSharpRows,twoMonomialRow_norm,radialSharpRow_sq]
      have hd := matrixSharpDelta_pos p d
      positivity
    · intro z hz
      have H := matrixSharp_ratio_sum hp hd hz
      have hc : (matrixSharpScale p)^2*(matrixSharpBudget p)=1 := by
        unfold matrixSharpScale
        rw [inv_pow,Real.sq_sqrt (matrixSharp_budget_pos p).le,inv_mul_cancel₀ (ne_of_gt (matrixSharp_budget_pos p))]
      have he : ∀ i : Fin d,‖matrixSharpVector p d z i‖^2/(‖matrixSharpRows p d i z‖^2)^p =
        (matrixSharpScale p)^2*(‖radialSharpTau (matrixSharpDelta p d) p (matrixSharpDegree p d i) z‖/
          (peakMass (matrixSharpDelta p d) ‖z‖ (matrixSharpDegree p d i))^(p/2))^2 := by
        intro i
        rw [matrixSharpVector_apply,matrixSharpRows,twoMonomialRow_norm,radialSharpRow_sq,norm_mul,mul_pow,
          Complex.norm_real,Real.norm_eq_abs,abs_of_pos (matrixSharp_scale_pos p),div_pow]
        let A := peakMass (matrixSharpDelta p d) ‖z‖ (matrixSharpDegree p d i)
        have ha0 : 0≤A := by unfold A peakMass; positivity
        change (matrixSharpScale p)^2*‖radialSharpTau (matrixSharpDelta p d) p (matrixSharpDegree p d i) z‖^2/A^p =
          (matrixSharpScale p)^2*(‖radialSharpTau (matrixSharpDelta p d) p (matrixSharpDegree p d i) z‖^2/(A^(p/2))^2)
        rw [← Real.rpow_natCast (A^(p/2)) 2,← Real.rpow_mul ha0,show (p/2)*(2:ℕ)=p by push_cast; ring]
        ring
      simp_rw [he,← mul_sum]
      exact (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq hc

def matrixSharpBasicConst (p : ℝ) : ℝ :=
  matrixSharpScale p * 2^((1-p)/2)*Real.exp (-(1/4:ℝ))

def matrixSharpLowerConst (p : ℝ) : ℝ :=
  matrixSharpBasicConst p * 2^(-(p-2)/(2*(p-1)))

lemma matrixSharp_basic_const_pos (p : ℝ) : 0<matrixSharpBasicConst p := by
  unfold matrixSharpBasicConst
  exact mul_pos (mul_pos (matrixSharp_scale_pos p) (Real.rpow_pos_of_pos (by norm_num) _)) (Real.exp_pos _)
lemma matrixSharp_lower_const_pos (p : ℝ) : 0<matrixSharpLowerConst p :=
  mul_pos (matrixSharp_basic_const_pos p) (Real.rpow_pos_of_pos (by norm_num) _)

lemma matrixSharp_forced_coeff_lower {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d) (i : Fin d) :
    matrixSharpBasicConst p * (matrixSharpDelta p d)^(p-2)≤
      twoRowForcedCoeff (matrixSharpDelta p d) p (matrixSharpScale p) (matrixSharpDegree p d i) := by
  let δ := matrixSharpDelta p d
  let N := matrixSharpDegree p d i
  let L := matrixSharpL p d
  have hδ : 0<δ := matrixSharpDelta_pos _ _
  have hδ1 : δ≤1 := matrixSharpDelta_le_one hp hd
  have hN : 2≤N := separatedDegree_ge_two _ _
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hL : 0<L := matrixSharpL_pos hp hd
  have hlarge : 4*L≤N := separatedDegree_large (fun _=>L) (fun _=>hL) i
  have hbase : (1+δ^2)^((1-p)/2)≥(2:ℝ)^((1-p)/2) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by positivity) (by nlinarith [sq_nonneg δ]) (by linarith)
  have hpow : δ^(p-radialSharpAlpha N-1)=δ^(p-2)*Real.exp (-L/N) := by
    rw [sharpAlpha_exact (by omega),show p-(1-1/(N:ℝ))-1=(p-2)+1/(N:ℝ) by ring,
      Real.rpow_add hδ]
    have he : δ^(1/(N:ℝ))=Real.exp (-L/N) := by
      rw [Real.rpow_def_of_pos hδ]
      change Real.exp (Real.log (Real.exp (-L))*(1/(N:ℝ)))=_
      rw [Real.log_exp]
      congr 1
      ring
    rw [he]
  have hE : Real.exp (-(1/4:ℝ))≤Real.exp (-L/N) := by
    apply Real.exp_le_exp.mpr
    have hh := (div_le_iff₀ hN0).2 (show L≤(1/4:ℝ)*N by linarith)
    rw [neg_div]
    linarith
  change matrixSharpBasicConst p * δ^(p-2)≤twoRowForcedCoeff δ p (matrixSharpScale p) N
  rw [twoRowForcedCoeff,hpow]
  unfold matrixSharpBasicConst
  have hc := (matrixSharp_scale_pos p).le
  have hD := Real.rpow_nonneg hδ.le (p-2)
  calc
    _ = (matrixSharpScale p*2^((1-p)/2)*δ^(p-2))*Real.exp (-(1/4:ℝ)) := by ring
    _ ≤ (matrixSharpScale p*(1+δ^2)^((1-p)/2)*δ^(p-2))*Real.exp (-L/N) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase hc) hD) hE
        (Real.exp_nonneg _) (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg (by positivity) _)) hD)
    _ = _ := by ring

lemma matrixSharp_dimension_scale {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d) :
    2^(-(p-2)/(2*(p-1)))*(d:ℝ)^(1/(2*(p-1))) ≤
      Real.sqrt d*(matrixSharpDelta p d)^(p-2) := by
  let a := (p-2)/(2*(p-1))
  have ha : 0≤a := by unfold a; exact div_nonneg (by linarith) (by linarith)
  have hd0 : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  have hd1 : (1:ℝ)≤d := by exact_mod_cast hd
  have hδp : (matrixSharpDelta p d)^(p-2)=((d:ℝ)+1)^(-a) := by
    unfold matrixSharpDelta matrixSharpL a
    rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,Real.rpow_def_of_pos (by positivity)]
    congr 1
    ring
  have hpow : ((2:ℝ)*d)^(-a)≤((d:ℝ)+1)^(-a) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by positivity) (by linarith) (neg_nonpos.mpr ha)
  rw [Real.mul_rpow (by norm_num) hd0.le] at hpow
  rw [hδp,Real.sqrt_eq_rpow]
  calc
    _ = (d:ℝ)^(1/2:ℝ)*(2^(-a)*(d:ℝ)^(-a)) := by
      have he : (d:ℝ)^(1/2:ℝ)*(2^(-a)*(d:ℝ)^(-a)) =
          2^(-a)*((d:ℝ)^(-a)*(d:ℝ)^(1/2:ℝ)) := by ring
      rw [he,← Real.rpow_add hd0]
      have he' : -a+(1/2:ℝ)=1/(2*(p-1)) := by unfold a; field_simp [show p-1≠0 by linarith]; ring
      rw [he',show -(p-2)/(2*(p-1))=-a by unfold a; ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hd0.le _)

abbrev SharpDomain (d : ℕ) := PiLp 2 (fun _ : Fin d=>TwoHilbert)
local instance sharpDomain_complete (d : ℕ) : CompleteSpace (SharpDomain d) :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d=>TwoHilbert)).isUniformEmbedding.isUniformInducing.completeSpace_congr
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d=>TwoHilbert)).surjective).2 inferInstance

def sharpFirstProjection {d : ℕ} (i : Fin d) : SharpDomain d→L[ℂ] ℂ :=
  (hfst : TwoHilbert→L[ℂ] ℂ).comp (PiLp.proj 2 (fun _ : Fin d=>TwoHilbert) i)
def sharpSecondProjection {d : ℕ} (i : Fin d) : SharpDomain d→L[ℂ] ℂ :=
  (hsnd : TwoHilbert→L[ℂ] ℂ).comp (PiLp.proj 2 (fun _ : Fin d=>TwoHilbert) i)

@[simp] lemma sharpFirstProjection_apply {d : ℕ} (i : Fin d) (v : SharpDomain d) :
    sharpFirstProjection i v=(v i).1 := rfl
@[simp] lemma sharpSecondProjection_apply {d : ℕ} (i : Fin d) (v : SharpDomain d) :
    sharpSecondProjection i v=(v i).2 := rfl

lemma sharpDomain_norm_sq (d : ℕ) (v : SharpDomain d) :
    ‖v‖^2=∑ i : Fin d,(‖(v i).1‖^2+‖(v i).2‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  apply sum_congr rfl
  intro i _
  exact WithLp.prod_norm_sq_eq_of_L2 _

/-- Actual forced coefficients for solutions of the finite sharpness data. -/
lemma matrixSharp_solution_coeff {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d)
    {g : ℂ→SharpDomain d} (hg : DifferentiableOn ℂ g unitDisk)
    (hEq : ∀ z∈unitDisk,blockRowOperator (matrixSharpRows p d) z (g z)=matrixSharpVector p d z)
    (i : Fin d) :
    (vectorTaylorCoeff g (matrixSharpDegree p d i-1) i).1 =
      (twoRowForcedCoeff (matrixSharpDelta p d) p (matrixSharpScale p) (matrixSharpDegree p d i):ℂ) := by
  let g1 := fun z=>sharpFirstProjection i (g z)
  let g2 := fun z=>sharpSecondProjection i (g z)
  have hg1 := (sharpFirstProjection i).differentiable.comp_differentiableOn hg
  have hg2 := (sharpSecondProjection i).differentiable.comp_differentiableOn hg
  have he := monomial_forced_coefficient (matrixSharpDelta_pos p d)
    (show 1≤matrixSharpDegree p d i from (by exact (show 2≤matrixSharpDegree p d i from separatedDegree_ge_two _ _).trans' (by omega)))
    (g1:=g1) (g2:=g2) hg1 hg2 (c:=matrixSharpScale p) (p:=p) ?_
  · have H := vectorTaylorCoeff_scalar_projection hg (sharpFirstProjection i) (matrixSharpDegree p d i-1)
    have H' : vectorTaylorCoeff g1 (matrixSharpDegree p d i-1)=actualTaylorCoeff g1 (matrixSharpDegree p d i-1) := by
      simp [vectorTaylorCoeff,actualTaylorCoeff,smul_eq_mul]
    rw [H',he] at H
    exact H.symm
  · intro z hz
    have H := congrArg (fun u : Output (d:=d)=>u i) (hEq z hz)
    simpa [matrixSharpRows,g1,g2] using H

/-- Sharpness in the finite matrix theorem: every bounded holomorphic operator
solution has at least the claimed power. The bound is on the actual same
analytic vector G(z)1, by the squared sum of its orthogonal coefficients. -/
theorem paper_matrix_sharpness_lower {p : ℝ} (hp : 2≤p) {d : ℕ} (hd : 1≤d)
    {G : ℂ→(ℂ→L[ℂ] SharpDomain d)} (hG : DifferentiableOn ℂ G unitDisk)
    (hEq : ∀ z∈unitDisk,(blockRowOperator (matrixSharpRows p d) z).comp (G z)=matrixSharpColumn p d z)
    {M : ℝ} (hM : ∀ z∈unitDisk,‖G z‖≤M) :
    matrixSharpLowerConst p*(d:ℝ)^(1/(2*(p-1)))≤M := by
  let g := fun z=>G z (1:ℂ)
  have hg : DifferentiableOn ℂ g unitDisk := fun z hz=>(hG z hz).clm_apply (differentiableWithinAt_const _)
  have hEq' : ∀ z∈unitDisk,blockRowOperator (matrixSharpRows p d) z (g z)=matrixSharpVector p d z := by
    intro z hz
    have H := DFunLike.congr_fun (hEq z hz) (1:ℂ)
    simpa [g,matrixSharpColumn,columnOp_apply] using H
  have hM0 : 0≤M := (norm_nonneg (G 0)).trans (hM 0 (by simp [unitDisk]))
  have hMg : ∀ z∈unitDisk,‖g z‖≤M := by
    intro z hz
    have H := (G z).le_of_opNorm_le (hM z hz) (1:ℂ)
    simpa [g] using H
  obtain ⟨hs,ht⟩ := bounded_vector_coeff_energy hg hM0 hMg
  let C := matrixSharpBasicConst p*(matrixSharpDelta p d)^(p-2)
  have hC : 0<C := mul_pos (matrixSharp_basic_const_pos p) (Real.rpow_pos_of_pos (matrixSharpDelta_pos _ _) _)
  let y := vectorTaylorCoeff g
  let N := matrixSharpDegree p d
  let K := N d+1
  have hN : ∀ i : Fin d,N i-1<K := by
    intro i
    have H := separatedDegree_mono (fun _=>matrixSharpL p d) (fun _=>matrixSharpL_pos hp hd) (Nat.le_of_lt i.isLt)
    change N i≤N d at H
    dsimp [K]; omega
  have hl : ∀ i : Fin d,C^2≤‖(y (N i-1) i).1‖^2 := by
    intro i
    rw [matrixSharp_solution_coeff hp hd hg hEq' i,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact pow_le_pow_left₀ hC.le (matrixSharp_forced_coeff_lower hp hd i) 2
  have htotal : (d:ℝ)*C^2≤M^2 := by
    calc
      _ = ∑ _i : Fin d,C^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin d,‖(y (N i-1) i).1‖^2 := sum_le_sum (fun i _=>hl i)
      _ ≤ ∑ i : Fin d,∑ n∈range K, (‖(y n i).1‖^2+‖(y n i).2‖^2) := by
        apply sum_le_sum
        intro i _
        exact (le_add_of_nonneg_right (sq_nonneg ‖(y (N i-1) i).2‖)).trans
          (single_le_sum (f:=fun n=>‖(y n i).1‖^2+‖(y n i).2‖^2)
            (fun n _=>add_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_range.mpr (hN i)))
      _ = ∑ n∈range K,‖y n‖^2 := by rw [sum_comm]; exact sum_congr rfl (fun n _=>(sharpDomain_norm_sq d (y n)).symm)
      _ ≤ _ := (hs.sum_le_tsum _ (fun _ _=>sq_nonneg _)).trans ht
  have hMlower : Real.sqrt d*C≤M := by
    have hsq : (Real.sqrt d*C)^2=(d:ℝ)*C^2 := by rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (d:ℝ)) hC.le]
  unfold matrixSharpLowerConst
  calc
    _ = matrixSharpBasicConst p*(2^(-(p-2)/(2*(p-1)))*(d:ℝ)^(1/(2*(p-1)))) := by ring
    _ ≤ matrixSharpBasicConst p*(Real.sqrt d*(matrixSharpDelta p d)^(p-2)) :=
      mul_le_mul_of_nonneg_left (matrixSharp_dimension_scale hp hd) (matrixSharp_basic_const_pos p).le
    _ = Real.sqrt d*C := by unfold C; ring
    _ ≤ _ := hMlower

end
end R427
