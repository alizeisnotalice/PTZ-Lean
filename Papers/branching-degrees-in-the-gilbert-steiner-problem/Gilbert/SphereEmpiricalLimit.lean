import Gilbert.SphereEmpiricalNet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal RealInnerProductSpace
noncomputable section
namespace GS.SphericalEmpirical
set_option maxHeartbeats 2200000

/-- Original logarithmic growth hypothesis gives every fixed polynomial lower
bound on the independent half-count, with no upper or nonzero hypothesis
on k at finitely many early indices. -/
theorem sample_superpoly (q k:ℕ→ℕ) (hq:Tendsto q atTop atTop)
    (hlog:Tendsto (fun j=>Real.log (2*(k j:ℝ))/Real.log (q j:ℝ)) atTop atTop)
    (R:ℕ) {C:ℝ} (hC:0<C) :
    ∀ᶠ j in atTop,C*(q j:ℝ)^R ≤ k j := by
  have hqR:Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  filter_upwards [hqR.eventually (eventually_ge_atTop (max 2 (2*C))),
    hlog.eventually (eventually_ge_atTop (((R+1:ℕ):ℝ)))] with j hqj hlogj
  have hq2:(2:ℝ) ≤ q j := (le_max_left _ _).trans hqj
  have hqC:2*C ≤ (q j:ℝ) := (le_max_right _ _).trans hqj
  have hqp:0<(q j:ℝ) := by linarith
  have hlq:0<Real.log (q j:ℝ) := Real.log_pos (by linarith)
  have hk0:0<k j := by
    by_contra! H
    have hk:k j=0 := by omega
    rw [hk] at hlogj
    norm_num at hlogj
    linarith [Nat.cast_nonneg (α:=ℝ) R]
  have h := (le_div_iff₀ hlq).mp hlogj
  have he := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul,Real.exp_log hqp,Real.exp_log (by positivity : 0<2*(k j:ℝ)),pow_succ] at he
  have Hd := mul_le_mul_of_nonneg_left hqC (pow_nonneg hqp.le R)
  nlinarith only [he,Hd]

def sphereBudgetConstant (B ξ:ℝ) := 8*(1+B)^2*(2*(2*(8*(1+B)/ξ+2)+1)+1)/ξ^2

lemma sphereBudget_decay {q k:ℕ} (hq:0<q) {B ξ:ℝ} (hB:0<B) (hξ:0<ξ)
    (hbig:sphereBudgetConstant B ξ*(q:ℝ)^7 ≤ k) :
    ((2*(sphereGridM q B ξ:ℝ)+1)^(q+1))*Real.exp (-(k:ℝ)*(ξ/2)^2/(2*((q:ℝ)^2+B)^2)) ≤ Real.exp (-(q:ℝ)) := by
  let Q:ℝ:=q
  let M:=sphereGridM q B ξ
  let R:=Q^2+B
  let D:=8*(1+B)/ξ+2
  let K:=2*(2*D+1)+1
  have Q1:1 ≤ Q := by dsimp[Q];exact_mod_cast hq
  have Q0:0<Q := by dsimp[Q];positivity
  have Q2:1 ≤ Q^2 := one_le_pow₀ Q1
  have R0:0<R := by dsimp[R];positivity
  have hR:R ≤ (1+B)*Q^2 := by dsimp[R];nlinarith [mul_nonneg hB.le (sub_nonneg.mpr Q2)]
  have hM : (M:ℝ) ≤ 8*R/ξ+2 := by
    dsimp[M,sphereGridM,R,Q]
    push_cast
    have H:=Nat.ceil_lt_add_one (show 0 ≤ 8*((q:ℝ)^2+B)/ξ by positivity)
    linarith
  have hM' : (M:ℝ) ≤ D*Q^2 := by
    have H:=mul_le_mul_of_nonneg_left hR (show 0 ≤ 8/ξ by positivity)
    calc
      _ ≤ 8*R/ξ+2 := hM
      _ = (8/ξ)*R+2 := by ring
      _ ≤ (8/ξ)*((1+B)*Q^2)+2*Q^2 := add_le_add H (by simpa using (mul_le_mul_of_nonneg_left Q2 (by norm_num:0 ≤ (2:ℝ))))
      _ = _ := by dsimp[D];ring
  have hbase : 0<2*(M:ℝ)+1 := by positivity
  have hlog : Real.log (2*(M:ℝ)+1) ≤ (2*D+1)*Q^2 := by
    have H:=Real.log_le_sub_one_of_pos hbase
    nlinarith [hM',Q2]
  have hD : 0<D:=by dsimp[D];positivity
  have hK:0<K:=by dsimp[K];positivity
  have hEntropy : (Q+1)*Real.log (2*(M:ℝ)+1) ≤ 2*(2*D+1)*Q^3 := by
    have H:=mul_le_mul_of_nonneg_left hlog (show 0 ≤ Q+1 by positivity)
    have HH:=mul_le_mul_of_nonneg_left (show Q+1 ≤ 2*Q by linarith)
      (show 0 ≤ (2*D+1)*Q^2 by positivity)
    calc
      _ ≤ (Q+1)*((2*D+1)*Q^2) := H
      _ = (2*D+1)*Q^2*(Q+1) := by ring
      _ ≤ (2*D+1)*Q^2*(2*Q) := HH
      _ = _ := by ring
  have hDens : 2*R^2 ≤ 2*(1+B)^2*Q^4 := by
    have H:=pow_le_pow_left₀ R0.le hR 2
    nlinarith only [H]
  have hC : 8*(1+B)^2*K/ξ^2*Q^7 ≤ (k:ℝ) := by simpa only [sphereBudgetConstant,Q,K,D] using hbig
  have hNeg : K*Q^3 ≤ (k:ℝ)*(ξ/2)^2/(2*R^2) := by
    apply (le_div_iff₀ (by positivity : 0<2*R^2)).mpr
    have H:=mul_le_mul_of_nonneg_left hDens (show 0 ≤ K*Q^3 by positivity)
    have H' := mul_le_mul_of_nonneg_right hC (sq_nonneg (ξ/2))
    have he : 8*(1+B)^2*K/ξ^2*Q^7*(ξ/2)^2 = K*Q^3*(2*(1+B)^2*Q^4) := by
      field_simp [hξ.ne'];ring
    rw [he] at H'
    exact H.trans H'
  change (2*(M:ℝ)+1)^(q+1)*Real.exp (-(k:ℝ)*(ξ/2)^2/(2*R^2)) ≤ Real.exp (-Q)
  rw [←Real.exp_log hbase,←Real.exp_nat_mul,←Real.exp_add,Nat.cast_add,Nat.cast_one]
  apply Real.exp_le_exp.mpr
  have H := sub_le_sub hEntropy hNeg
  have HQ : Q ≤ Q^3 := by nlinarith [mul_nonneg Q0.le (sub_nonneg.mpr Q2)]
  have hh : 2*(2*D+1)*Q^3-K*Q^3= -Q^3 := by dsimp[K];ring
  rw [hh] at H
  change (Q+1)*Real.log (2*(M:ℝ)+1)+ -(k:ℝ)*(ξ/2)^2/(2*R^2) ≤ -Q
  calc
    _ = (Q+1)*Real.log (2*(M:ℝ)+1)-(k:ℝ)*(ξ/2)^2/(2*R^2) := by ring
    _ ≤ -Q^3 := H
    _ ≤ -Q := neg_le_neg HQ

def empiricalGoodAntipodal (q k:ℕ) (B ξ:ℝ) : Set (Fin k→UnitSphere q) :=
  {ω | ∀ (v:Space q),‖v‖=1→∀ b:ℝ,|b| ≤ B →
    (∑ i:Fin k×Bool,max (Real.sqrt q*inner ℝ v
      (if i.2 then (ω i.1:Space q) else -(ω i.1:Space q))-b) 0)/(2*(k:ℝ)) ≤ (∫ w:UnitSphere q,max (Real.sqrt q*inner ℝ v (w:Space q)-b) 0 ∂uniformSphere q)+ξ}

lemma sphY_actual {q:ℕ} (v:Space q) (w:UnitSphere q) :
    sphY (fun i=>v i) w=Real.sqrt q*inner ℝ v (w:Space q) := by
  rw [sphY,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  congr 1
  apply Finset.sum_congr rfl;intro i _;change v i*(w:Space q) i=(w:Space q) i*v i;ring

lemma antipodal_sum_eq {q k:ℕ} (hk:0<k) (v:Space q) (b:ℝ) (ω:Fin k→UnitSphere q) :
    (∑ i:Fin k×Bool,max (Real.sqrt q*inner ℝ v
      (if i.2 then (ω i.1:Space q) else -(ω i.1:Space q))-b) 0)/(2*(k:ℝ)) =
      (∑ i,sphPair (fun j=>v j) b (ω i))/(k:ℝ) := by
  have hkR:0<(k:ℝ) := Nat.cast_pos.mpr hk
  rw [Fintype.sum_prod_type]
  have he (i:Fin k) : (∑ j:Bool,max (Real.sqrt q*inner ℝ v (if j then (ω i:Space q) else -(ω i:Space q))-b) 0)=
      2*sphPair (fun j=>v j) b (ω i) := by
    rw [Fintype.sum_bool,sphPair,sphPositive,sphPositive,sphY_actual,sphY_actual,sphereNeg_val]
    simp only [Bool.true_eq,if_true,Bool.false_eq_true,if_false]
    ring
  simp_rw [he,←Finset.mul_sum]
  field_simp [hkR.ne'];ring

lemma empiricalGood_eq_antipodal (q k:ℕ) (hk:0<k) (B ξ:ℝ) :
    empiricalGood q k B ξ=empiricalGoodAntipodal q k B ξ := by
  ext ω
  change (∀ v:UnitSphere q,∀ b:{b:ℝ // |b| ≤ B},_) ↔
    (∀ v:Space q,‖v‖=1→∀ b:ℝ,|b| ≤ B→_)
  constructor
  · intro H v hv b hb
    have h := H ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩ ⟨b,hb⟩
    change (∑ i,sphPair (fun j=>v j) b (ω i))/(k:ℝ) ≤ sphMean (fun j=>v j) b+ξ at h
    rw [antipodal_sum_eq hk]
    simpa only [sphMean,sphPositive,sphY_actual] using h
  · intro H v b
    have h := H (v:Space q) (sphere_norm v) b.val b.property
    rw [antipodal_sum_eq hk] at h
    simpa only [sphMean,sphPositive,sphY_actual] using h

/-- Literal Lemma 4.2: with the actual product of normalized Euclidean
sphere surface measures, the probability of simultaneous empirical
positive-part inequalities tends to one for every fixed B,ξ>0.
The sample cardinal n is 2*k exactly, and the event contains all unit
directions and every real threshold |b| ≤ B. -/
theorem empirical_antipodal_sphere_limit (q k:ℕ→ℕ)
    (hq:Tendsto q atTop atTop)
    (hlog:Tendsto (fun j=>Real.log (2*(k j:ℝ))/Real.log (q j:ℝ)) atTop atTop)
    {B ξ:ℝ} (hB:0<B) (hξ:0<ξ) :
    Tendsto (fun j=>(sampleMeasure (uniformSphere (q j)) (k j)).real
      (empiricalGoodAntipodal (q j) (k j) B ξ)) atTop (𝓝 1) := by
  have hC : 0<sphereBudgetConstant B ξ := by unfold sphereBudgetConstant;positivity
  have hbig := sample_superpoly q k hq hlog 7 hC
  have hkp := sample_superpoly q k hq hlog 0 (show 0<(1:ℝ) by norm_num)
  have hqR : Tendsto (fun j=>(q j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hE : Tendsto (fun j=>Real.exp (-(q j:ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hqR
  have hlo : Tendsto (fun j=>1-Real.exp (-(q j:ℝ))) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hE
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)),hkp,hbig] with j hj hkj H
    have hqp:0<q j := by omega
    have hK:0<k j := by
      have h1: (1:ℝ) ≤ k j := by simpa only [pow_zero,mul_one] using hkj
      exact Nat.cast_pos.mp (by linarith : 0<(k j:ℝ))
    letI:=uniform_probability hqp
    rw [←empiricalGood_eq_antipodal (q j) (k j) hK]
    have hg:=empirical_failure_bound hqp hK hB hξ
    have hbound:=sphereBudget_decay hqp hB hξ H
    have h := hg.trans hbound
    rw [measureReal_compl (empiricalGood_closed _ _ _ _).measurableSet,measureReal_univ_eq_one] at h
    linarith
  · filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ))] with j hj
    letI:=uniform_probability (by omega : 0<q j)
    exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq measureReal_univ_eq_one
#print axioms empirical_antipodal_sphere_limit
end GS.SphericalEmpirical
