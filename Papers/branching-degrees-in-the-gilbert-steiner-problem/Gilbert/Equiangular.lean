import Gilbert.AxialSquared
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
/-- Exact dimension-dependent equicorrelation candidate for the equal-mass star. -/
def gamma (k : ℕ) (p : ℝ) : ℝ := ((k:ℝ)^(2*p-1)-1)/(k-1)

private theorem gamma_bounds {k : ℕ} (hk:2≤k) {p:ℝ} (hp:1/2<p) (hp':p<1) :
    0≤gamma k p ∧ gamma k p<1 := by
  have K : (1:ℝ)<k := by exact_mod_cast (by omega : 1<k)
  have q : 0<2*p-1 := by linarith
  have U : (k:ℝ)^(2*p-1)<k := by simpa only [Real.rpow_one] using
    Real.rpow_lt_rpow_of_exponent_lt K (show 2*p-1<1 by linarith)
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.one_le_rpow K.le q.le)) (by linarith),
    (div_lt_one (by linarith : 0<(k:ℝ)-1)).mpr (by linarith)⟩

theorem power_chord {k s p : ℝ} (hk : 1<k) (hs : 1≤s) (sk : s≤k) (hp : 1/2<p) (hp':p<1) :
    s + s*(s-1)*((k^(2*p-1)-1)/(k-1)) ≤ s^(2*p) := by
  let w := (s-1)/(k-1)
  have w0 : 0≤w := div_nonneg (by linarith) (by linarith)
  have w1 : w≤1 := (div_le_one (by linarith : 0<k-1)).mpr (by linarith)
  have wK : w*(k-1)=s-1 := div_mul_cancel₀ _ (by linarith)
  have conc := (Real.concaveOn_rpow (by linarith : 0≤2*p-1) (by linarith : 2*p-1≤1)).2
    (show (1:ℝ)∈Set.Ici (0:ℝ) by norm_num) (show k∈Set.Ici (0:ℝ) by change 0≤k; linarith)
    (show 0≤1-w by linarith) w0 (show 1-w+w=1 by ring)
  simp only [smul_eq_mul,Real.one_rpow,mul_one] at conc
  rw [show 1-w+w*k=s by linarith only [wK]] at conc
  have spow : s^(2*p)=s^(2*p-1)*s := by
    rw [←Real.rpow_add_one (by linarith : s≠0)]; congr 1; ring
  rw [spow]
  apply (le_of_eq _).trans (mul_le_mul_of_nonneg_right conc (by linarith : 0≤s))
  dsimp only [w]; ring

/-- Convert an equicorrelated Gram identity into an attained count. The
construction must still realize the Gram matrix in the stated dimension. -/
theorem equal_mass_of_gram {d k:ℕ} (hk : 2≤k) {p:ℝ} (hp : 1/2<p) (hp':p<1)
    (e : Fin k → Space d)
    (gram : ∀ i j, ⟪e i,e j⟫ = (if i=j then 1-gamma k p else 0)+gamma k p) :
    k∈equalMassCounts d p := by
  classical
  let c := gamma k p
  have c0 : 0≤c := (gamma_bounds hk hp hp').1
  have c1 : c<1 := (gamma_bounds hk hp hp').2
  have unit (i:Fin k) : ‖e i‖=1 := by
    have h := gram i i; simp only [if_true,sub_add_cancel,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by simpa only [one_pow] using h)
  have inj : Function.Injective e := by
    intro i j E; by_contra N
    have h := gram i j
    rw [if_neg N,zero_add,E,real_inner_self_eq_norm_sq,unit,one_pow] at h
    exact c1.ne' h
  have row (t : Finset (Fin k)) (i : Fin k) (hi : i∈t) :
      ⟪e i,∑ j∈t,e j⟫=1+((t.card:ℝ)-1)*c := by
    rw [inner_sum]; simp_rw [gram]
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    simp only [Finset.sum_ite_eq,hi,if_true,c]; ring
  have quad (t : Finset (Fin k)) : ‖∑ i∈t,e i‖^2=(t.card:ℝ)+t.card*((t.card:ℝ)-1)*c := by
    rw [←real_inner_self_eq_norm_sq,sum_inner,Finset.sum_congr rfl (row t),Finset.sum_const,nsmul_eq_mul]; ring
  have K : (1:ℝ)<k := by exact_mod_cast (by omega : 1<k)
  have kp : 0<(k:ℝ)^p := Real.rpow_pos_of_pos (by linarith) p
  have power (a : ℝ) (ha : 0≤a) : a^(2*p)=(a^p)^2 := by
    rw [mul_comm (2:ℝ) p,Real.rpow_mul ha,Real.rpow_two]
  have eqfull : ‖∑ i,e i‖=(k:ℝ)^p := by
    apply (sq_eq_sq₀ (norm_nonneg _) kp.le).mp
    rw [quad,Finset.card_univ,Fintype.card_fin,←power _ (Nat.cast_nonneg _)]
    dsimp only [c,gamma]
    rw [show (k:ℝ)^(2*p)=(k:ℝ)^(2*p-1)*k by rw [←Real.rpow_add_one (by linarith : (k:ℝ) ≠ 0)]; congr 1; ring]
    have hK : (k:ℝ)-1≠0 := by linarith
    rw [mul_assoc,mul_div_cancel₀ _ hK]; ring
  let u := ((k:ℝ)^p)⁻¹ • ∑ i,e i
  have un : ‖u‖=1 := by rw [show u=((k:ℝ)^p)⁻¹ • ∑ i,e i from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr kp),eqfull,inv_mul_cancel₀ kp.ne']
  have sep (i : Fin k) : e i≠ -u := by
    intro E
    have r := row Finset.univ i (Finset.mem_univ _)
    rw [Finset.card_univ,Fintype.card_fin] at r
    have B := congrArg (fun w : Space d => ⟪e i,w⟫) E
    simp only [u,inner_neg_right,real_inner_smul_right,r,real_inner_self_eq_norm_sq,unit,one_pow] at B
    have : 0≤((k:ℝ)^p)⁻¹*(1+((k:ℝ)-1)*c) := mul_nonneg (inv_nonneg.mpr kp.le) (by nlinarith [mul_nonneg (sub_nonneg.mpr K.le) c0])
    linarith
  apply equal_mass_of_vectors e u hk unit inj un sep (by linarith) hp'
  · simp [u,smul_smul,kp.ne']
  · intro t
    by_cases emp : t=∅
    · simp [emp,Real.zero_rpow (show p≠0 by linarith)]
    · have POS := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
      have LE : (t.card:ℝ)≤(k:ℝ) := by exact_mod_cast (t.card_le_univ.trans_eq (Fintype.card_fin k))
      apply (sq_le_sq₀ (norm_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).mp
      rw [quad,←power _ (Nat.cast_nonneg _)]
      exact power_chord K (by exact_mod_cast POS) LE hp hp'
/-- A concrete d-dimensional realization: paste a common diagonal vector onto
the d coordinate axes. This gives d equal sinks at an actual optimal branching
point of degree d+1, not the sharp asymptotic growth of either main theorem. -/
theorem dimension_many_equal_sinks (d : ℕ) (hd : 2≤d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    d ∈ equalMassCounts d p := by
  classical
  let c := gamma d p
  have c0 : 0≤c := (gamma_bounds hd hp hp').1
  have c1 : c<1 := (gamma_bounds hd hp hp').2
  let S := Real.sqrt (1+((d:ℝ)-1)*c)
  let b := Real.sqrt (1-c)
  let a := (S-b)/d
  have D : (1:ℝ)<d := by exact_mod_cast (by omega : 1<d)
  have DZ : (d:ℝ) ≠ 0 := by linarith
  have s2 : S^2=1+((d:ℝ)-1)*c := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr D.le) c0])
  have b2 : b^2=1-c := Real.sq_sqrt (by linarith)
  have row : a*a*d + 2*(a*b)=c := by
    apply (mul_right_cancel₀ DZ)
    have ad : a*(d:ℝ)=S-b := div_mul_cancel₀ _ DZ
    calc
      (a*a*d+2*(a*b))*d=(a*d)^2+2*(a*d)*b := by ring
      _=c*d := by rw [ad]; nlinarith only [s2,b2]
  let E (i : Fin d) : Space d := EuclideanSpace.single i 1
  let O : Space d := ∑ i,E i
  have orth (i j : Fin d) : ⟪E i,E j⟫=if i=j then 1 else 0 := by
    simp only [E,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,starRingEnd_apply,star_trivial,one_mul]
  have bi (i : Fin d) : ⟪E i,O⟫=1 := by
    dsimp only [O]; rw [inner_sum]; simp only [orth,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  have ib (i : Fin d) : ⟪O,E i⟫=1 := by rw [real_inner_comm,bi]
  have oo : ⟪O,O⟫=(d:ℝ) := by
    change ⟪∑ i,E i,O⟫=(d:ℝ)
    rw [sum_inner]; simp only [bi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  apply equal_mass_of_gram hd hp hp' (fun i => a • O+b • E i)
  intro i j
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,oo,bi,ib,orth]
  by_cases ij : i=j
  · simp only [if_pos ij]; change _= (1-c)+c; nlinarith only [row,b2]
  · simp only [if_neg ij]; change _=0+c; nlinarith only [row]
end GS
