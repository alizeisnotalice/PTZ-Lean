import R163.ActualHamSandwich

/-! The exact finite sign-pattern iteration of polynomial bisection and
the geometric degree-clock budget. These are the actual finite projected
points, with points on zero sets omitted from all sign cells. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def signPred (u : ℝ) (s : Bool) : Prop := if s then 0<u else u<0

instance (u : ℝ) (s : Bool) : Decidable (signPred u s) := by unfold signPred; infer_instance

def polynomialSignCell {k r : ℕ} (A : Finset (RealCoords k))
    (P : Fin r→RealPoly k) (s : Fin r→Bool) : Finset (RealCoords k) :=
  A.filter (fun x=>∀ i,signPred (MvPolynomial.eval x (P i)) (s i))

theorem polynomialSignCell_snoc {k r : ℕ} (A : Finset (RealCoords k))
    (P : Fin r→RealPoly k) (q : RealPoly k) (s : Fin (r+1)→Bool) :
    polynomialSignCell A (Fin.snoc P q) s=
      (polynomialSignCell A P (fun i=>s i.castSucc)).filter
        (fun x=>signPred (MvPolynomial.eval x q) (s (Fin.last r))) := by
  classical
  ext x
  simp only [polynomialSignCell,Finset.mem_filter]
  constructor
  · rintro ⟨hx,h⟩
    exact ⟨⟨hx,fun i=>by simpa only [Fin.snoc_castSucc] using h i.castSucc⟩,
      by simpa only [Fin.snoc_last] using h (Fin.last r)⟩
  · rintro ⟨⟨hx,h⟩,hl⟩
    refine ⟨hx,fun i=>?_⟩
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [Fin.snoc_last] using hl
    · simpa only [Fin.snoc_castSucc] using h j

theorem power_clock_bisector_count {k r : ℕ} (hk : 0<k) :
    2^r<(2^(r/k+1)+1)^k := by
  have hmod := Nat.mod_lt r hk
  have he := Nat.mod_add_div r k
  have hs : r<(r/k+1)*k := by rw [Nat.add_mul,one_mul,mul_comm (r/k) k]; omega
  calc
    _ < 2^((r/k+1)*k) := Nat.pow_lt_pow_right (by decide) hs
    _ = (2^(r/k+1))^k := pow_mul 2 _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) k

/-- Each true sign cell has at most 2^{-r} of the points. At step i use
monomials with exponents at most 2^{floor(i/k)+1} in every coordinate;
their total degree is no more than k times that number. -/
theorem actual_sign_partition_iteration (H : FinitePolynomialBisect) {k : ℕ} (hk : 0<k)
    (A : Finset (RealCoords k)) (r : ℕ) :
    ∃ P : Fin r→RealPoly k,
      (∀ i,P i≠0 ∧ (P i).totalDegree≤k*2^(i.val/k+1)) ∧
      ∀ s : Fin r→Bool, 2^r*(polynomialSignCell A P s).card≤A.card := by
  classical
  induction r with
  | zero =>
    refine ⟨Fin.elim0,fun i=>Fin.elim0 i,?_⟩
    intro s
    simp [polynomialSignCell]
  | succ r ih =>
    obtain ⟨P,hP,hbal⟩ := ih
    let e : (Fin r→Bool)≃Fin (2^r) :=
      (Fintype.equivFin (Fin r→Bool)).trans (finCongr (by simp [Fintype.card_fun]))
    let B := fun i : Fin (2^r)=>polynomialSignCell A P (e.symm i)
    obtain ⟨q,hq,hqd,hqbal⟩ := H k (2^(r/k+1)) (2^r) (power_clock_bisector_count hk) B
    refine ⟨Fin.snoc P q,fun i=>?_,fun s=>?_⟩
    · refine Fin.lastCases ?_ (fun j=>?_) i
      · simpa only [Fin.snoc_last,Fin.val_last] using And.intro hq hqd
      · simpa only [Fin.snoc_castSucc] using hP j
    · let s' : Fin r→Bool := fun i=>s i.castSucc
      have H' := hqbal (e s')
      simp only [B,Equiv.symm_apply_apply] at H'
      have hnew : 2*(polynomialSignCell A (Fin.snoc P q) s).card≤
          (polynomialSignCell A P s').card := by
        rw [polynomialSignCell_snoc]
        change 2*((polynomialSignCell A P s').filter (fun x=>signPred (MvPolynomial.eval x q) (s (Fin.last r)))).card≤_
        cases hs : s (Fin.last r)
        · simpa [signPred,hs] using H'.2
        · simpa [signPred,hs] using H'.1
      calc
        _ = 2^r*(2*(polynomialSignCell A (Fin.snoc P q) s).card) := by rw [pow_succ]; ring
        _ ≤ 2^r*(polynomialSignCell A P s').card := Nat.mul_le_mul_left _ hnew
        _ ≤ _ := hbal s'

/-- Exponential schedule in blocks of k cuts, with geometric rather than
logarithmic accumulated degree. -/
theorem actual_power_clock_sum {k : ℕ} (hk : 0<k) (L : ℕ) :
    (∑ i ∈ Finset.range (k*L),k*2^(i/k+1))+2*k^2=2*k^2*2^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.mul_succ,Finset.sum_range_add]
    have H : (∑ i ∈ Finset.range k,k*2^((k*L+i)/k+1))=k^2*2^(L+1) := by
      rw [Finset.sum_congr rfl (fun i hi=>show k*2^((k*L+i)/k+1)=k*2^(L+1) from by
        rw [Nat.mul_add_div hk,Nat.div_eq_of_lt (Finset.mem_range.mp hi),add_zero])]
      simp
      ring
    rw [H]
    calc
      _ = ((∑ x ∈ Finset.range (k*L),k*2^(x/k+1))+2*k^2)+k^2*2^(L+1) := by ring
      _ = _ := by rw [ih]; simp only [pow_succ 2 L]; ring

theorem actual_sign_partition_degree {k : ℕ} (hk : 0<k) (L : ℕ)
    (P : Fin (k*L)→RealPoly k)
    (hP : ∀ i,(P i).totalDegree≤k*2^(i.val/k+1)) :
    (∏ i,P i).totalDegree≤2*k^2*2^L := by
  calc
    _ ≤ ∑ i,(P i).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ i : Fin (k*L),k*2^(i.val/k+1) := Finset.sum_le_sum (fun i hi=>hP i)
    _ ≤ _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i=>k*2^(i/k+1)) (k*L)]
      have H := actual_power_clock_sum hk L
      omega

/-- True connected cells of the actual product polynomial are contained
in individual sign cells: continuous image into the real line and the
intermediate value property prevent a sign change without a zero. -/
theorem actual_component_subset_signCell {k r : ℕ} (A : Finset (RealCoords k))
    (P : Fin r→RealPoly k) (z : RealCoords k) (hz : MvPolynomial.eval z (∏ i,P i)≠0) :
    (A.filter (fun y=>y∈connectedComponentIn {y | MvPolynomial.eval y (∏ i,P i)≠0} z)) ⊆
      polynomialSignCell A P (fun i=> decide (0<MvPolynomial.eval z (P i))) := by
  classical
  let U := {y : RealCoords k | MvPolynomial.eval y (∏ i,P i)≠0}
  let C := connectedComponentIn U z
  have hzC : z∈C := mem_connectedComponentIn hz
  have hCU : C⊆U := connectedComponentIn_subset U z
  have hne (y : RealCoords k) (hy : y∈C) (i : Fin r) : MvPolynomial.eval y (P i)≠0 := by
    have H := hCU hy
    change MvPolynomial.eval y (∏ i,P i)≠0 at H
    rw [map_prod] at H
    exact (Finset.prod_ne_zero_iff.mp H) i (Finset.mem_univ _)
  intro y hy
  obtain ⟨hyA,hyC⟩ := Finset.mem_filter.mp hy
  apply Finset.mem_filter.mpr
  refine ⟨hyA,?_⟩
  intro i
  let f := fun x=>MvPolynomial.eval x (P i)
  have hpre : (f '' C).OrdConnected :=
    (isPreconnected_connectedComponentIn.image f ((MvPolynomial.continuous_eval (P i)).continuousOn)).ordConnected
  have hnz : (0:ℝ)∉f '' C := by
    rintro ⟨x,hx,he⟩
    exact hne x hx i he
  have hzi : f z∈f '' C := ⟨z,hzC,rfl⟩
  have hyi : f y∈f '' C := ⟨y,hyC,rfl⟩
  by_cases hpos : 0<f z
  · have hypos : 0<f y := by
      by_contra H
      exact hnz (hpre.out hyi hzi ⟨le_of_not_gt H,hpos.le⟩)
    simpa [f,signPred,hpos] using hypos
  · have hzneg : f z<0 := lt_of_le_of_ne (le_of_not_gt hpos) (hne z hzC i)
    have hyneg : f y<0 := by
      by_contra H
      exact hnz (hpre.out hzi hyi ⟨hzneg.le,le_of_not_gt H⟩)
    simpa [f,signPred,hpos] using hyneg

end
end R163.Actual
