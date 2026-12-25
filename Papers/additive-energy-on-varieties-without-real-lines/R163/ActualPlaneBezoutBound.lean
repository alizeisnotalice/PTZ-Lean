import R163.ActualPlaneBezout

namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 750000

def degreeSpace_mul {n A B : ℕ} (p : CoordRing n) (h : p.totalDegree+A≤B) :
    degreeSpace n A →ₗ[ℂ] degreeSpace n B where
  toFun a := ⟨p*a.val,(mem_restrictTotalDegree _ _ _).2
    ((totalDegree_mul _ _).trans ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).1 a.2) _).trans h))⟩
  map_add' a b := Subtype.ext (mul_add _ _ _)
  map_smul' c a := by apply Subtype.ext; change p*(c•a.val)=c•(p*a.val); simp [Algebra.smul_def]; ring

def planeMultiples {N : ℕ} (p q : CoordRing 2) (hp : p.totalDegree≤N) (hq : q.totalDegree≤N) :
    (degreeSpace 2 (N-p.totalDegree) × degreeSpace 2 (N-q.totalDegree)) →ₗ[ℂ] degreeSpace 2 N :=
  (degreeSpace_mul p (by omega)).coprod (degreeSpace_mul q (by omega))

theorem planeMultiples_apply {N : ℕ} (p q : CoordRing 2) (hp : p.totalDegree≤N) (hq : q.totalDegree≤N)
    (w : degreeSpace 2 (N-p.totalDegree)×degreeSpace 2 (N-q.totalDegree)) :
    (planeMultiples p q hp hq w).val=p*w.1.val+q*w.2.val := rfl

def planeSyzygyAmbient {N : ℕ} (p q : CoordRing 2) (hN : p.totalDegree+q.totalDegree≤N) :
    degreeSpace 2 (N-p.totalDegree-q.totalDegree) →ₗ[ℂ]
      degreeSpace 2 (N-p.totalDegree)×degreeSpace 2 (N-q.totalDegree) :=
  (degreeSpace_mul (A:=N-p.totalDegree-q.totalDegree) (B:=N-p.totalDegree) q (by omega)).prod
    (-(degreeSpace_mul (A:=N-p.totalDegree-q.totalDegree) (B:=N-q.totalDegree) p (by omega)))

def planeSyzygy {N : ℕ} (p q : CoordRing 2) (hN : p.totalDegree+q.totalDegree≤N) :
    degreeSpace 2 (N-p.totalDegree-q.totalDegree) →ₗ[ℂ]
      LinearMap.ker (planeMultiples (N:=N) p q (by omega) (by omega)) :=
  (planeSyzygyAmbient p q hN).codRestrict _ (fun r=>by
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change p*(q*r.val)+q*(-(p*r.val))=0
    ring)

theorem planeSyzygy_surjective {N : ℕ} {p q : CoordRing 2} (hp : Prime p)
    (hq : q≠0) (hn : ¬p∣q) (hN : p.totalDegree+q.totalDegree≤N) :
    Function.Surjective (planeSyzygy p q hN) := by
  intro z
  let a := z.val.1.val
  let b := z.val.2.val
  have hz : p*a+q*b=0 := by
    have H := congrArg Subtype.val ((LinearMap.mem_ker.mp z.2))
    exact H
  have hpd : p∣q*b := ⟨-a,by linear_combination hz⟩
  have hpb : p∣b := (hp.dvd_mul.mp hpd).resolve_left hn
  obtain ⟨r,hr⟩ := hpb
  have he : a= -(q*r) := by
    rw [hr] at hz
    have H : p*(a+q*r)=0 := by linear_combination hz
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp H).resolve_left hp.ne_zero)
  have hdeg : (-r).totalDegree≤N-p.totalDegree-q.totalDegree := by
    by_cases hr0 : r=0
    · rw [hr0,neg_zero,totalDegree_zero]; omega
    have ha : a.totalDegree≤N-p.totalDegree := (mem_restrictTotalDegree _ _ _).1 z.val.1.2
    rw [he,totalDegree_neg,totalDegree_mul_of_isDomain hq hr0] at ha
    rw [totalDegree_neg]
    omega
  refine ⟨⟨-r,(mem_restrictTotalDegree _ _ _).2 hdeg⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change q*(-r)=a
    rw [he,mul_neg]
  · apply Subtype.ext
    change -(p*(-r))=b
    rw [hr,mul_neg,neg_neg]

/-- Bézout without multiplicity for actual finite subsets of the common
zero locus of two true bivariate polynomials. The bound is the product
of their total degrees; no projective theorem is assumed. -/
theorem actual_plane_bezout {p q : CoordRing 2} (hp : Prime p) (hq : q≠0)
    (hn : ¬p∣q) (T : Finset (ComplexCoords 2))
    (hT : ∀ x∈T,MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0) :
    T.card≤p.totalDegree*q.totalDegree := by
  classical
  let d := p.totalDegree
  let e := q.totalDegree
  let N := T.card+d+e
  have hN : p.totalDegree+q.totalDegree≤N := by dsimp [N,d,e]; omega
  have hTN : T.card≤N := by dsimp [N]; omega
  let S := planeMultiples p q (N:=N) (by omega) (by omega)
  let E := finiteEvaluation (N:=N) T
  let K := planeSyzygy p q hN
  have hKs : Function.Surjective K := planeSyzygy_surjective hp hq hn hN
  have hKdim := LinearMap.finrank_range_le K
  have hrangeK := LinearMap.range_eq_top.mpr hKs
  rw [hrangeK,finrank_top] at hKdim
  have hKbound : Module.finrank ℂ (LinearMap.ker S)≤Module.finrank ℂ (degreeSpace 2 (N-d-e)) := hKdim
  have hSdim := LinearMap.finrank_range_add_finrank_ker S
  rw [Module.finrank_prod] at hSdim
  have hEs : Function.Surjective E := finiteEvaluation_surjective T hTN
  have hEdim := LinearMap.finrank_range_add_finrank_ker E
  rw [LinearMap.range_eq_top.mpr hEs,finrank_top,Module.finrank_pi,Fintype.card_coe] at hEdim
  have hSE : LinearMap.range S≤LinearMap.ker E := by
    rintro z ⟨w,rfl⟩
    rw [LinearMap.mem_ker]
    funext x
    change MvPolynomial.eval x.val (p*w.1.val+q*w.2.val)=0
    simp [map_add,map_mul,(hT x.val x.2).1,(hT x.val x.2).2]
  have hSEdim := Submodule.finrank_mono hSE
  have H : T.card+Module.finrank ℂ (degreeSpace 2 (N-d))+Module.finrank ℂ (degreeSpace 2 (N-e))
      ≤Module.finrank ℂ (degreeSpace 2 N)+Module.finrank ℂ (degreeSpace 2 (N-d-e)) := by
    change Module.finrank ℂ (LinearMap.range S)+Module.finrank ℂ (LinearMap.ker S)=
      Module.finrank ℂ (degreeSpace 2 (N-d))+Module.finrank ℂ (degreeSpace 2 (N-e)) at hSdim
    omega
  have H0 := plane_degreeSpace_finrank_double N
  have H1 := plane_degreeSpace_finrank_double (N-d)
  have H2 := plane_degreeSpace_finrank_double (N-e)
  have H3 := plane_degreeSpace_finrank_double (N-d-e)
  have h1 : N-d=T.card+e := by dsimp [N]; omega
  have h2 : N-e=T.card+d := by dsimp [N]; omega
  have h3 : N-d-e=T.card := by dsimp [N]; omega
  rw [h3,h1,h2] at H
  rw [h1] at H1
  rw [h2] at H2
  rw [h3] at H3
  have H' := Nat.mul_le_mul_left 2 H
  simp only [Nat.mul_add] at H'
  rw [H0,H1,H2,H3] at H'
  change T.card≤d*e
  dsimp [N] at H'
  nlinarith only [H']

end
end R163.Actual
