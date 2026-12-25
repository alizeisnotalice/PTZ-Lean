import R163.ActualControlledProjection

namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem weightedDegree_sub_C {n d:ℕ} {P:Polynomial (CoordRing n)}
    (hP:WeightedDegreeLE P d) (a:ℂ) :
    WeightedDegreeLE (P-Polynomial.C (MvPolynomial.C a)) d := by
  intro i hi
  by_cases he:i=0
  · subst i
    rw [Polynomial.coeff_sub,Polynomial.coeff_C_zero]
    have hh:(P.coeff 0).totalDegree≤d:=by
      by_cases H:P.coeff 0=0
      · simp [H]
      · simpa using hP 0 H
    exact (Nat.add_zero _ ▸ (totalDegree_sub _ _).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)];exact hh))
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C_ne_zero he,sub_zero] at hi ⊢
    exact hP i hi

theorem weightedDegree_derivative {n d:ℕ} {P:Polynomial (CoordRing n)}
    (hP:WeightedDegreeLE P d) :
    WeightedDegreeLE P.derivative (d-1) := by
  intro i hi
  rw [Polynomial.coeff_derivative] at hi ⊢
  have hn:P.coeff (i+1)≠0:=fun h=>hi (by rw [h,zero_mul])
  have hcast : ((i:CoordRing n)+1)=MvPolynomial.C ((i:ℂ)+1) := by simp
  rw [hcast]
  have hdeg:(P.coeff (i+1)*MvPolynomial.C ((i:ℂ)+1)).totalDegree≤(P.coeff (i+1)).totalDegree:=(totalDegree_mul _ _).trans (by rw [totalDegree_C,add_zero])
  have H:=hP _ hn
  omega

/-- Subtract a constant perturbation while retaining true monicity and degree. -/
theorem monic_normalized_sub {n d:ℕ} {P:Polynomial (CoordRing n)}
    {a:ℂ} (ha:a≠0) (hd:0<d) (hPd:P.natDegree=d)
    (hPa:P.leadingCoeff=MvPolynomial.C a) (ε:ℝ) :
    let f:=Polynomial.C (MvPolynomial.C a⁻¹)*(P-Polynomial.C (MvPolynomial.C (ε:ℂ)))
    f.Monic ∧ f.natDegree=d := by
  let Q:=P-Polynomial.C (MvPolynomial.C (ε:ℂ))
  have hCd:(Polynomial.C (MvPolynomial.C (ε:ℂ)):Polynomial (CoordRing n)).natDegree<P.natDegree:=by rw [Polynomial.natDegree_C,hPd];exact hd
  have hQd:Q.natDegree=d:=by rw [show Q=P-Polynomial.C (MvPolynomial.C (ε:ℂ)) from rfl,Polynomial.natDegree_sub_eq_left_of_natDegree_lt hCd,hPd]
  have hQa:Q.leadingCoeff=MvPolynomial.C a:=by
    have hdg : (Polynomial.C (MvPolynomial.C (ε:ℂ)):Polynomial (CoordRing n)).degree<P.degree := by
      apply lt_of_le_of_lt Polynomial.degree_le_natDegree
      rw [Polynomial.degree_eq_natDegree (by intro H;rw [H,Polynomial.natDegree_zero] at hPd;omega)]
      exact_mod_cast hCd
    rw [show Q=P-Polynomial.C (MvPolynomial.C (ε:ℂ)) from rfl,Polynomial.leadingCoeff_sub_of_degree_lt hdg,hPa]
  have hQn:Q≠0:=fun h=>by rw [h,Polynomial.natDegree_zero] at hQd;omega
  have hCna: (MvPolynomial.C a⁻¹:CoordRing n)≠0 := C_ne_zero.mpr (inv_ne_zero ha)
  let f:=Polynomial.C (MvPolynomial.C a⁻¹)*Q
  have hfdeg:f.natDegree=d:=by
    rw [show f=Polynomial.C (MvPolynomial.C a⁻¹)*Q from rfl,Polynomial.natDegree_C_mul hCna,hQd]
  refine ⟨?_,hfdeg⟩
  change f.leadingCoeff=1
  rw [show f=Polynomial.C (MvPolynomial.C a⁻¹)*Q from rfl,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,hQa,←map_mul,inv_mul_cancel₀ ha,map_one]

/-- A real polynomial receiver detecting all possible common roots between
a simple monic polynomial and the two genuine cut polynomials. -/
theorem resultant_gate {n d D:ℕ} {f g h:Polynomial (CoordRing n)}
    (hf:f.Monic) (hfd:f.natDegree=d) (hd:0<d)
    (hfw:WeightedDegreeLE f d) (hg:WeightedDegreeLE g D) (hh:WeightedDegreeLE h D) :
    ∃ R:MvPolynomial (Fin n) ℝ,R.totalDegree≤2*(d*(d-1)+2*d*D) ∧
      ∀ z:RealCoords n,
      MvPolynomial.eval z R≠0 ↔
      (∀ t:ℂ,(f.map (MvPolynomial.eval (realEmbed z))).eval t=0→
          (f.derivative.map (MvPolynomial.eval (realEmbed z))).eval t≠0 ∧
          (g.map (MvPolynomial.eval (realEmbed z))).eval t≠0 ∧
          (h.map (MvPolynomial.eval (realEmbed z))).eval t≠0) := by
  let a:=sylvester d (d-1) f f.derivative
  let b:=sylvester d D f g
  let c:=sylvester d D f h
  let F:=a*b*c
  let R:=sumSquaresEquation (fun _ : Fin 1=>F)
  have hdeg:F.totalDegree≤d*(d-1)+2*d*D := by
    have ha := sylvester_weighted_degree hfw (weightedDegree_derivative hfw)
    have hb := sylvester_weighted_degree hfw hg
    have hc := sylvester_weighted_degree hfw hh
    have h1: F.totalDegree≤a.totalDegree+b.totalDegree+c.totalDegree := by
      unfold F
      exact (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_mul _ _) _)
    change a.totalDegree≤_ at ha
    change b.totalDegree≤_ at hb
    change c.totalDegree≤_ at hc
    rw [Nat.mul_assoc, two_mul]
    omega
  refine ⟨R,sumSquaresEquation_degree _ (fun _=>hdeg),?_⟩
  intro z
  have ha:=sylvester_specialize_zero_iff hf hfd hd (weightedDegree_derivative hfw) (realEmbed z)
  have hb:=sylvester_specialize_zero_iff hf hfd hd hg (realEmbed z)
  have hc:=sylvester_specialize_zero_iff hf hfd hd hh (realEmbed z)
  change (MvPolynomial.eval z R≠0)↔_
  rw [ne_eq,sumSquaresEquation_zero_iff]
  simp only [Fin.forall_fin_one,R]
  change MvPolynomial.eval (realEmbed z) F≠0 ↔_
  unfold F
  simp only [map_mul,mul_ne_zero_iff]
  change (MvPolynomial.eval (realEmbed z) a≠0 ∧ MvPolynomial.eval (realEmbed z) b≠0) ∧ MvPolynomial.eval (realEmbed z) c≠0 ↔_
  constructor
  · rintro ⟨⟨ha',hb'⟩,hc'⟩ t ht
    refine ⟨fun h0=>ha' (ha.mpr ⟨t,ht,h0⟩),fun h0=>hb' (hb.mpr ⟨t,ht,h0⟩),fun h0=>hc' (hc.mpr ⟨t,ht,h0⟩)⟩
  · intro H
    refine ⟨⟨fun h0=>?_,fun h0=>?_⟩,fun h0=>?_⟩
    · obtain ⟨t,ht,ht'⟩:=ha.mp h0
      exact (H t ht).1 ht'
    · obtain ⟨t,ht,ht'⟩:=hb.mp h0
      exact (H t ht).2.1 ht'
    · obtain ⟨t,ht,ht'⟩:=hc.mp h0
      exact (H t ht).2.2 ht' 

end
end R163.Actual
