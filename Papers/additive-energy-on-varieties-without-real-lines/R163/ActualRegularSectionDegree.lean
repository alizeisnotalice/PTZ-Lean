import R163.ActualSectionCompactness

/-! A regular genuine finite complementary section computes an upper
bound for the actual projective degree. Only verified algebraic roots,
compact unit representatives, and actual secant limits enter. -/
namespace R163.Actual
open Set Ideal MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_polynomial_good_parameter_sequence {n:ℕ} {H:CoordRing n} (hH:H≠0)
    (w0:RealCoords n):
    ∃ w:ℕ → RealCoords n,Tendsto w atTop (𝓝 w0)∧∀ l,MvPolynomial.eval (realEmbed (w l)) H≠0 := by
  have hnear:∀ l:ℕ,∃ w:RealCoords n,dist w w0<1/((l:ℝ)+1)∧MvPolynomial.eval (realEmbed w) H≠0:=by
    intro l
    have hp:0<1/((l:ℝ)+1):=by positivity
    let U:=Metric.ball w0 (1/((l:ℝ)+1))
    by_cases h:∃ w∈U,MvPolynomial.eval (realEmbed w) H≠0
    · exact h
    · push_neg at h
      exact (hH (complexPoly_zero_of_real_open H U Metric.isOpen_ball ⟨w0,Metric.mem_ball_self hp⟩ h)).elim
  choose w hw hval using hnear
  refine ⟨w,?_,hval⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _=>dist_nonneg) (fun l=>(hw l).le) tendsto_one_div_add_atTop_nhds_zero_nat

theorem actual_regular_section_calculates_degree_upper {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (M:Fin k → RealCoords n) (y:RealCoords k) (P:Fin n → CoordRing (k+1))
    (hcenter:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0)
    (hfinite:(V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).Finite)
    (hP:∀ z∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (z j) (complexMatrixProjection M z)) (P j)=0)
    (hreg:∀ z∈V,complexMatrixProjection M z=realEmbed y → ∀ j:Fin n,
      MvPolynomial.eval (Fin.cons (z j) (realEmbed y)) (MvPolynomial.pderiv 0 (P j))≠0):
    ProjectiveDegreeLE V k (V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).ncard := by
  let T:=V∩(complexMatrixProjection M)⁻¹'{realEmbed y}
  let B:=T.ncard
  let r:=B+1
  obtain ⟨G,hG,h⟩:=actual_generic_projective_threshold (d:=k) V r
  refine ⟨G,hG,fun C hC=>?_⟩
  rcases h with h|h
  · exfalso
    obtain ⟨E,hE,hEgen⟩:=actual_generic_no_infinity hV hd
    let w0:RealCoords (k*(n+1)):=fun u=>
      (Fin.cons (-y (finProdFinEquiv.symm u).1) (M (finProdFinEquiv.symm u).1):RealCoords (n+1)) (finProdFinEquiv.symm u).2
    have hw0:sectionMatrix (realEmbed w0)=affineSectionParameters M (realEmbed y):=by
      funext i j
      simp only [w0,sectionMatrix,realEmbed,affineSectionParameters,Equiv.symm_apply_apply]
      cases j using Fin.cases <;> simp [realEmbed]
    obtain ⟨w,hw,hwG⟩:=actual_polynomial_good_parameter_sequence (mul_ne_zero hG hE) w0
    let A(l:ℕ):Fin k → ComplexCoords (n+1):=sectionMatrix (realEmbed (w l))
    have hA:Tendsto A atTop (𝓝 (affineSectionParameters M (realEmbed y))):=by
      rw [←hw0]
      apply tendsto_pi_nhds.mpr
      intro i
      apply tendsto_pi_nhds.mpr
      intro j
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hw) (finProdFinEquiv (i,j)))
    have hW:∀ l,∃ x:Fin r → ComplexCoords n,(∀ i,x i∈affineComplexSection V (A l))∧Function.Injective x:=by
      intro l
      have hg:MvPolynomial.eval (realEmbed (w l)) G≠0:=left_ne_zero_of_mul (by simpa only [map_mul] using hwG l)
      have he:MvPolynomial.eval (realEmbed (w l)) E≠0:=right_ne_zero_of_mul (by simpa only [map_mul] using hwG l)
      have hPE:sectionParameters (sectionMatrix (realEmbed (w l)))=realEmbed (w l):=by
        funext u
        change realEmbed (w l) (finProdFinEquiv (finProdFinEquiv.symm u))=realEmbed (w l) u
        rw [Equiv.apply_symm_apply]
      have hC0:=hEgen (A l) (by simpa only [A,hPE] using he)
      obtain ⟨f,hf,hfi⟩:=h (realEmbed (w l)) hg
      have hEq:=projective_section_affine_eq_of_no_infty hV.1 (A l) hC0
      have hpre:∀ i:Fin r,∃ x∈affineComplexSection V (A l),Fin.cons (1:ℂ) x=f i:=by
        intro i
        have H:f i∈projectiveSection V (A l):=hf i
        rw [hEq] at H
        exact H
      choose x hx hxe using hpre
      refine ⟨x,hx,?_⟩
      intro i j hij
      apply hfi
      rw [←hxe i,←hxe j,hij]
    choose x hx hinj using hW
    obtain ⟨z,φ,hφ,hzlim,hz⟩:=actual_section_tuple_subsequence hV.1 M (realEmbed y) hcenter A hA x hx
    have hzi:=actual_regular_section_limit_injective M (realEmbed y) P hP hreg (A∘φ)
      (hA.comp hφ.tendsto_atTop) (x∘φ) (fun l i=>hx (φ l) i) (fun l=>hinj (φ l)) z hzlim hz
    exact ((finite_ncard_le_iff_no_many T B).mp ⟨hfinite,le_rfl⟩) ⟨z,hz,hzi⟩
  · have hnone:=h (sectionParameters C) hC
    rw [sectionMatrix_parameters] at hnone
    exact (finite_ncard_le_iff_no_many (projectiveSection V C) B).mpr hnone

end
end R163.Actual
