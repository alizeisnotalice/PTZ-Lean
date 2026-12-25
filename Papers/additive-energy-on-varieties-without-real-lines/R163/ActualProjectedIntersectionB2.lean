import R163.ActualSylvesterUnequalWeights

/-! A sharper B²-degree annihilator of the true translated intersection
after a single chosen finite normalization. This is an upper bound on
the degree of an annihilating polynomial, not on the sum of the
irreducible-component projective degrees of the intersection itself. -/
namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

theorem positive_first_degree_of_surjective_tail {k:ℕ} {p:CoordRing (k+1)} (hp:p≠0)
    (hs:∀ y:ComplexCoords k,∃ a:ℂ,MvPolynomial.eval (Fin.cons a y) p=0):
    0<(MvPolynomial.finSuccEquiv ℂ k p).natDegree := by
  by_contra! h
  let f:=MvPolynomial.finSuccEquiv ℂ k p
  have hd:f.natDegree=0:=Nat.eq_zero_of_le_zero (show f.natDegree≤0 from h)
  have he:=Polynomial.eq_C_of_natDegree_eq_zero hd
  have H:f.coeff 0=0:=by
    apply MvPolynomial.funext
    intro y
    obtain ⟨a,ha⟩:=hs y
    rw [MvPolynomial.eval_eq_eval_mv_eval'] at ha
    change (f.map (MvPolynomial.eval y)).eval a=0 at ha
    have ha':((Polynomial.C (f.coeff 0)).map (MvPolynomial.eval y)).eval a=0:=by rw [←he];exact ha
    rwa [Polynomial.map_C,Polynomial.eval_C] at ha'
  exact hp ((MvPolynomial.finSuccEquiv ℂ k).injective (by change f=0;rw [he,H,map_zero]))

theorem translated_set_has_exterior {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V)
    (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    ∃ x∈translated V (realEmbed t),x∉V := by
  by_contra! H
  apply hl
  have hsub:V⊆translated V (realEmbed (-t)):=by
    intro x hx
    change x-realEmbed (-t)∈V
    rw [show realEmbed (-t)= -realEmbed t from by funext i;simp [realEmbed,Pi.neg_apply]]
    rw [sub_neg_eq_add]
    apply H
    change x+realEmbed t-realEmbed t∈V
    simpa
  exact real_line_of_translation_subset hV hp (neg_ne_zero.mpr ht) hsub

theorem actual_projected_translation_annihilator {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V)):
    ∃ M:Fin k → RealCoords n,
      (complexMatrixProjection M) '' V=univ∧
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite∧(V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B)∧
      ∀ t:RealCoords n,t≠0→∃ F:MvPolynomial (Fin k) ℝ,F≠0∧F.totalDegree≤B^2∧
        ∀ x∈realPart V∩{x|x-t∈realPart V},MvPolynomial.eval (realMatrixProjection M x) F=0 := by
  obtain ⟨H,hH,hgen⟩:=hV.2.2.2
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin k → RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgin,hM⟩:=actual_normalization_dense n k hV.1 hV.2.1 U (section_coeff_matrix_open H _) ⟨M0,h0⟩
  let π:=complexMatrixProjection M
  have hsurj:π '' V=univ:=linearNormalization_surjective hV.1.1 g M hM hgin hgi
  refine ⟨M,hsurj,fun y=>exact_projective_normalization_fiber hV.1 hV.2.1 H hgen M y0 hMU g hgin hM y,?_⟩
  intro t ht
  obtain ⟨z,hz,hzV⟩:=translated_set_has_exterior hV.1.1 hp hl ht
  let T:=V∩π⁻¹'{π z}
  have hTf:T.Finite:=linearNormalization_finite_fibers g M hM hgin _
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hTf (fun h=>hzV h.1)
  let π':=complexMatrixProjection (Fin.cons a M)
  obtain ⟨p',hp',himage⟩:=integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgin a
  have hPd:p'.totalDegree≤B:=actual_projective_extra_image_degree H hgen M y0 hMU a hp' himage
  have hpx:MvPolynomial.eval (π' z) p'≠0:=by
    intro he
    have H':π' z∈π' '' V:=himage.symm ▸ (show π' z∈{u|MvPolynomial.eval u p'=0} from he)
    obtain ⟨u,hu,huz⟩:=H'
    have huT:u∈T:=⟨hu,by
      have H:=congrArg Fin.tail huz
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    exact ha u huT (congrFun huz 0).symm
  let q:=translatePoly (π' (realEmbed t)) p'
  have hq:Prime q:=translatePoly_prime _ hp'
  have hqd:q.totalDegree≤B:=(translatePoly_degree _ _).trans hPd
  have hqzero (w:ComplexCoords n) (hw:w∈translated V (realEmbed t)):MvPolynomial.eval (π' w) q=0:=by
    change w-realEmbed t∈V at hw
    dsimp [q]
    rw [translatePoly_eval,←map_sub]
    have H':π' (w-realEmbed t)∈π' '' V:=⟨_,hw,rfl⟩
    rw [himage] at H'
    exact H'
  have hnd:¬p'∣q:=by
    rintro ⟨r,hr⟩
    have hu:IsUnit r:=(hq.irreducible.isUnit_or_isUnit hr).resolve_left hp'.not_unit
    have hev:=hqzero z hz
    rw [hr,map_mul] at hev
    exact (hu.map (MvPolynomial.eval (π' z))).ne_zero ((mul_eq_zero.mp hev).resolve_left hpx)
  have hpfirst:0<(MvPolynomial.finSuccEquiv ℂ k p').natDegree:=by
    apply positive_first_degree_of_surjective_tail hp'.ne_zero
    intro y
    obtain ⟨x,hx,hxy⟩:(∃ x∈V,π x=y):=by
      have H:y∈π '' V:=by rw [hsurj];trivial
      exact H
    refine ⟨π' x 0,?_⟩
    have H:Fin.cons (π' x 0) y=π' x:=by
      rw [←hxy,←extraProjection_tail a M x,Fin.cons_self_tail]
    rw [H]
    change π' x∈{z|MvPolynomial.eval z p'=0}
    rw [←himage]
    exact ⟨x,hx,rfl⟩
  have hqfirst:0<(MvPolynomial.finSuccEquiv ℂ k q).natDegree:=by
    apply positive_first_degree_of_surjective_tail hq.ne_zero
    intro y
    have H:y-π (realEmbed t)∈π '' V:=by rw [hsurj];trivial
    obtain ⟨x,hx,hxy⟩:=H
    let w:=x+realEmbed t
    have hw:π w=y:=by simp [w,map_add,hxy]
    have hw' : w∈translated V (realEmbed t):=by change x+realEmbed t-realEmbed t∈V;simpa
    refine ⟨π' w 0,?_⟩
    have H':Fin.cons (π' w 0) y=π' w:=by rw [←hw,←extraProjection_tail a M w,Fin.cons_self_tail]
    rw [H']
    exact hqzero w hw'
  obtain ⟨R,hR,hRd,hRzero⟩:=actual_prime_intersection_projection_equation hp' hq hnd hpfirst hqfirst
  have hRd':R.totalDegree≤B^2:=
    hRd.trans (by rw [pow_two];exact Nat.mul_le_mul hPd hqd)
  have hRreal:∀ x∈realPart V∩{x|x-t∈realPart V},MvPolynomial.eval (realEmbed (realMatrixProjection M x)) R=0:=by
    intro x hx
    rw [←matrixProjection_real_compatible]
    change MvPolynomial.eval (π (realEmbed x)) R=0
    rw [←extraProjection_tail a M]
    apply hRzero
    · change π' (realEmbed x)∈{z|MvPolynomial.eval z p'=0}
      rw [←himage]
      exact ⟨_,hx.1,rfl⟩
    · apply hqzero
      change realEmbed x-realEmbed t∈V
      rw [←realEmbed_sub]
      exact hx.2
  by_cases hre:realCoeffPoly R≠0
  · refine ⟨realCoeffPoly R,hre,(realCoeffPoly_degree R).trans hRd',?_⟩
    intro x hx
    rw [realCoeffPoly_eval,hRreal x hx,Complex.zero_re]
  · have him:imagCoeffPoly R≠0:=by
      intro he
      apply hR
      apply complexPoly_eq_zero_of_real_eval
      intro x
      apply Complex.ext
      · rw [←realCoeffPoly_eval,not_ne_iff.mp hre,map_zero,Complex.zero_re]
      · rw [←imagCoeffPoly_eval,he,map_zero,Complex.zero_im]
    refine ⟨imagCoeffPoly R,him,(imagCoeffPoly_degree R).trans hRd',?_⟩
    intro x hx
    rw [imagCoeffPoly_eval,hRreal x hx,Complex.zero_im]

/-- Restricted genuine source K=C_n B^n D^(k−1) crossing estimate.
It holds for all D≥1 when ambient n≥4k−2; if D≥B², n≥2k suffices.
This does not assert the original bound for the remaining dimensions. -/
theorem actual_projective_crossing_large_codim {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (hk:2≤k):
    ∃ M:Fin k → RealCoords n,
      (complexMatrixProjection M) '' V=univ∧
      (∀ y,(V∩(complexMatrixProjection M)⁻¹'{y}).Finite∧(V∩(complexMatrixProjection M)⁻¹'{y}).ncard≤B)∧
      ∀ (D:ℕ) (q:MvPolynomial (Fin k) ℝ),1≤D→q.totalDegree≤D→
        (4*k-2≤n ∨ (2*k≤n∧B^2≤D))→
        ∀ t:RealCoords n,t≠0→
        let S:=projectedCrossLabels ((realMatrixProjection M) '' (realPart V∩{x|x-t∈realPart V}))
          (polynomialComplement q) (realMatrixProjection M t)
        S.Finite∧S.ncard≤(2*33^n)*B^n*D^(k-1) := by
  obtain ⟨M,hM,hfib,hann⟩:=actual_projected_translation_annihilator hV hp hl
  refine ⟨M,hM,hfib,?_⟩
  intro D q hD hq hlarge t ht
  obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
  obtain ⟨F,hFn,hFd,hF⟩:=hann t ht
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
  have hST:S⊆T:=by
    apply image_mono
    intro x hx
    refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
    obtain ⟨y,hy,rfl⟩:=hx.1.1
    exact hF y hy
  have hB:1≤B:=hV.2.2.1
  have hj:j≤n:=by have hh:=actual_irred_dimension_le_ambient hV.1 hV.2.1;omega
  rcases hlarge with hlarge|⟨hlarge,hBD⟩
  · obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_bound F q hFn (π t) D hD hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _≤(2*B^2)*(33*(B^2)^2*D)^j:=by gcongr
      _=(2*33^j)*B^(4*j+2)*D^j:=by
        have hpow:((B^2)^2)^j=B^(4*j):=by rw [←pow_mul,←pow_mul];congr 1;ring
        rw [mul_pow,mul_pow,hpow,pow_add]
        ring
      _≤_:=by
        have hh:4*j+2≤n:=by omega
        rw [Nat.add_sub_cancel]
        gcongr <;> first | assumption | decide
  · obtain ⟨hTf,hTc⟩:=actual_hypersurface_crossing_bound_sharp_degree F q hFn (π t) D hD (hFd.trans hBD) hq
    refine ⟨hTf.subset hST,(Set.ncard_le_ncard hST hTf).trans (hTc.trans ?_)⟩
    calc
      _≤(2*B^2)*(33*B^2*D)^j:=by gcongr
      _=(2*33^j)*B^(2*j+2)*D^j:=by
        rw [mul_pow,mul_pow,←pow_mul,pow_add]
        ring
      _≤_:=by
        have hh:2*j+2≤n:=by omega
        rw [Nat.add_sub_cancel]
        gcongr <;> first | assumption | decide


end
end R163.Actual
