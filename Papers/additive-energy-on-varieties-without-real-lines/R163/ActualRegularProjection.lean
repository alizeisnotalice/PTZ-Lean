import R163.ActualLinearCutIteration

/-! Genuine regular finite real-linear projections: separating one-coordinate
hypersurface polynomials have simple specialized roots above a common
generic real target. -/
namespace R163.Actual
open Set Ideal MvPolynomial Polynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
theorem actual_generic_squarefree_univariate {k : ℕ} (q : Polynomial (CoordRing k))
    (hq : Irreducible q) (hd : q.natDegree≠0)
    :
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0→
      (q.map (MvPolynomial.eval y)).Separable := by
  let A := CoordRing k
  letI : NormalizationMonoid A := UniqueFactorizationMonoid.normalizationMonoid
  letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let K := FractionRing A
  let f := algebraMap A K
  let Q := q.map f
  have hirr : Irreducible Q :=
    (hq.isPrimitive hd).irreducible_iff_irreducible_map_fraction_map.mp hq
  have hsep := hirr.separable
  obtain ⟨u,v,huv⟩ := (Polynomial.separable_def Q).mp hsep
  obtain ⟨d,U,hd0,hU⟩ := fractionPoly_clear u
  obtain ⟨e,V,he,hV⟩ := fractionPoly_clear v
  have hde : d*e≠0 := mul_ne_zero hd0 he
  have hcleared : (Polynomial.C e*U)*q+(Polynomial.C d*V)*q.derivative=Polynomial.C (d*e) := by
    apply Polynomial.map_injective (f:=f) (IsFractionRing.injective A K)
    simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C]
    rw [show Polynomial.map f U=Polynomial.C (f d)*u from hU,show Polynomial.map f V=Polynomial.C (f e)*v from hV,←Polynomial.derivative_map]
    change (Polynomial.C (f e)*(Polynomial.C (f d)*u))*Q+
      (Polynomial.C (f d)*(Polynomial.C (f e)*v))*Q.derivative=Polynomial.C (f (d*e))
    rw [map_mul,Polynomial.C_mul]
    calc
      _=Polynomial.C (f d)*Polynomial.C (f e)*(u*Q+v*Q.derivative) := by ring
      _=_ := by rw [huv,mul_one]
  refine ⟨d*e,hde,?_⟩
  intro y hy
  let ev := MvPolynomial.eval y
  let Qy := q.map ev
  have H := congrArg (Polynomial.map ev) hcleared
  simp only [Polynomial.map_add,Polynomial.map_mul] at H
  rw [Polynomial.map_C,Polynomial.map_C,Polynomial.map_C,←Polynomial.derivative_map] at H
  change (Polynomial.C (ev e)*U.map ev)*Qy+(Polynomial.C (ev d)*V.map ev)*Qy.derivative=Polynomial.C (ev (d*e)) at H
  have hsep' : Qy.Separable := by
    rw [Polynomial.separable_def Qy]
    refine ⟨Polynomial.C (ev (d*e))⁻¹*(Polynomial.C (ev e)*U.map ev),
      Polynomial.C (ev (d*e))⁻¹*(Polynomial.C (ev d)*V.map ev),?_⟩
    calc
      _=Polynomial.C (ev (d*e))⁻¹*((Polynomial.C (ev e)*U.map ev)*Qy+
        (Polynomial.C (ev d)*V.map ev)*Qy.derivative) := by ring
      _=1 := by rw [H,←Polynomial.C_mul,inv_mul_cancel₀ hy,Polynomial.C_1]
  exact hsep'

theorem finSuccEquiv_pderiv_zero {k:ℕ} (p:CoordRing (k+1)):
    MvPolynomial.finSuccEquiv ℂ k (MvPolynomial.pderiv 0 p)=
      (MvPolynomial.finSuccEquiv ℂ k p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C c=>simp [MvPolynomial.pderiv_C,MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq=>simp [map_add,hp,hq,Polynomial.derivative_add]
  | mul_X p i hp=>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,map_mul,Polynomial.derivative_mul,hp]
    cases i using Fin.cases with
    | zero=>simp [MvPolynomial.pderiv_X_self,MvPolynomial.finSuccEquiv_X_zero]
    | succ i=>simp [MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero i),MvPolynomial.finSuccEquiv_X_succ]

theorem actual_prime_coordinate_hypersurface_regular {k:ℕ} {p:CoordRing (k+1)}
    (hp:Prime p) (hs:∀ y:ComplexCoords k,∃ t:ℂ,MvPolynomial.eval (Fin.cons t y) p=0):
    ∃ G:CoordRing k,G≠0∧∀ y:ComplexCoords k,MvPolynomial.eval y G≠0 →
      ∀ t:ℂ,MvPolynomial.eval (Fin.cons t y) p=0 →
        MvPolynomial.eval (Fin.cons t y) (MvPolynomial.pderiv 0 p)≠0 := by
  let q:=MvPolynomial.finSuccEquiv ℂ k p
  have hq:Irreducible q:=(MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℂ k)).2 hp.irreducible
  have hd:q.natDegree≠0:=by
    intro he
    have heq:q=Polynomial.C (q.coeff 0):=Polynomial.eq_C_of_natDegree_eq_zero he
    have hz:q.coeff 0=0:=by
      apply MvPolynomial.funext
      intro y
      obtain ⟨t,ht⟩:=hs y
      rw [MvPolynomial.eval_eq_eval_mv_eval',show MvPolynomial.finSuccEquiv ℂ k p=q from rfl,heq,Polynomial.map_C,Polynomial.eval_C] at ht
      rwa [map_zero]
    exact hq.ne_zero (by rw [heq,hz,Polynomial.C_0])
  obtain ⟨G,hG,hGS⟩:=actual_generic_squarefree_univariate q hq hd
  refine ⟨G,hG,fun y hy t ht=>?_⟩
  have hroot:Polynomial.eval t (q.map (MvPolynomial.eval y))=0:=by
    rw [←MvPolynomial.eval_eq_eval_mv_eval']
    exact ht
  rw [MvPolynomial.eval_eq_eval_mv_eval',finSuccEquiv_pderiv_zero,←Polynomial.derivative_map]
  have hsep:=hGS y hy
  obtain ⟨u,v,huv⟩:=(Polynomial.separable_def _).mp hsep
  intro hz
  change Polynomial.eval t (Polynomial.derivative (q.map (MvPolynomial.eval y)))=0 at hz
  have H:=congrArg (Polynomial.eval t) huv
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,hroot,zero_mul,hz,mul_zero,add_zero] at H
  exact (zero_ne_one : (0:ℂ)≠1) H

theorem actual_regular_real_normalization {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞)):
    ∃ (M:Fin k → RealCoords n) (y:RealCoords k) (p:Fin n → CoordRing (k+1)),
      (∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
        complexMatrixProjection M x=0 → x=0) ∧
      (V∩(complexMatrixProjection M)⁻¹'{realEmbed y}).Finite ∧
      (∀ x∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) (p j)=0) ∧
      (∀ x∈V,complexMatrixProjection M x=realEmbed y → ∀ j:Fin n,
        MvPolynomial.eval (Fin.cons (x j) (realEmbed y)) (MvPolynomial.pderiv 0 (p j))≠0) := by
  let S:Set (Fin k → RealCoords n):={M|∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0}
  obtain ⟨M0,hM0,hcenter0⟩:=actual_projective_centers_dense n k hV hd univ isOpen_univ ⟨0,mem_univ _⟩
  obtain ⟨M,hM,g,hgi,hgint,hg⟩:=actual_normalization_dense n k hV hd S (actual_projective_center_open V) ⟨M0,hcenter0⟩
  have hsurj:complexMatrixProjection M '' V=univ:=linearNormalization_surjective hV.1 g M hg hgint hgi
  let a (j:Fin n):RealCoords n:=fun i=>if i=j then 1 else 0
  have ha:∀ j:Fin n,∀ x:ComplexCoords n,complexMatrixProjection (Fin.cons (a j) M) x=
      Fin.cons (x j) (complexMatrixProjection M x):=by
    intro j x
    funext i
    cases i using Fin.cases with
    | zero=>
      change (∑ l:Fin n,((a j l:ℝ):ℂ)*x l)=x j
      rw [Finset.sum_eq_single j]
      · simp [a]
      · intro l _ hne; simp [a,hne]
      · simp
    | succ j=>rfl
  have hP:∀ j:Fin n,∃ p:CoordRing (k+1), Prime p ∧
      (∀ x∈V,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) p=0) ∧
      ∀ y:ComplexCoords k,∃ t:ℂ,MvPolynomial.eval (Fin.cons t y) p=0:=by
    intro j
    obtain ⟨p,hp,himage⟩:=integral_extension_image_hypersurface hV hd g M hg hgint (a j)
    have hx:∀ x∈V,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) p=0:=by
      intro x hx
      rw [←ha j x]
      change complexMatrixProjection (Fin.cons (a j) M) x∈{z|MvPolynomial.eval z p=0}
      rw [←himage]
      exact ⟨x,hx,rfl⟩
    refine ⟨p,hp,hx,fun y=>?_⟩
    obtain ⟨x,hxV,hxy⟩:y∈complexMatrixProjection M '' V:=hsurj.symm ▸ mem_univ _
    exact ⟨x j,hxy ▸ hx x hxV⟩
  choose p hp hval honto using hP
  choose G hG hreg using fun j=>actual_prime_coordinate_hypersurface_regular (hp j) (honto j)
  let H:=∏ j:Fin n,G j
  have hH:H≠0:=Finset.prod_ne_zero_iff.mpr (fun j _=>hG j)
  obtain ⟨y,hy⟩:∃ y:RealCoords k,MvPolynomial.eval (realEmbed y) H≠0:=by
    by_cases he:∃ y:RealCoords k,MvPolynomial.eval (realEmbed y) H≠0
    · exact he
    · push_neg at he
      exact (hH (complexPoly_eq_zero_of_real_eval _ he)).elim
  refine ⟨M,y,p,hM,linearNormalization_finite_fibers g M hg hgint _,(fun x hx j=>hval j x hx),?_⟩
  intro x hx hxy j
  have hGj:MvPolynomial.eval (realEmbed y) (G j)≠0:=by
    unfold H at hy
    rw [map_prod] at hy
    exact Finset.prod_ne_zero_iff.mp hy j (Finset.mem_univ j)
  exact hreg j (realEmbed y) hGj (x j) (hxy ▸ hval j x hx)

/-- A continuous multivariate divided-difference ledger, with diagonal
values the actual partial derivatives. -/
theorem actual_polynomial_slopes {n:ℕ} (p:CoordRing n):
    ∃ L:Fin n → ComplexCoords n×ComplexCoords n → ℂ,
      (∀ j,Continuous (L j)) ∧
      (∀ x y:ComplexCoords n,MvPolynomial.eval x p-MvPolynomial.eval y p=
        ∑ j:Fin n,L j (x,y)*(x j-y j)) ∧
      (∀ j x,L j (x,x)=MvPolynomial.eval x (MvPolynomial.pderiv j p)) := by
  induction p using MvPolynomial.induction_on with
  | C c=>
    refine ⟨fun _ _=>0,fun _=>continuous_const,fun _ _=>by simp,fun _ _=>by simp [MvPolynomial.pderiv_C]⟩
  | add p q ihp ihq=>
    obtain ⟨A,hA,hAp,hAd⟩:=ihp
    obtain ⟨B,hB,hBq,hBd⟩:=ihq
    refine ⟨fun j z=>A j z+B j z,fun j=>(hA j).add (hB j),?_ ,?_⟩
    · intro x y
      rw [map_add,map_add]
      simp_rw [add_mul,Finset.sum_add_distrib,←hAp,←hBq]
      ring
    · intro j x
      simp [map_add,hAd,hBd]
  | mul_X p i ih=>
    obtain ⟨A,hA,hAp,hAd⟩:=ih
    let L:=fun j:Fin n=>fun z:ComplexCoords n×ComplexCoords n=>
      A j z*z.1 i+(if j=i then MvPolynomial.eval z.2 p else 0)
    refine ⟨L,?_ ,?_ ,?_⟩
    · intro j
      apply Continuous.add ((hA j).mul ((continuous_apply i).comp continuous_fst))
      by_cases he:j=i
      · simpa [he] using (MvPolynomial.continuous_eval p).comp continuous_snd
      · simpa [he] using (continuous_const:Continuous (fun _:ComplexCoords n×ComplexCoords n=> (0:ℂ)))
    · intro x y
      simp only [map_mul,MvPolynomial.eval_X,L,add_mul,Finset.sum_add_distrib]
      have h1:(∑ j:Fin n,A j (x,y)*x i*(x j-y j))=(∑ j:Fin n,A j (x,y)*(x j-y j))*x i:=by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        ring
      have h2:(∑ j:Fin n,(if j=i then MvPolynomial.eval y p else 0)*(x j-y j))=
          MvPolynomial.eval y p*(x i-y i):=by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      rw [h1,h2,←hAp]
      ring
    · intro j x
      simp only [L,hAd,MvPolynomial.pderiv_mul,map_add,map_mul,MvPolynomial.eval_X]
      by_cases he:j=i
      · subst j; simp [MvPolynomial.pderiv_X_self]
      · simp [he,MvPolynomial.pderiv_X_of_ne (Ne.symm he)]

theorem continuous_complex_linear {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k):
    Continuous π := LinearMap.continuous_of_finiteDimensional π

theorem continuous_cons_complex {n:ℕ}:
    Continuous (fun p:ℂ×ComplexCoords n=>(Fin.cons p.1 p.2:ComplexCoords (n+1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero=>exact continuous_fst
  | succ j=>exact (continuous_apply j).comp continuous_snd

/-- The genuine limiting secant direction at a regular fiber cannot
be a nonzero kernel direction of the fixed finite normalization. -/
theorem actual_regular_projection_no_kernel_secant {n k:ℕ} {V:Set (ComplexCoords n)}
    (M:Fin k → RealCoords n) (p:Fin n → CoordRing (k+1))
    (hp:∀ x∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (x j) (complexMatrixProjection M x)) (p j)=0)
    (x0:ComplexCoords n)
    (hreg:∀ j:Fin n,MvPolynomial.eval (Fin.cons (x0 j) (complexMatrixProjection M x0)) (MvPolynomial.pderiv 0 (p j))≠0)
    (x y:ℕ → ComplexCoords n) (hx:∀ l,x l∈V) (hy:∀ l,y l∈V)
    (hxlim:Tendsto x atTop (𝓝 x0)) (hylim:Tendsto y atTop (𝓝 x0))
    (t:ℕ → ℂ) (u:ComplexCoords n)
    (hu:Tendsto (fun l=>t l • (x l-y l)) atTop (𝓝 u))
    (hkernel:complexMatrixProjection M u=0):u=0 := by
  funext j
  obtain ⟨L,hL,hDiff,hDiag⟩:=actual_polynomial_slopes (p j)
  let X (l:ℕ):ComplexCoords (k+1):=Fin.cons (x l j) (complexMatrixProjection M (x l))
  let Y (l:ℕ):ComplexCoords (k+1):=Fin.cons (y l j) (complexMatrixProjection M (y l))
  let Z:ComplexCoords (k+1):=Fin.cons (x0 j) (complexMatrixProjection M x0)
  have hX:Tendsto X atTop (𝓝 Z):=continuous_cons_complex.continuousAt.tendsto.comp
    (((continuous_apply j).continuousAt.tendsto.comp hxlim).prodMk_nhds ((continuous_complex_linear _).continuousAt.tendsto.comp hxlim))
  have hY:Tendsto Y atTop (𝓝 Z):=continuous_cons_complex.continuousAt.tendsto.comp
    (((continuous_apply j).continuousAt.tendsto.comp hylim).prodMk_nhds ((continuous_complex_linear _).continuousAt.tendsto.comp hylim))
  have hU:Tendsto (fun l=>t l • (X l-Y l)) atTop (𝓝 (Fin.cons (u j) (0:ComplexCoords k))) := by
    have he:∀ l,t l • (X l-Y l)=Fin.cons (t l*(x l j-y l j))
        (complexMatrixProjection M (t l • (x l-y l))) := by
      intro l
      funext i
      cases i using Fin.cases with
      | zero=>rfl
      | succ h=>simp [X,Y,Pi.smul_apply,Pi.sub_apply,map_sub,map_smul]
    simp_rw [he]
    apply tendsto_pi_nhds.mpr
    intro i
    cases i using Fin.cases with
    | zero=>exact (continuous_apply j).continuousAt.tendsto.comp hu
    | succ h=>
      have H: Tendsto (fun l=>complexMatrixProjection M (t l • (x l-y l))) atTop (𝓝 (0:ComplexCoords k)):=by
        simpa only [hkernel] using (continuous_complex_linear (complexMatrixProjection M)).continuousAt.tendsto.comp hu
      exact (continuous_apply h).continuousAt.tendsto.comp H
  let A (l:ℕ):ℂ:=∑ i:Fin (k+1),L i (X l,Y l)*(t l • (X l-Y l)) i
  have hAz:∀ l,A l=0:=by
    intro l
    have hd:=hDiff (X l) (Y l)
    have hx0:=hp (x l) (hx l) j
    have hy0:=hp (y l) (hy l) j
    change MvPolynomial.eval (X l) (p j)=0 at hx0
    change MvPolynomial.eval (Y l) (p j)=0 at hy0
    rw [hx0,hy0,sub_self] at hd
    have he:A l=t l*(∑ i:Fin (k+1),L i (X l,Y l)*(X l i-Y l i)):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [A,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
      ring
    rw [he,←hd,mul_zero]
  have hlim:Tendsto A atTop (𝓝 (∑ i:Fin (k+1),L i (Z,Z)*(Fin.cons (u j) (0:ComplexCoords k):ComplexCoords (k+1)) i)) := by
    apply tendsto_finset_sum
    intro i _
    exact ((hL i).continuousAt.tendsto.comp (hX.prodMk_nhds hY)).mul
      ((continuous_apply i).continuousAt.tendsto.comp hU)
  have hlim0:Tendsto A atTop (𝓝 (0:ℂ)):=by
    have he:A=(fun _=>0):=funext hAz
    rw [he]
    exact tendsto_const_nhds
  have he:=tendsto_nhds_unique hlim hlim0
  rw [Fin.sum_univ_succ] at he
  simp only [Fin.cons_zero,Fin.cons_succ,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero] at he
  rw [hDiag] at he
  exact (mul_eq_zero.mp he).resolve_left (hreg j)

end
end R163.Actual
