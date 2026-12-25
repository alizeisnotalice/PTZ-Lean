import R163.ActualGenericFiber

/-! Low-degree set-theoretic equations from actual real-linear finite
normalization, separation of a specified point over its true finite fiber,
and the generic simple-root degree test on the hypersurface image. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_exact_linear_normalization {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(k:WithBot ℕ∞)) :
    ∃ (g : CoordRing k→ₐ[ℂ] (CoordRing n⧸vanishingIdeal V)) (M : Fin k→RealCoords n),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)) := by
  obtain ⟨s,hs,g,M,hgi,hgint,hM⟩ := exists_real_linear_integral_inj (vanishingIdeal V) hV.2.ne_top
  have H := actual_integral_injective_dimension g.toRingHom hgint hgi
  rw [actual_polynomial_krullDim] at H
  change complexDimension V=(s:WithBot ℕ∞) at H
  have he : k=s := by rw [hd] at H; exact_mod_cast H
  subst s
  exact ⟨g,M,hgi,hgint,hM⟩

theorem extraProjection_tail {n k : ℕ} (a : RealCoords n) (M : Fin k→RealCoords n) (x : ComplexCoords n) :
    Fin.tail (complexMatrixProjection (Fin.cons a M) x)=complexMatrixProjection M x := rfl

theorem actual_extra_image_degree {n k B : ℕ} {V : Set (ComplexCoords n)} (hV : IrredBudget k B V)
    (g : CoordRing k→ₐ[ℂ] (CoordRing n⧸vanishingIdeal V)) (M : Fin k→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (a : RealCoords n) {p : CoordRing (k+1)} (hp : Prime p)
    (himage : (complexMatrixProjection (Fin.cons a M)) '' V={z | MvPolynomial.eval z p=0}) :
    p.totalDegree≤B := by
  obtain ⟨L,y,hfin,hcard⟩ := actual_hypersurface_generic_fiber hp
  let π := complexMatrixProjection M
  let π' := complexMatrixProjection (Fin.cons a M)
  let S := {z | MvPolynomial.eval z p=0}∩L ⁻¹' {y}
  let R := V∩(L.comp π') ⁻¹' {y}
  have he : π' '' R=S := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨himage ▸ (show π' x∈π' '' V from ⟨x,hx.1,rfl⟩),hx.2⟩
    · intro hz
      obtain ⟨x,hx,hxz⟩ := himage.symm ▸ hz.1
      exact ⟨x,⟨hx,show L (π' x)=y from hxz ▸ hz.2⟩,hxz⟩
  have hR : R.Finite := by
    have hU : (⋃ z∈S,V∩π ⁻¹' {Fin.tail z}).Finite :=
      hfin.biUnion (fun z _=>linearNormalization_finite_fibers g M hg hi (Fin.tail z))
    apply hU.subset
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨π' x,mem_iUnion.mpr ⟨?_,hx.1,?_⟩⟩
    · exact he ▸ (show π' x∈π' '' R from ⟨x,hx,rfl⟩)
    · exact (extraProjection_tail a M x).symm
  have hB := hV.2.2.2 (L.comp π') y hR
  have H := Set.ncard_image_le (f:=π') hR
  rw [he,hcard] at H
  exact H.trans hB

/-- A real linear row separating an exterior point from every point of
the projected fiber. The polynomial product proof excludes all finitely
many bad rows at once. -/
theorem exists_real_row_separating_finite {n : ℕ} {T : Set (ComplexCoords n)}
    (hT : T.Finite) {x : ComplexCoords n} (hx : x∉T) :
    ∃ a : RealCoords n,∀ z∈T,
      (∑ j:Fin n,(a j:ℂ)*x j)≠∑ j:Fin n,(a j:ℂ)*z j := by
  classical
  let p (z : ComplexCoords n) : CoordRing n :=
    ∑ j:Fin n,MvPolynomial.C (x j-z j)*MvPolynomial.X j
  have hp (z : ComplexCoords n) (hz : z∈T) : p z≠0 := by
    have hne : x≠z := fun h=>hx (h ▸ hz)
    obtain ⟨i,hi⟩ : ∃ i : Fin n,x i≠z i := by
      by_contra h
      apply hne
      funext i
      by_contra! h'
      exact h ⟨i,h'⟩
    let y : ComplexCoords n := fun j=>if j=i then 1 else 0
    have hval : MvPolynomial.eval y (p z)=x i-z i := by
      simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,y]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hne; simp [hne]
      · simp
    intro h
    rw [h,map_zero] at hval
    exact hi (sub_eq_zero.mp hval.symm)
  let P := ∏ z∈hT.toFinset,p z
  have hP : P≠0 := Finset.prod_ne_zero_iff.mpr (fun z hz=>hp z (hT.mem_toFinset.mp hz))
  obtain ⟨a,ha⟩ : ∃ a : RealCoords n,MvPolynomial.eval (realEmbed a) P≠0 := by
    by_contra h
    apply hP
    apply complexPoly_eq_zero_of_real_eval
    intro a
    exact not_ne_iff.mp (fun hne=>h ⟨a,hne⟩)
  refine ⟨a,?_⟩
  intro z hz he
  have hval : MvPolynomial.eval (realEmbed a) (p z)=0 := by
    simp only [p,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X,realEmbed,sub_mul,
      Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    simpa [mul_comm] using he
  apply ha
  unfold P
  rw [map_prod]
  exact Finset.prod_eq_zero (hT.mem_toFinset.mpr hz) hval

def realLinearPullback {n s : ℕ} (M : Fin s→RealCoords n) (p : CoordRing s) : CoordRing n :=
  MvPolynomial.aeval (fun i=>realLinearForm (M i)) p

theorem realLinearPullback_eval {n s : ℕ} (M : Fin s→RealCoords n) (p : CoordRing s) (x : ComplexCoords n) :
    MvPolynomial.eval x (realLinearPullback M p)=MvPolynomial.eval (complexMatrixProjection M x) p := by
  have H : (MvPolynomial.eval x).comp (MvPolynomial.aeval (fun i=>realLinearForm (M i))).toRingHom=
      MvPolynomial.eval (complexMatrixProjection M x) := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change MvPolynomial.eval x (MvPolynomial.aeval (fun i=>realLinearForm (M i)) (MvPolynomial.C z))=_
      simp
    · intro i
      change MvPolynomial.eval x (MvPolynomial.aeval (fun i=>realLinearForm (M i)) (MvPolynomial.X i))=_
      rw [MvPolynomial.aeval_X,realLinearForm_eval,MvPolynomial.eval_X]
      rfl
  exact congrArg (fun f : CoordRing s→+* ℂ=>f p) H

theorem realLinearForm_degree {n : ℕ} (a : RealCoords n) :
    (realLinearForm a).totalDegree≤1 := by
  unfold realLinearForm
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

theorem realLinearPullback_degree {n s : ℕ} (M : Fin s→RealCoords n) (p : CoordRing s) :
    (realLinearPullback M p).totalDegree≤p.totalDegree := by
  classical
  let F : CoordRing s →ₐ[ℂ] CoordRing n := MvPolynomial.aeval (fun i=>realLinearForm (M i))
  change (F p).totalDegree≤_
  have he : F p=∑ m∈p.support,F (MvPolynomial.monomial m (MvPolynomial.coeff m p)) := by
    rw [←map_sum,p.support_sum_monomial_coeff]
  rw [he]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [monomial_eq,Finsupp.prod_fintype]
  simp only [map_mul,map_prod,map_pow,F,MvPolynomial.aeval_X,MvPolynomial.aeval_C,algebraMap_eq]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  have hsum : ∑ i : Fin s,(realLinearForm (M i)^m i).totalDegree≤∑ i,m i := by
    apply Finset.sum_le_sum
    intro i hi
    exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (realLinearForm_degree (M i)))
  apply hsum.trans
  have he : m.sum (fun _ e=>e)=∑ i,m i := Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [←he]
  exact le_totalDegree hm
  exact fun _=>pow_zero _

theorem actual_lowDegree_separating {n k B : ℕ} {V : Set (ComplexCoords n)} (hV : IrredBudget k B V)
    {x : ComplexCoords n} (hx : x∉V) :
    ∃ p : CoordRing n,p.totalDegree≤B∧p∈vanishingIdeal V∧MvPolynomial.eval x p≠0 := by
  obtain ⟨g,M,hgi,hgint,hM⟩ := actual_exact_linear_normalization hV.1 hV.2.1
  let T := V∩(complexMatrixProjection M) ⁻¹' {complexMatrixProjection M x}
  have hTf : T.Finite := linearNormalization_finite_fibers g M hM hgint _
  have hxT : x∉T := fun h=>hx h.1
  obtain ⟨a,ha⟩ := exists_real_row_separating_finite hTf hxT
  let W : Fin (k+1)→RealCoords n := Fin.cons a M
  obtain ⟨p,hp,himage⟩ := integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgint a
  refine ⟨realLinearPullback W p,(realLinearPullback_degree W p).trans
    (actual_extra_image_degree hV g M hM hgint a hp himage),?_ ,?_⟩
  · intro y hy
    rw [realLinearPullback_eval]
    change complexMatrixProjection W y∈{z | MvPolynomial.eval z p=0}
    change complexMatrixProjection (Fin.cons a M) y∈{z | MvPolynomial.eval z p=0}
    rw [←himage]
    exact ⟨y,hy,rfl⟩
  · rw [realLinearPullback_eval]
    intro h
    have h' : complexMatrixProjection W x∈(complexMatrixProjection W) '' V := by
      change complexMatrixProjection (Fin.cons a M) x∈(complexMatrixProjection (Fin.cons a M)) '' V
      rw [himage]
      exact h
    obtain ⟨y,hy,he⟩ := h'
    have hyT : y∈T := ⟨hy,by
      have H := congrArg Fin.tail he
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    have H := congrFun he 0
    change (∑ j:Fin n,(a j:ℂ)*y j) = ∑ j:Fin n,(a j:ℂ)*x j at H
    exact ha y hyT H.symm

/-- All actual set-theoretic equations of degree at most B generate the
vanishing zero locus; Noetherian finite generation selects finitely many
of those low-degree equations. Thus the exact original bridge is proved. -/
theorem actual_lowDegreeEquationBridge (n : ℕ) : LowDegreeEquationBridge n := by
  classical
  intro k B V hV
  let S := {p : CoordRing n | p.totalDegree≤B∧p∈vanishingIdeal V}
  let I := Ideal.span S
  have hIV : I≤vanishingIdeal V := Ideal.span_le.mpr (fun p hp=>hp.2)
  have hzero : zeroLocus I=V := by
    apply le_antisymm
    · intro x hx
      by_contra hn
      obtain ⟨p,hp,hpV,hpx⟩ := actual_lowDegree_separating hV hn
      exact hpx (hx p (Ideal.subset_span (show p∈S from ⟨hp,hpV⟩)))
    · intro x hx p hp
      exact hIV hp x hx
  obtain ⟨A,hAf,hA⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (R:=CoordRing n) (M:=CoordRing n) I)
  have hA' : (hAf.toFinset : Set (CoordRing n))⊆Submodule.span (CoordRing n) S := by
    rw [hAf.coe_toFinset]
    change A⊆(I : Set (CoordRing n))
    rw [←hA]
    exact Submodule.subset_span
  obtain ⟨F,hFS,hAF⟩ := Submodule.subset_span_finite_of_subset_span hA'
  have hspan : Ideal.span (F:Set (CoordRing n))=I := by
    apply le_antisymm
    · exact Ideal.span_mono hFS
    · change I≤Submodule.span (CoordRing n) ↑F
      rw [←hA,Submodule.span_le]
      rw [←hAf.coe_toFinset]
      exact hAF
  let P : Fin F.card → CoordRing n := fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,P,?_,fun i=>(hFS (F.equivFin.symm i).2).1⟩
  rw [←hzero,←hspan,zeroLocus_span]
  ext x
  constructor
  · intro hx i
    exact hx (P i) (F.equivFin.symm i).2
  · intro hx p hp
    simpa [P] using hx (F.equivFin ⟨p,hp⟩)

end
end R163.Actual

namespace R163.Actual
structure RemainingGeometricCountBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  bezout : CurveBezout n
  partition : PolynomialPartitionBridge n C
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

noncomputable def RemainingGeometricCountBridges.completeGeometry {n : ℕ} (G : RemainingGeometricCountBridges n) :
    GeometryBridges n :=
  ⟨G.C,G.C_pos,G.bezout,actual_realProjectionBridge n,G.partition,
    actual_lowDegreeEquationBridge n,G.wall,G.components⟩
end R163.Actual
