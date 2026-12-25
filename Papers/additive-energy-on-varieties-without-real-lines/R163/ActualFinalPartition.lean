import R163.ActualWallBudgetCoarse
import R163.ActualPolyInduction
import R163.ActualPairPartition
import R163.ActualBorsukTransfer
import R163.ActualComplementComponents

namespace R163.Actual
open Set MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

/-- All crossing assumptions reduced to a single genuine real hypersurface
label-pair cardinal estimate, no Barone–Basu general component theorem. -/
def RealHypersurfaceCrossing : Prop :=
    ∀ (n:ℕ) (F q:MvPolynomial (Fin (n+1)) ℝ),F≠0→∀ (v:RealCoords (n+1)) (D:ℕ),1≤D→q.totalDegree≤D→
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard≤(2*F.totalDegree)*(33*F.totalDegree^2*D)^n

def crossingPower (n:ℕ):ℕ:=2^n*(2*n+1)

def crossingConstant (n:ℕ):ℝ:=(4*132^n:ℕ)

def finalPartitionConstant (n:ℕ):ℝ:=max (partitionConstant n) (crossingConstant n)

theorem finalPartitionConstant_pos (n:ℕ):0<finalPartitionConstant n:=(partitionConstant_pos n).trans_le (le_max_left _ _)

theorem actual_irred_dimension_le_ambient {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞)):k≤n := by
  have h:=actual_dimension_mono (show V⊆univ from subset_univ _)
  rw [hd] at h
  change (k:WithBot ℕ∞)≤ringKrullDim (CoordRing n⧸vanishingIdeal (univ:Set (ComplexCoords n))) at h
  rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim] at h
  exact_mod_cast h

theorem crossing_numeric_bound {n k B D E:ℕ} (hk:k≤n) (hB:1≤B) (hE:E≤2*B^(2^n)) :
    (2*E)*(33*E^2*D)^k≤(4*132^n)*B^(crossingPower n)*D^k := by
  let H:ℕ:=2^n
  have h0:B^H≥1:=Nat.one_le_pow _ _ (by omega)
  have h1:E≤2*B^H:=hE
  calc
    _≤(2*(2*B^H))*(33*(2*B^H)^2*D)^k := by gcongr
    _=4*132^k*B^(H*(2*k+1))*D^k := by
      rw [show 33*(2*B^H)^2*D=132*((B^H)^2)*D by ring,
        mul_pow,mul_pow,←pow_mul,←pow_mul, mul_add,pow_add]
      ring
    _≤(4*132^n)*B^(H*(2*n+1))*D^k := by
      have hkk: H*(2*k+1)≤H*(2*n+1):=Nat.mul_le_mul_left _ (by omega)
      gcongr <;> norm_num <;> assumption
    _=_:=rfl

theorem actual_common_irred_projection {n k B:ℕ} {V:Set (ComplexCoords n)} (hV:IrredBudget k B V) :
    ∃ (M:Fin k→RealCoords n)
      (g:CoordRing k→ₐ[ℂ](CoordRing n⧸vanishingIdeal V)),
      Function.Injective g ∧ g.IsIntegral ∧
      (∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) ∧
      (∀ y,(V∩(complexMatrixProjection M)⁻¹' {y}).Finite ∧
        (V∩(complexMatrixProjection M)⁻¹' {y}).ncard≤B) ∧
      (∀ (m:ℕ) (Q:Fin m → CoordRing n),(∀ i,(Q i).totalDegree≤B)→systemZeros Q⊆V→
        ∃ (s:ℕ) (R:Fin s → CoordRing k),(complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
          ∀ i,(R i).totalDegree≤B^(2^n)) := by
  obtain ⟨m,P,hPV,hP⟩:=actual_lowDegreeEquationBridge n _ _ _ hV
  have hPVe:systemZeros P=V:=hPV.symm
  have hcover:PureSystemCover (d:=k) P (fun _ : Fin 1=>V):=⟨by rw [hPVe,Set.iUnion_const],fun _=>⟨hV.1,hV.2.1⟩⟩
  have hkn:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  obtain ⟨M,hM,hfib,hQ⟩:=common_pure_normalization n k m 1 B hkn (by decide) hV.2.2.1 P hP _ hcover
  obtain ⟨g,hgi,hgin,hg⟩:=hM 0
  refine ⟨M,g,hgi,hgin,hg,?_,?_⟩
  · intro y
    have hf: (V∩(complexMatrixProjection M)⁻¹' {y}).Finite:=by rw [←hPVe];exact (hfib y).1
    exact ⟨hf,hV.2.2.2 _ y hf⟩
  · intro m Q hQd hsub
    exact hQ m Q hQd (hPVe.symm ▸ hsub)

theorem actual_projected_intersection_equation {n k B:ℕ} {V:Set (ComplexCoords n)} (hV:IrredBudget k B V)
    (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V))
    (M:Fin k→RealCoords n)
    (hMQ:∀ (m:ℕ) (Q:Fin m → CoordRing n),(∀ i,(Q i).totalDegree≤B)→systemZeros Q⊆V→
        ∃ (s:ℕ) (R:Fin s → CoordRing k),(complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
          ∀ i,(R i).totalDegree≤B^(2^n))
    (t:RealCoords n) (ht:t≠0) :
    ∃ F:MvPolynomial (Fin k) ℝ,F≠0 ∧ F.totalDegree≤2*B^(2^n) ∧
      {x|MvPolynomial.eval x F=0}=realPart ((complexMatrixProjection M) '' (V∩translated V (realEmbed t))) := by
  obtain ⟨m,P,hPV,hP⟩:=actual_lowDegreeEquationBridge n _ _ _ hV
  let Q:Fin (m+m) → CoordRing n:=Fin.addCases P (fun i=>translatePoly (realEmbed t) (P i))
  have hQ:∀ i,(Q i).totalDegree≤B:=by
    intro i
    refine Fin.addCases (fun j=>by simpa [Q] using hP j) (fun j=>?_) i
    simpa only [Q,Fin.addCases_right] using (translatePoly_degree _ _).trans (hP j)
  have he:systemZeros Q=V∩translated V (realEmbed t):=by
    ext x
    change (∀ i,MvPolynomial.eval x (Q i)=0)↔(x∈V∧x-realEmbed t∈V)
    rw [hPV]
    constructor
    · intro h
      exact ⟨fun i=>by simpa [Q] using h (Fin.castAdd m i),fun i=>by simpa only [Q,Fin.addCases_right,translatePoly_eval] using h (Fin.natAdd m i)⟩
    · rintro ⟨h1,h2⟩ i
      refine Fin.addCases (fun j=>by simpa [Q] using h1 j) (fun j=>?_) i
      simpa only [Q,Fin.addCases_right,translatePoly_eval] using h2 j
  obtain ⟨s,R,hR,hRd⟩:=hMQ _ Q hQ (he.symm ▸ inter_subset_left)
  rw [he] at hR
  let F:=sumSquaresEquation R
  have hF:{x|MvPolynomial.eval x F=0}=realPart ((complexMatrixProjection M) '' (V∩translated V (realEmbed t))) := by
    ext x
    change MvPolynomial.eval x F=0↔realEmbed x∈((complexMatrixProjection M) '' (V∩translated V (realEmbed t)))
    rw [show F=sumSquaresEquation R from rfl,sumSquaresEquation_zero_iff,hR]
    rfl
  have hdim:=translated_inter_dimension_drop hV.1 hp hl ht
  rw [hV.2.1] at hdim
  obtain ⟨p,hpn,hpzero⟩:=actual_image_polynomial_of_dim_lt (inter_algebraic hV.1.1 (translated_algebraic hV.1.1 _)) (dim_lt_nat_of_add_one_le hdim) (complexMatrixProjection M)
  have hFn:F≠0:=by
    intro h0
    apply hpn
    apply complexPoly_eq_zero_of_real_eval
    intro x
    have hx:x∈{x|MvPolynomial.eval x F=0}:=by simp [h0]
    rw [hF] at hx
    obtain ⟨y,hy,hyx⟩:=hx
    rw [←hyx]
    exact hpzero y hy
  exact ⟨F,hFn,sumSquaresEquation_degree _ hRd,hF⟩

theorem actual_projected_cross_bound {n k B D:ℕ} (H:RealHypersurfaceCrossing)
    {V:Set (ComplexCoords n)} (hV:IrredBudget k B V)
    (hp:(realPart V).Nonempty) (hl:¬ContainsRealLine (realPart V)) (hk:2≤k) (hD:1≤D)
    (M:Fin k→RealCoords n)
    (hMQ:∀ (m:ℕ) (Q:Fin m → CoordRing n),(∀ i,(Q i).totalDegree≤B)→systemZeros Q⊆V→
        ∃ (s:ℕ) (R:Fin s → CoordRing k),(complexMatrixProjection M) '' systemZeros Q=systemZeros R ∧
          ∀ i,(R i).totalDegree≤B^(2^n))
    (q:MvPolynomial (Fin k) ℝ) (hq:q.totalDegree≤D) (t:RealCoords n) (ht:t≠0) :
    let S:=projectedCrossLabels ((realMatrixProjection M) '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (realMatrixProjection M t)
    S.Finite ∧ (S.ncard:ℝ)≤finalPartitionConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^(k-1) := by
  obtain ⟨j,rfl⟩:∃ j:ℕ,k=j+1:=⟨k-1,by omega⟩
  have hkn:j+1≤n:=actual_irred_dimension_le_ambient hV.1 hV.2.1
  obtain ⟨F,hFn,hFd,hF⟩:=actual_projected_intersection_equation hV hp hl M hMQ t ht
  let π:=realMatrixProjection M
  let S:=projectedCrossLabels (π '' (realPart V∩{x|x-t∈realPart V})) (polynomialComplement q) (π t)
  let T:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) (π t)
  have hST:S⊆T := by
    apply image_mono
    intro x hx
    refine ⟨⟨?_,hx.1.2⟩,hx.2⟩
    obtain ⟨y,hy,rfl⟩:=hx.1.1
    rw [hF]
    refine ⟨realEmbed y,⟨hy.1,?_⟩,matrixProjection_real_compatible M y⟩
    change realEmbed y-realEmbed t∈V
    rw [←realEmbed_sub]
    exact hy.2
  obtain ⟨hTf,hTc⟩:=H j F q hFn (π t) D hD hq
  have hnum:=crossing_numeric_bound (D:=D) (show j≤n by omega) hV.2.2.1 hFd
  refine ⟨hTf.subset hST,?_⟩
  have hcard: (S.ncard:ℝ)≤crossingConstant n*(B:ℝ)^(crossingPower n)*(D:ℝ)^j := by
    have hh: S.ncard≤(4*132^n)*B^(crossingPower n)*D^j:= (ncard_le_ncard hST hTf).trans (hTc.trans hnum)
    unfold crossingConstant
    exact_mod_cast hh
  calc _≤_ := hcard
    _≤_ := by simp only [Nat.add_sub_cancel];gcongr;exact le_max_right _ _

end
end R163.Actual
