import R163.ActualTuplePower

/-! Cardinality cannot increase in an isolated finite affine section of a
genuine complex irreducible variety. A pencil with distinct labeled witnesses
and actual Krull dimension replaces unformalized analytic persistence. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def affineComplexSection {n k:ℕ} (V:Set (ComplexCoords n)) (C:Fin k → ComplexCoords (n+1)):
    Set (ComplexCoords n):={x∈V|∀ i:Fin k,C i 0+∑ j:Fin n,C i j.succ*x j=0}

theorem affineComplexSection_embedding {n k:ℕ} (V:Set (ComplexCoords n)) (C:Fin k → ComplexCoords (n+1)):
    (fun x:ComplexCoords n=>Fin.cons (1:ℂ) x) '' affineComplexSection V C ⊆ projectiveSection V C := by
  rintro z ⟨x,hx,rfl⟩
  refine ⟨affine_embedding_projectiveClosure hx.1,?_⟩
  intro i
  rw [Fin.sum_univ_succ]
  simpa only [Fin.cons_zero,Fin.cons_succ,mul_one] using hx.2 i

def sectionPencil {n k:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (t:ℂ):Fin k → ComplexCoords (n+1):=
  fun i j=>C0 i j+t*(C1 i j-C0 i j)

@[simp] theorem sectionPencil_zero {n k:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)):
    sectionPencil C0 C1 0=C0:=by funext i j;simp [sectionPencil]
@[simp] theorem sectionPencil_one {n k:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)):
    sectionPencil C0 C1 1=C1:=by funext i j;simp [sectionPencil]

def pencilTime {n r:ℕ} (z:ComplexCoords (tupleAmbient n r+1)):ℂ:=
  blockRight (m:=1) z 0

def pencilTimeVar (n r:ℕ):Fin (tupleAmbient n r+1):=Fin.natAdd (tupleAmbient n r) 0

def pencilPointCoord {n r:ℕ} (z:ComplexCoords (tupleAmbient n r+1)) (i:Fin r):ComplexCoords n:=
  tupleCoord (blockLeft (m:=1) z) i

def pencilPointVar (n r:ℕ) (i:Fin r) (j:Fin n):Fin (tupleAmbient n r+1):=
  Fin.castAdd 1 (tupleVar n r i j)

def pencilEntry {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin k) (j:Fin (n+1)):
    CoordRing (tupleAmbient n r+1):=
  MvPolynomial.C (C0 i j)+MvPolynomial.X (pencilTimeVar n r)*MvPolynomial.C (C1 i j-C0 i j)

theorem pencilEntry_eval {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin k) (j:Fin (n+1))
    (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilEntry (r:=r) C0 C1 i j)=sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z) i j := by
  simp [pencilEntry,pencilTimeVar,sectionPencil,pencilTime,blockRight]

def pencilEquation {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin r) (j:Fin k):
    CoordRing (tupleAmbient n r+1):=
  pencilEntry C0 C1 j 0+∑ l:Fin n,pencilEntry C0 C1 j l.succ * MvPolynomial.X (pencilPointVar n r i l)

theorem pencilEquation_eval {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1)) (i:Fin r) (j:Fin k)
    (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilEquation C0 C1 i j)=
      sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z) j 0+
        ∑ l:Fin n,sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z) j l.succ*pencilPointCoord z i l := by
  simp only [pencilEquation,map_add,map_sum,map_mul,pencilEntry_eval,MvPolynomial.eval_X]
  rfl

def pencilRowPoly {n r:ℕ} (a:RealCoords n) (i:Fin r):CoordRing (tupleAmbient n r+1):=
  ∑ j:Fin n,MvPolynomial.C (a j:ℂ)*MvPolynomial.X (pencilPointVar n r i j)

theorem pencilRowPoly_eval {n r:ℕ} (a:RealCoords n) (i:Fin r) (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilRowPoly a i)=∑ j:Fin n,(a j:ℂ)*pencilPointCoord z i j := by
  simp only [pencilRowPoly,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  rfl

def pencilDistinctPoly {n r:ℕ} (a:RealCoords n):CoordRing (tupleAmbient n r+1):=
  ∏ i:Fin r,∏ j:Fin r,if i=j then 1 else pencilRowPoly a i-pencilRowPoly a j

theorem pencilDistinctPoly_eval {n r:ℕ} (a:RealCoords n) (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilDistinctPoly (r:=r) a)=
      ∏ i:Fin r,∏ j:Fin r,if i=j then 1 else
        (∑ l:Fin n,(a l:ℂ)*pencilPointCoord z i l)-(∑ l:Fin n,(a l:ℂ)*pencilPointCoord z j l) := by
  simp only [pencilDistinctPoly,map_prod]
  apply Finset.prod_congr rfl
  intro i hi
  apply Finset.prod_congr rfl
  intro j hj
  by_cases he:i=j <;> simp [he,pencilRowPoly_eval]

theorem irred_finite_polynomial_image_constant {n:ℕ} {W:Set (ComplexCoords n)}
    (hW:IsIrreducibleAlgebraic W) (P:CoordRing n)
    (hfin:((fun x=>MvPolynomial.eval x P) '' W).Finite):
    ∃ a:ℂ,∀ x∈W,MvPolynomial.eval x P=a := by
  let F:=hfin.toFinset
  have hprod:(∏ a∈F,(P-MvPolynomial.C a))∈vanishingIdeal W:=by
    intro x hx
    rw [map_prod]
    have hm:MvPolynomial.eval x P∈F:=hfin.mem_toFinset.mpr ⟨x,hx,rfl⟩
    exact Finset.prod_eq_zero hm (by simp)
  haveI:(vanishingIdeal W).IsPrime:=hW.2
  obtain ⟨a,ha,haI⟩:=Ideal.IsPrime.prod_mem_iff.mp hprod
  refine ⟨a,fun x hx=>?_⟩
  have H:=haI x hx
  simpa [sub_eq_zero] using H

theorem pencilTime_infinite {n r e:ℕ} {W:Set (ComplexCoords (tupleAmbient n r+1))}
    (hW:IsIrreducibleAlgebraic W) (he:complexDimension W=(e:WithBot ℕ∞)) (hepos:0<e)
    (x0:ComplexCoords (tupleAmbient n r+1)) (hx0:x0∈W) (ht0:pencilTime (n:=n) (r:=r) x0=0)
    (hfinite: (W∩{z|pencilTime (n:=n) (r:=r) z=0}).Finite):
    ((pencilTime (n:=n) (r:=r)) '' W).Infinite := by
  intro hfin
  obtain ⟨a,ha⟩:=irred_finite_polynomial_image_constant hW (MvPolynomial.X (pencilTimeVar n r))
    (show ((fun z=>MvPolynomial.eval z (MvPolynomial.X (pencilTimeVar n r))) '' W).Finite from by
      simpa only [MvPolynomial.eval_X,pencilTime,pencilTimeVar,blockRight] using hfin)
  have htval:MvPolynomial.eval x0 (MvPolynomial.X (pencilTimeVar n r))=0:=by
    simpa only [MvPolynomial.eval_X,pencilTime,pencilTimeVar,blockRight] using ht0
  have ha0:a=0:=(ha x0 hx0).symm.trans htval
  have hsub:W⊆W∩{z|pencilTime (n:=n) (r:=r) z=0}:=by
    intro z hz
    exact ⟨hz,by simpa [pencilTime,pencilTimeVar,blockRight,ha0] using ha z hz⟩
  exact (Nat.ne_of_gt hepos) (actual_irred_finite_dimension_zero hW he (hfinite.subset hsub))

def pencilGoodPoly {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1))
    (H:CoordRing (k*(n+1))):CoordRing (tupleAmbient n r+1):=
  MvPolynomial.aeval (fun u=>pencilEntry (r:=r) C0 C1 (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2) H

theorem pencilGoodPoly_eval {n k r:ℕ} (C0 C1:Fin k → ComplexCoords (n+1))
    (H:CoordRing (k*(n+1))) (z:ComplexCoords (tupleAmbient n r+1)):
    MvPolynomial.eval z (pencilGoodPoly C0 C1 H)=
      MvPolynomial.eval (sectionParameters (sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z))) H := by
  have he:(MvPolynomial.aeval z).comp
      (MvPolynomial.aeval (fun u:Fin (k*(n+1))=>pencilEntry (r:=r) C0 C1 (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2))
      =MvPolynomial.aeval (sectionParameters (sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z))) := by
    apply MvPolynomial.algHom_ext
    intro u
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact pencilEntry_eval _ _ _ _ _
  exact congrArg (fun f:CoordRing (k*(n+1)) →ₐ[ℂ] ℂ=>f H) he

theorem pencilGoodPoly_not_vanishing {n k r:ℕ} {W:Set (ComplexCoords (tupleAmbient n r+1))}
    (C0 C1:Fin k → ComplexCoords (n+1)) (H:CoordRing (k*(n+1)))
    (h1:MvPolynomial.eval (sectionParameters C1) H≠0)
    (hInfinite:((pencilTime (n:=n) (r:=r)) '' W).Infinite):
    pencilGoodPoly (r:=r) C0 C1 H∉vanishingIdeal W := by
  let p:=linePoly (sectionParameters C0) (sectionParameters C1-sectionParameters C0) H
  have he:∀ t:ℂ,p.eval t=MvPolynomial.eval (sectionParameters (sectionPencil C0 C1 t)) H:=by
    intro t
    rw [show p=linePoly (sectionParameters C0) (sectionParameters C1-sectionParameters C0) H from rfl,linePoly_eval]
    rfl
  have hp:p≠0:=by
    intro hz
    have H0:=he 1
    rw [hz,Polynomial.eval_zero,sectionPencil_one] at H0
    exact h1 H0.symm
  intro hvan
  apply hInfinite
  apply (Polynomial.finite_setOf_isRoot hp).subset
  rintro t ⟨z,hz,rfl⟩
  change p.eval _=0
  rw [he,←pencilGoodPoly_eval]
  exact hvan z hz

theorem actual_special_affine_section_le {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hB:ProjectiveDegreeLE V k B)
    (C0:Fin k → ComplexCoords (n+1)) (hfinite:(affineComplexSection V C0).Finite):
    (affineComplexSection V C0).ncard≤B := by
  have hNo:=finite_ncard_le_iff_no_many (affineComplexSection V C0) B
  suffices h:¬∃ f:Fin (B+1) → ComplexCoords n,(∀ i,f i∈affineComplexSection V C0)∧Function.Injective f from
    (hNo.mpr h).2
  rintro ⟨w,hw,hwi⟩
  let r:=B+1
  let A:=tupleAmbient n r
  obtain ⟨H,hH,hgate⟩:=hB
  obtain ⟨M,y,hgen⟩:=real_generic_section_exists hH
  let C1:=affineSectionParameters M (realEmbed y)
  let Vt:=actualProduct (tuplePower V r) (univ:Set (ComplexCoords 1))
  have hV1:IsIrreducibleAlgebraic (univ:Set (ComplexCoords 1)):=by
    have hu:=actual_vanishingIdeal_univ 1
    exact ⟨by unfold IsAlgebraic; rw [hu,zeroLocus_bot];rfl,hu.symm ▸ Ideal.bot_prime⟩
  have hd1:complexDimension (univ:Set (ComplexCoords 1))=(1:WithBot ℕ∞):=by
    unfold complexDimension
    rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
    rfl
  have hVtp:=tuplePower_irred_dim hV hd r
  have hVt:IsIrreducibleAlgebraic Vt:=actual_product_irreducible hVtp.1 hV1
  have hdt:complexDimension Vt=((r*k+1:ℕ):WithBot ℕ∞):=actual_product_dimension hVtp.1 hV1 hVtp.2 hd1
  let z0:ComplexCoords (A+1):=blockPack (tuplePack r w) (0:ComplexCoords 1)
  have hz0: z0∈Vt:=by
    change blockLeft z0∈tuplePower V r∧blockRight z0∈univ
    refine ⟨?_,mem_univ _⟩
    rw [show blockLeft z0=tuplePack r w from blockLeft_pack _ _,tuplePower_membership,tupleCoord_pack]
    exact fun i=>(hw i).1
  have htime0:pencilTime (n:=n) (r:=r) z0=0:=by simp [z0,pencilTime]
  have hpoint0:∀ i:Fin r,pencilPointCoord z0 i=w i:=by
    intro i
    unfold pencilPointCoord z0
    rw [blockLeft_pack,tupleCoord_pack]
  let P (l:Fin (r*k)):CoordRing (A+1):=pencilEquation C0 C1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2
  let L:=List.ofFn P
  have hL:∀ F∈L,MvPolynomial.eval z0 F=0:=by
    intro F hF
    obtain ⟨l,hl⟩:=List.mem_ofFn.mp hF
    rw [←hl]
    change MvPolynomial.eval z0 (pencilEquation (r:=r) C0 C1 (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)=0
    rw [pencilEquation_eval,htime0,sectionPencil_zero,hpoint0]
    exact (hw (finProdFinEquiv.symm l).1).2 (finProdFinEquiv.symm l).2
  obtain ⟨W,e,hW,hzW,hWV,hWL,he,hle⟩:=actual_finite_cuts_point_dimension_lower hVt hdt L hz0 hL
  have hepos:0<e:=by
    simp only [L,List.length_ofFn] at hle
    omega
  have hWpoints:∀ z∈W,∀ i:Fin r,pencilPointCoord z i∈affineComplexSection V (sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z)):=by
    intro z hz i
    refine ⟨(tuplePower_membership V r (blockLeft (m:=1) z)).mp (hWV hz).1 i,?_⟩
    intro j
    have h:=hWL z hz (P (finProdFinEquiv (i,j))) (List.mem_ofFn.mpr ⟨_,rfl⟩)
    simpa only [P,Equiv.symm_apply_apply,pencilEquation_eval] using h
  have hZeroFinite:(W∩{z|pencilTime (n:=n) (r:=r) z=0}).Finite:=by
    let S:=affineComplexSection V C0
    have hS: (tuplePower S r).Finite:=tuplePower_finite hfinite r
    apply ((hS.prod (finite_singleton (0:ComplexCoords 1))).image
      (fun p:ComplexCoords A×ComplexCoords 1=>blockPack p.1 p.2)).subset
    rintro z ⟨hz,ht⟩
    refine ⟨(blockLeft z,blockRight z),⟨?_,?_⟩,blockPack_parts z⟩
    · rw [tuplePower_membership]
      intro i
      have hm:=hWpoints z hz i
      change pencilTime (n:=n) (r:=r) z=0 at ht
      rw [ht,sectionPencil_zero] at hm
      exact hm
    · show blockRight z=0
      funext j
      have hj:j=0:=Subsingleton.elim _ _
      subst j
      exact ht
  have hInf:=pencilTime_infinite hW he hepos z0 hzW htime0 hZeroFinite
  obtain ⟨a,ha⟩:=real_row_injective_on_finite (Set.finite_range w)
  let D:=pencilDistinctPoly (r:=r) a
  have hD:D∉vanishingIdeal W:=by
    intro hvan
    have hzero:=hvan z0 hzW
    apply (show MvPolynomial.eval z0 D≠0 from by
      unfold D
      rw [pencilDistinctPoly_eval]
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      apply Finset.prod_ne_zero_iff.mpr
      intro j hj
      by_cases he:i=j
      · simp [he]
      · simp only [he,ite_false,hpoint0]
        exact sub_ne_zero.mpr (fun H=>he (hwi (ha (mem_range_self i) (mem_range_self j) H)))) hzero
  let Q:=pencilGoodPoly (r:=r) C0 C1 H
  have hQ:Q∉vanishingIdeal W:=pencilGoodPoly_not_vanishing C0 C1 H hgen hInf
  have hDQ:D*Q∉vanishingIdeal W:=fun H=> (hW.2.mem_or_mem H).elim hD hQ
  change ¬∀ z∈W,MvPolynomial.eval z (D*Q)=0 at hDQ
  push_neg at hDQ
  obtain ⟨z,hz,hneq⟩:=hDQ
  rw [map_mul] at hneq
  have hdneq:=left_ne_zero_of_mul hneq
  have hqneq:=right_ne_zero_of_mul hneq
  let C:=sectionPencil C0 C1 (pencilTime (n:=n) (r:=r) z)
  have hgood:MvPolynomial.eval (sectionParameters C) H≠0:=by
    rw [←pencilGoodPoly_eval]
    exact hqneq
  have hinj:Function.Injective (pencilPointCoord (n:=n) (r:=r) z):=by
    intro i j he
    by_cases hij:i=j
    · exact hij
    exfalso
    unfold D at hdneq
    rw [pencilDistinctPoly_eval] at hdneq
    have hpri:=Finset.prod_ne_zero_iff.mp hdneq i (Finset.mem_univ i)
    have hprj:=Finset.prod_ne_zero_iff.mp hpri j (Finset.mem_univ j)
    exact hprj (by simp [hij,he])
  obtain ⟨hS,hSc⟩:=hgate C hgood
  have hEmbedding:=affineComplexSection_embedding V C
  let f:Fin r → ComplexCoords (n+1):=fun i=>Fin.cons (1:ℂ) (pencilPointCoord z i)
  have hfi:Function.Injective f:=(affine_projective_embedding_inj n).comp hinj
  exact (finite_ncard_le_iff_no_many (projectiveSection V C) B).mp ⟨hS,hSc⟩
    ⟨f,fun i=>hEmbedding ⟨pencilPointCoord z i,hWpoints z hz i,rfl⟩,hfi⟩

end
end R163.Actual
