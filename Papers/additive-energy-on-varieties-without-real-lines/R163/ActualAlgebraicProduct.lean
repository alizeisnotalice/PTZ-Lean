import R163.ActualArbitraryCutPurity

/-! Actual products of irreducible complex affine loci: algebraicity,
irreducibility and dimensional lower bound from surjective projections. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def blockLeft {n m:ℕ} (z:ComplexCoords (n+m)):ComplexCoords n:=fun i=>z (Fin.castAdd m i)
def blockRight {n m:ℕ} (z:ComplexCoords (n+m)):ComplexCoords m:=fun i=>z (Fin.natAdd n i)
def blockPack {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m):ComplexCoords (n+m):=
  Fin.addCases x y

@[simp] theorem blockLeft_pack {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m):
    blockLeft (blockPack x y)=x:=by funext i;simp [blockLeft,blockPack]
@[simp] theorem blockRight_pack {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m):
    blockRight (blockPack x y)=y:=by funext i;simp [blockRight,blockPack]
@[simp] theorem blockPack_parts {n m:ℕ} (z:ComplexCoords (n+m)):
    blockPack (blockLeft z) (blockRight z)=z:=by
  funext i
  cases i using Fin.addCases <;> simp [blockPack,blockLeft,blockRight]

def actualProduct {n m:ℕ} (V:Set (ComplexCoords n)) (W:Set (ComplexCoords m)):
    Set (ComplexCoords (n+m)) := {z|blockLeft z∈V∧blockRight z∈W}

theorem actual_product_algebraic {n m:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsAlgebraic V) (hW:IsAlgebraic W): IsAlgebraic (actualProduct V W) := by
  apply le_antisymm (zeroLocus_vanishingIdeal_le _)
  intro z hz
  refine ⟨?_,?_⟩
  · rw [hV]
    intro p hp
    have H : MvPolynomial.rename (Fin.castAdd m) p ∈ vanishingIdeal (actualProduct V W):=by
      intro w hw
      rw [MvPolynomial.eval_rename]
      exact hp _ hw.1
    have h:=hz _ H
    rw [MvPolynomial.eval_rename] at h
    exact h
  · rw [hW]
    intro p hp
    have H : MvPolynomial.rename (Fin.natAdd n) p ∈ vanishingIdeal (actualProduct V W):=by
      intro w hw
      rw [MvPolynomial.eval_rename]
      exact hp _ hw.2
    have h:=hz _ H
    rw [MvPolynomial.eval_rename] at h
    exact h

def fixLeftPoly {n m:ℕ} (x:ComplexCoords n) (p:CoordRing (n+m)):CoordRing m:=
  MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.C (x i)) (fun j=>MvPolynomial.X j)) p
def fixRightPoly {n m:ℕ} (y:ComplexCoords m) (p:CoordRing (n+m)):CoordRing n:=
  MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.X i) (fun j=>MvPolynomial.C (y j))) p

theorem fixLeftPoly_eval {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m) (p:CoordRing (n+m)):
    MvPolynomial.eval y (fixLeftPoly x p)=MvPolynomial.eval (blockPack x y) p:=by
  have h:(MvPolynomial.aeval y).comp
      (MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.C (x i)) (fun j=>MvPolynomial.X j))) =
      MvPolynomial.aeval (blockPack x y):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.addCases <;> simp [blockPack]
  exact congrArg (fun f:CoordRing (n+m)→ₐ[ℂ]ℂ=>f p) h

theorem fixRightPoly_eval {n m:ℕ} (x:ComplexCoords n) (y:ComplexCoords m) (p:CoordRing (n+m)):
    MvPolynomial.eval x (fixRightPoly y p)=MvPolynomial.eval (blockPack x y) p:=by
  have h:(MvPolynomial.aeval x).comp
      (MvPolynomial.aeval (Fin.addCases (fun i=>MvPolynomial.X i) (fun j=>MvPolynomial.C (y j)))) =
      MvPolynomial.aeval (blockPack x y):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.addCases <;> simp [blockPack]
  exact congrArg (fun f:CoordRing (n+m)→ₐ[ℂ]ℂ=>f p) h

theorem actual_product_irreducible {n m:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W):
    IsIrreducibleAlgebraic (actualProduct V W) := by
  refine ⟨actual_product_algebraic hV.1 hW.1,Ideal.isPrime_iff.mpr ⟨?_,?_⟩⟩
  · obtain ⟨x,hx⟩:=irred_nonempty_actual hV
    obtain ⟨y,hy⟩:=irred_nonempty_actual hW
    intro he
    have hz:blockPack x y∈actualProduct V W:=by change blockLeft _∈V∧blockRight _∈W;simpa only [blockLeft_pack,blockRight_pack] using And.intro hx hy
    have h1:(1:CoordRing (n+m))∈vanishingIdeal (actualProduct V W):=by rw [he];trivial
    exact (one_ne_zero : (1:ℂ)≠0) (by simpa using h1 _ hz)
  · intro f g hfg
    by_cases h1:f∈vanishingIdeal (actualProduct V W)
    · exact Or.inl h1
    by_cases h2:g∈vanishingIdeal (actualProduct V W)
    · exact Or.inr h2
    exfalso
    change ¬∀ z∈actualProduct V W,MvPolynomial.eval z f=0 at h1
    push_neg at h1
    obtain ⟨z,hz,hfz⟩:=h1
    change ¬∀ z∈actualProduct V W,MvPolynomial.eval z g=0 at h2
    push_neg at h2
    obtain ⟨w,hw,hgw⟩:=h2
    have Hfg:fixRightPoly (blockRight z) f * fixRightPoly (blockRight w) g∈vanishingIdeal V:=by
      intro x hx
      have H:fixLeftPoly x f * fixLeftPoly x g∈vanishingIdeal W:=by
        intro y hy
        rw [map_mul,fixLeftPoly_eval,fixLeftPoly_eval,←map_mul]
        exact hfg _ (by change blockLeft (blockPack x y)∈V∧blockRight (blockPack x y)∈W;simpa only [blockLeft_pack,blockRight_pack] using And.intro hx hy)
      rcases hW.2.mem_or_mem H with h1|h2
      · rw [map_mul,fixRightPoly_eval,←fixLeftPoly_eval,h1 _ hz.2,zero_mul]
      · rw [map_mul,fixRightPoly_eval,fixRightPoly_eval,←fixLeftPoly_eval x (blockRight w) g,h2 _ hw.2,mul_zero]
    rcases hV.2.mem_or_mem Hfg with h1|h2
    · exact hfz (by simpa [fixRightPoly_eval] using h1 _ hz.1)
    · exact hgw (by simpa [fixRightPoly_eval] using h2 _ hw.1)

def blockMap {n m d e:ℕ} (A:ComplexCoords n→ₗ[ℂ]ComplexCoords d)
    (B:ComplexCoords m→ₗ[ℂ]ComplexCoords e):
    ComplexCoords (n+m)→ₗ[ℂ]ComplexCoords (d+e) where
  toFun z:=blockPack (A (blockLeft z)) (B (blockRight z))
  map_add' x y:=by
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [Pi.add_apply,blockPack,Fin.addCases_left]
      exact congrFun (map_add A (blockLeft x) (blockLeft y)) j
    | right j =>
      simp only [Pi.add_apply,blockPack,Fin.addCases_right]
      exact congrFun (map_add B (blockRight x) (blockRight y)) j
  map_smul' t x:=by
    funext i
    cases i using Fin.addCases with
    | left j =>
      simp only [Pi.smul_apply,blockPack,Fin.addCases_left]
      exact congrFun (map_smul A t (blockLeft x)) j
    | right j =>
      simp only [Pi.smul_apply,blockPack,Fin.addCases_right]
      exact congrFun (map_smul B t (blockRight x)) j

theorem actual_product_dimension_ge {n m d e:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W)
    (hd:complexDimension V=(d:WithBot ℕ∞)) (he:complexDimension W=(e:WithBot ℕ∞)):
    ((d+e:ℕ):WithBot ℕ∞)≤complexDimension (actualProduct V W) := by
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hV hd
  obtain ⟨f,N,hfi,hfint,hN⟩:=actual_exact_linear_normalization hW he
  have hMsurj:complexMatrixProjection M '' V=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hV.1 g M hM hgint,
      (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
    rfl
  have hNsurj:complexMatrixProjection N '' W=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hW.1 f N hN hfint,
      (RingHom.injective_iff_ker_eq_bot f.toRingHom).mp hfi,MvPolynomial.zeroLocus_bot]
    rfl
  let π:=blockMap (complexMatrixProjection M) (complexMatrixProjection N)
  have hπ:π '' actualProduct V W=univ:=by
    apply le_antisymm (subset_univ _)
    intro y hy
    obtain ⟨x,hx,hxp⟩:blockLeft y∈complexMatrixProjection M '' V:=hMsurj.symm ▸ mem_univ _
    obtain ⟨z,hz,hzp⟩:blockRight y∈complexMatrixProjection N '' W:=hNsurj.symm ▸ mem_univ _
    refine ⟨blockPack x z,?_,?_⟩
    · change blockLeft _∈V∧blockRight _∈W; simpa only [blockLeft_pack,blockRight_pack] using And.intro hx hz
    · change blockPack (complexMatrixProjection M (blockLeft (blockPack x z))) (complexMatrixProjection N (blockRight (blockPack x z)))=y
      rw [blockLeft_pack,blockRight_pack,hxp,hzp,blockPack_parts]
  have hP:=actual_product_irreducible hV hW
  obtain ⟨a,ha⟩:=actual_irred_dim_nat hP
  rw [ha]
  by_cases H:d+e≤a
  · exact_mod_cast H
  exfalso
  have h':a<d+e:=Nat.lt_of_not_ge H
  obtain ⟨p,hp,hzero⟩:=actual_irred_image_polynomial hP ha h' π
  apply hp
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,hx,rfl⟩:y∈π '' actualProduct V W:=hπ.symm ▸ mem_univ _
  rw [map_zero]
  exact hzero x hx

theorem actual_irred_finite_dimension_zero {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞)) (hfin:V.Finite):d=0 := by
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hV hd
  have hsurj:complexMatrixProjection M '' V=univ:=by
    rw [integral_linear_image_eq_kernelZeroLocus hV.1 g M hM hgint,
      (RingHom.injective_iff_ker_eq_bot g.toRingHom).mp hgi,MvPolynomial.zeroLocus_bot]
    rfl
  by_cases h:d=0
  · exact h
  exfalso
  have hdpos:0<d:=Nat.pos_of_ne_zero h
  have hF:(univ:Set (ComplexCoords d)).Finite:=hsurj ▸ hfin.image _
  have hI:Set.Infinite (univ:Set ℂ):=Set.infinite_univ
  apply hI
  have he : (fun x:ComplexCoords d=>x ⟨0,hdpos⟩) '' (univ:Set (ComplexCoords d))=univ:=by
    ext a
    simp only [mem_image,mem_univ,true_and,iff_true]
    exact ⟨fun _=>a,rfl⟩
  exact he ▸ hF.image _

theorem actual_irred_finite_linear_fiber_dimension_le {n d r:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords r) (y:ComplexCoords r)
    (hfin:(V∩π⁻¹'{y}).Finite) (hne:(V∩π⁻¹'{y}).Nonempty):d≤r := by
  obtain ⟨x,hx⟩:=hne
  let P (i:Fin r):CoordRing n:=linearComponentPoly π i-MvPolynomial.C (y i)
  let L:=List.ofFn P
  have hL:∀ F∈L,MvPolynomial.eval x F=0:=by
    intro F hF
    obtain ⟨i,hi⟩:=List.mem_ofFn.mp hF
    rw [←hi]
    simp only [P,map_sub,linearComponentPoly_eval,MvPolynomial.eval_C]
    rw [show π x=y from hx.2,sub_self]
  obtain ⟨W,e,hW,hxW,hWV,hWL,he,hle⟩:=actual_finite_cuts_point_dimension_lower hV hd L hx.1 hL
  have hsubset:W⊆V∩π⁻¹'{y}:=by
    intro z hz
    refine ⟨hWV hz,?_⟩
    change π z=y
    funext i
    have h:=hWL z hz (P i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    simpa [P,linearComponentPoly_eval,sub_eq_zero] using h
  have he0:=actual_irred_finite_dimension_zero hW he (hfin.subset hsubset)
  simp [L,he0] at hle
  omega

theorem actual_product_dimension {n m d e:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W)
    (hd:complexDimension V=(d:WithBot ℕ∞)) (he:complexDimension W=(e:WithBot ℕ∞)):
    complexDimension (actualProduct V W)=((d+e:ℕ):WithBot ℕ∞) := by
  have hP:=actual_product_irreducible hV hW
  obtain ⟨a,ha⟩:=actual_irred_dim_nat hP
  have hl:=actual_product_dimension_ge hV hW hd he
  rw [ha] at hl ⊢
  have hle:d+e≤a:=by exact_mod_cast hl
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hV hd
  obtain ⟨f,N,hfi,hfint,hN⟩:=actual_exact_linear_normalization hW he
  obtain ⟨x,hx⟩:=irred_nonempty_actual hV
  obtain ⟨y,hy⟩:=irred_nonempty_actual hW
  let π:=blockMap (complexMatrixProjection M) (complexMatrixProjection N)
  let u:=complexMatrixProjection M x
  let v:=complexMatrixProjection N y
  let T:=V∩(complexMatrixProjection M)⁻¹'{u}
  let S:=W∩(complexMatrixProjection N)⁻¹'{v}
  have hT:T.Finite:=linearNormalization_finite_fibers g M hM hgint _
  have hS:S.Finite:=linearNormalization_finite_fibers f N hN hfint _
  have hEq: actualProduct T S=actualProduct V W∩π⁻¹'{blockPack u v}:=by
    ext z
    change (blockLeft z∈V∧complexMatrixProjection M (blockLeft z)=u) ∧
      (blockRight z∈W∧complexMatrixProjection N (blockRight z)=v) ↔
      (blockLeft z∈V∧blockRight z∈W) ∧ π z=blockPack u v
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      refine ⟨⟨h1,h3⟩,?_⟩
      change blockPack _ _=blockPack u v
      rw [h2,h4]
    · rintro ⟨⟨h1,h3⟩,h4⟩
      have h2:=congrArg blockLeft h4
      have h4':=congrArg blockRight h4
      change blockLeft (blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z)))=blockLeft (blockPack u v) at h2
      change blockRight (blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z)))=blockRight (blockPack u v) at h4'
      exact ⟨⟨h1,by simpa using h2⟩,⟨h3,by simpa using h4'⟩⟩
  have hfin:(actualProduct T S).Finite:=by
    apply ((hT.prod hS).image (fun p:ComplexCoords n×ComplexCoords m=>blockPack p.1 p.2)).subset
    intro z hz
    exact ⟨(blockLeft z,blockRight z),hz,blockPack_parts z⟩
  have hne:(actualProduct T S).Nonempty:=by
    refine ⟨blockPack x y,?_⟩
    change blockLeft (blockPack x y)∈T∧blockRight (blockPack x y)∈S
    rw [blockLeft_pack,blockRight_pack]
    exact ⟨⟨hx,rfl⟩,⟨hy,rfl⟩⟩
  have hau:=actual_irred_finite_linear_fiber_dimension_le hP ha π (blockPack u v) (hEq ▸ hfin) (hEq ▸ hne)
  exact_mod_cast le_antisymm hau hle

end
end R163.Actual
