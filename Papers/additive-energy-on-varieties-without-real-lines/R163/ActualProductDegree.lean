import R163.ActualRegularSectionDegree

/-! The actual product has degree at most the product of the two actual
projective degrees; regular block sections supply the degree budget. -/
namespace R163.Actual
open Set Ideal MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def blockLeftLinear (n m:ℕ):ComplexCoords (n+m)→ₗ[ℂ]ComplexCoords n where
  toFun:=blockLeft
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def blockRightLinear (n m:ℕ):ComplexCoords (n+m)→ₗ[ℂ]ComplexCoords m where
  toFun:=blockRight
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def blockMatrix {n m d e:ℕ} (M:Fin d → RealCoords n) (N:Fin e → RealCoords m):
    Fin (d+e) → RealCoords (n+m):=
  Fin.addCases (fun i=>Fin.addCases (M i) (fun _=>0)) (fun i=>Fin.addCases (fun _=>0) (N i))

theorem blockMatrix_projection {n m d e:ℕ} (M:Fin d → RealCoords n) (N:Fin e → RealCoords m):
    complexMatrixProjection (blockMatrix M N)=blockMap (complexMatrixProjection M) (complexMatrixProjection N) := by
  apply LinearMap.ext
  intro x
  funext i
  change (∑ j:Fin (n+m),(blockMatrix M N i j:ℂ)*x j)=
    blockPack (complexMatrixProjection M (blockLeft x)) (complexMatrixProjection N (blockRight x)) i
  cases i using Fin.addCases <;> rw [Fin.sum_univ_add] <;> simp [blockMatrix,blockPack,blockLeft,blockRight,complexMatrixProjection]

theorem block_projection_cone_avoids {n m d e:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:IsIrreducibleAlgebraic V) (hW:IsIrreducibleAlgebraic W)
    (M:Fin d → RealCoords n) (N:Fin e → RealCoords m)
    (hM:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x)→complexMatrixProjection M x=0→x=0)
    (hN:∀ x:ComplexCoords m,ProjectiveConePred W (Fin.cons 0 x)→complexMatrixProjection N x=0→x=0):
    ∀ z:ComplexCoords (n+m),ProjectiveConePred (actualProduct V W) (Fin.cons 0 z)→
      complexMatrixProjection (blockMatrix M N) z=0→z=0 := by
  intro z hz hzero
  obtain ⟨x,hx⟩:=irred_nonempty_actual hV
  obtain ⟨y,hy⟩:=irred_nonempty_actual hW
  have hL:blockLeftLinear n m '' actualProduct V W=V:=by
    apply le_antisymm
    · rintro w ⟨z,hz,rfl⟩
      exact hz.1
    · intro z hz
      refine ⟨blockPack z y,?_,blockLeft_pack _ _⟩
      change blockLeft (blockPack z y)∈V∧blockRight (blockPack z y)∈W
      rw [blockLeft_pack,blockRight_pack]
      exact ⟨hz,hy⟩
  have hR:blockRightLinear n m '' actualProduct V W=W:=by
    apply le_antisymm
    · rintro w ⟨z,hz,rfl⟩
      exact hz.2
    · intro z hz
      refine ⟨blockPack x z,?_,blockRight_pack _ _⟩
      change blockLeft (blockPack x z)∈V∧blockRight (blockPack x z)∈W
      rw [blockLeft_pack,blockRight_pack]
      exact ⟨hx,hz⟩
  have hConeL:=projective_cone_linear_image (blockLeftLinear n m) hz
  have hConeR:=projective_cone_linear_image (blockRightLinear n m) hz
  rw [hL,projectiveLinearLift_cons] at hConeL
  rw [hR,projectiveLinearLift_cons] at hConeR
  rw [blockMatrix_projection] at hzero
  change blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z))=0 at hzero
  have h1:=congrArg blockLeft hzero
  have h2:=congrArg blockRight hzero
  rw [blockLeft_pack] at h1
  rw [blockRight_pack] at h2
  have hzL:=hM _ hConeL h1
  have hzR:=hN _ hConeR h2
  change blockLeft z=0 at hzL
  change blockRight z=0 at hzR
  rw [←blockPack_parts z,hzL,hzR]
  funext i
  cases i using Fin.addCases <;> simp [blockPack]

def liftLeftVar (d e:ℕ):Fin (d+1) → Fin (d+e+1):=
  Fin.cases 0 (fun j=>(Fin.castAdd e j).succ)

def liftRightVar (d e:ℕ):Fin (e+1) → Fin (d+e+1):=
  Fin.cases 0 (fun j=>(Fin.natAdd d j).succ)

theorem liftLeftVar_injective (d e:ℕ):Function.Injective (liftLeftVar d e):=by
  intro i j h
  cases i using Fin.cases with
  | zero=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      change (0:Fin (d+e+1))=(Fin.castAdd e j).succ at h
      exact (Fin.succ_ne_zero _ h.symm).elim
  | succ i=>
    cases j using Fin.cases with
    | zero=>
      change (Fin.castAdd e i).succ=(0:Fin (d+e+1)) at h
      exact (Fin.succ_ne_zero _ h).elim
    | succ j=>
      change (Fin.castAdd e i).succ=(Fin.castAdd e j).succ at h
      apply Fin.ext
      have H:=congrArg Fin.val h
      simp only [Fin.val_succ,Fin.coe_castAdd] at H ⊢
      omega

theorem liftRightVar_injective (d e:ℕ):Function.Injective (liftRightVar d e):=by
  intro i j h
  cases i using Fin.cases with
  | zero=>
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>
      change (0:Fin (d+e+1))=(Fin.natAdd d j).succ at h
      exact (Fin.succ_ne_zero _ h.symm).elim
  | succ i=>
    cases j using Fin.cases with
    | zero=>
      change (Fin.natAdd d i).succ=(0:Fin (d+e+1)) at h
      exact (Fin.succ_ne_zero _ h).elim
    | succ j=>
      change (Fin.natAdd d i).succ=(Fin.natAdd d j).succ at h
      apply Fin.ext
      have H:=congrArg Fin.val h
      simp only [Fin.val_succ,Fin.coe_natAdd] at H ⊢
      omega

theorem leftLift_eval {d e:ℕ} (p:CoordRing (d+1)) (t:ℂ) (z:ComplexCoords (d+e)):
    MvPolynomial.eval (Fin.cons t z) (MvPolynomial.rename (liftLeftVar d e) p)=
      MvPolynomial.eval (Fin.cons t (blockLeft z)) p:=by
  rw [MvPolynomial.eval_rename]
  have he:(Fin.cons t z:ComplexCoords (d+e+1)) ∘ liftLeftVar d e=Fin.cons t (blockLeft z):=by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]

theorem rightLift_eval {d e:ℕ} (p:CoordRing (e+1)) (t:ℂ) (z:ComplexCoords (d+e)):
    MvPolynomial.eval (Fin.cons t z) (MvPolynomial.rename (liftRightVar d e) p)=
      MvPolynomial.eval (Fin.cons t (blockRight z)) p:=by
  rw [MvPolynomial.eval_rename]
  have he:(Fin.cons t z:ComplexCoords (d+e+1)) ∘ liftRightVar d e=Fin.cons t (blockRight z):=by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he]

theorem leftLift_pderiv_zero {d e:ℕ} (p:CoordRing (d+1)):
    MvPolynomial.pderiv 0 (MvPolynomial.rename (liftLeftVar d e) p)=
      MvPolynomial.rename (liftLeftVar d e) (MvPolynomial.pderiv 0 p):=
  MvPolynomial.pderiv_rename (liftLeftVar_injective d e) 0 p

theorem rightLift_pderiv_zero {d e:ℕ} (p:CoordRing (e+1)):
    MvPolynomial.pderiv 0 (MvPolynomial.rename (liftRightVar d e) p)=
      MvPolynomial.rename (liftRightVar d e) (MvPolynomial.pderiv 0 p):=
  MvPolynomial.pderiv_rename (liftRightVar_injective d e) 0 p

theorem actual_product_degree_le {n m d e B1 B2:ℕ} {V:Set (ComplexCoords n)} {W:Set (ComplexCoords m)}
    (hV:ProjectiveIrredBudget d B1 V) (hW:ProjectiveIrredBudget e B2 W):
    ProjectiveIrredBudget (d+e) (B1*B2) (actualProduct V W) := by
  have hVW:=actual_product_irreducible hV.1 hW.1
  have hdd:=actual_product_dimension hV.1 hW.1 hV.2.1 hW.2.1
  obtain ⟨M,y,p,hM,hTf,hP,hreg⟩:=actual_regular_real_normalization hV.1 hV.2.1
  obtain ⟨N,v,q,hN,hSf,hQ,hreg'⟩:=actual_regular_real_normalization hW.1 hW.2.1
  let T:=V∩(complexMatrixProjection M)⁻¹'{realEmbed y}
  let S:=W∩(complexMatrixProjection N)⁻¹'{realEmbed v}
  have hB1:T.ncard≤B1:=by
    have he:affineComplexSection V (affineSectionParameters M (realEmbed y))=T:=by
      ext x
      change (x∈V∧∀ i:Fin d,-(y i:ℂ)+(∑ j:Fin n,(M i j:ℂ)*x j)=0)↔
        x∈V∧complexMatrixProjection M x=realEmbed y
      constructor
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,?_⟩
        funext i
        have hh:=H i
        change (∑ j:Fin n,(M i j:ℂ)*x j)=(y i:ℂ)
        linear_combination hh
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,fun i=>?_⟩
        have hh:=congrFun H i
        change (∑ j:Fin n,(M i j:ℂ)*x j)=(y i:ℂ) at hh
        linear_combination hh
    have ht:T.Finite:=hTf
    have H:=actual_special_affine_section_le hV.1 hV.2.1 hV.2.2.2 _ (he.symm ▸ ht)
    rwa [he] at H
  have hB2:S.ncard≤B2:=by
    have he:affineComplexSection W (affineSectionParameters N (realEmbed v))=S:=by
      ext x
      change (x∈W∧∀ i:Fin e,-(v i:ℂ)+(∑ j:Fin m,(N i j:ℂ)*x j)=0)↔
        x∈W∧complexMatrixProjection N x=realEmbed v
      constructor
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,?_⟩
        funext i
        have hh:=H i
        change (∑ j:Fin m,(N i j:ℂ)*x j)=(v i:ℂ)
        linear_combination hh
      · rintro ⟨hVx,H⟩
        refine ⟨hVx,fun i=>?_⟩
        have hh:=congrFun H i
        change (∑ j:Fin m,(N i j:ℂ)*x j)=(v i:ℂ) at hh
        linear_combination hh
    have hs:S.Finite:=hSf
    have H:=actual_special_affine_section_le hW.1 hW.2.1 hW.2.2.2 _ (he.symm ▸ hs)
    rwa [he] at H
  let A:=blockMatrix M N
  let b:RealCoords (d+e):=Fin.addCases y v
  have hb:realEmbed b=blockPack (realEmbed y) (realEmbed v):=by
    funext i
    cases i using Fin.addCases <;> simp [b,realEmbed,blockPack]
  let R:=actualProduct V W∩(complexMatrixProjection A)⁻¹'{realEmbed b}
  have hR:R=actualProduct T S:=by
    ext x
    change (blockLeft x∈V∧blockRight x∈W)∧complexMatrixProjection A x=realEmbed b ↔
      (blockLeft x∈V∧complexMatrixProjection M (blockLeft x)=realEmbed y)∧
      (blockRight x∈W∧complexMatrixProjection N (blockRight x)=realEmbed v)
    rw [show A=blockMatrix M N from rfl,blockMatrix_projection,hb]
    change (blockLeft x∈V∧blockRight x∈W)∧
      blockPack (complexMatrixProjection M (blockLeft x)) (complexMatrixProjection N (blockRight x))=
        blockPack (realEmbed y) (realEmbed v) ↔ _
    constructor
    · rintro ⟨⟨h1,h2⟩,he⟩
      have h3:=congrArg blockLeft he
      have h4:=congrArg blockRight he
      exact ⟨⟨h1,by simpa using h3⟩,⟨h2,by simpa using h4⟩⟩
    · rintro ⟨⟨h1,h3⟩,⟨h2,h4⟩⟩
      exact ⟨⟨h1,h2⟩,by rw [h3,h4]⟩
  have hpack:actualProduct T S=(fun x:ComplexCoords n×ComplexCoords m=>blockPack x.1 x.2) '' (T×ˢS):=by
    ext z
    constructor
    · intro hz
      exact ⟨(blockLeft z,blockRight z),hz,blockPack_parts z⟩
    · rintro ⟨⟨x,y⟩,hxy,rfl⟩
      change blockLeft (blockPack x y)∈T∧blockRight (blockPack x y)∈S
      rw [blockLeft_pack,blockRight_pack]
      exact hxy
  have hfi:R.Finite:=by rw [hR,hpack];exact (hTf.prod hSf).image _
  have hB:R.ncard≤B1*B2:=by
    have hinj:Function.Injective (fun x:ComplexCoords n×ComplexCoords m=>blockPack x.1 x.2):=by
      intro a b h
      exact Prod.ext (by simpa using congrArg blockLeft h) (by simpa using congrArg blockRight h)
    rw [hR,hpack,Set.ncard_image_of_injective _ hinj]
    have he:(T×ˢ S).ncard=T.ncard*S.ncard:=by
      rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
      rw [Nat.card_congr (Equiv.Set.prod T S),Nat.card_prod]
    rw [he]
    exact Nat.mul_le_mul hB1 hB2
  let Q:Fin (n+m) → CoordRing (d+e+1):=Fin.addCases
    (fun j=>MvPolynomial.rename (liftLeftVar d e) (p j)) (fun j=>MvPolynomial.rename (liftRightVar d e) (q j))
  have hQval:∀ z∈actualProduct V W,∀ j:Fin (n+m),
      MvPolynomial.eval (Fin.cons (z j) (complexMatrixProjection A z)) (Q j)=0:=by
    intro z hz j
    rw [show A=blockMatrix M N from rfl,blockMatrix_projection]
    change MvPolynomial.eval (Fin.cons (z j)
      (blockPack (complexMatrixProjection M (blockLeft z)) (complexMatrixProjection N (blockRight z)))) (Q j)=0
    cases j using Fin.addCases with
    | left j=>rw [show Q (Fin.castAdd m j)=_ from Fin.addCases_left j,leftLift_eval,blockLeft_pack];exact hP _ hz.1 j
    | right j=>rw [show Q (Fin.natAdd n j)=_ from Fin.addCases_right j,rightLift_eval,blockRight_pack];exact hQ _ hz.2 j
  have hQder:∀ z∈actualProduct V W,complexMatrixProjection A z=realEmbed b→∀ j:Fin (n+m),
      MvPolynomial.eval (Fin.cons (z j) (realEmbed b)) (MvPolynomial.pderiv 0 (Q j))≠0:=by
    intro z hz hEq j
    have hRz:z∈R:=⟨hz,hEq⟩
    rw [hR] at hRz
    rw [hb]
    cases j using Fin.addCases with
    | left j=>
      rw [show Q (Fin.castAdd m j)=_ from Fin.addCases_left j,leftLift_pderiv_zero,leftLift_eval,blockLeft_pack]
      exact hreg _ hRz.1.1 hRz.1.2 j
    | right j=>
      rw [show Q (Fin.natAdd n j)=_ from Fin.addCases_right j,rightLift_pderiv_zero,rightLift_eval,blockRight_pack]
      exact hreg' _ hRz.2.1 hRz.2.2 j
  obtain ⟨G,hG,hD⟩:=actual_regular_section_calculates_degree_upper hVW hdd A b Q
    (block_projection_cone_avoids hV.1 hW.1 M N hM hN) hfi hQval hQder
  refine ⟨hVW,hdd,Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have :=hV.2.2.1;omega) (by have :=hW.2.2.1;omega)),G,hG,?_⟩
  intro C hC
  exact ⟨(hD C hC).1,(hD C hC).2.trans hB⟩

end
end R163.Actual
