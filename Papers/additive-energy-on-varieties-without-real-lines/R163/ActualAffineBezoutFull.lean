import R163.ActualProductDegree
import R163.ActualProjectiveTranslation

/-! Full actual nonproper affine Bezout in the original component-sum
projective degree convention, via the actual diagonal and arbitrary
hyperplane cuts. No complete intersection or smoothness assumption. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

def diagonalLinear (n:ℕ):ComplexCoords n→ₗ[ℂ]ComplexCoords (n+n) where
  toFun z:=blockPack z z
  map_add' x y:=by
    funext i
    cases i using Fin.addCases <;> simp only [blockPack,Fin.addCases_left,Fin.addCases_right,Pi.add_apply]
  map_smul' t x:=by
    funext i
    cases i using Fin.addCases <;> simp only [blockPack,Fin.addCases_left,Fin.addCases_right,Pi.smul_apply, RingHom.id_apply]

def IsDiagonal {n:ℕ} (Z:Set (ComplexCoords (n+n))):Prop:=
  ∀ z∈Z,blockLeft z=blockRight z

theorem actual_linear_preimage_algebraic {n m:ℕ} {Z:Set (ComplexCoords m)}
    (hZ:IsAlgebraic Z) (π:ComplexCoords n→ₗ[ℂ]ComplexCoords m):
    IsAlgebraic (π⁻¹'Z) := by
  apply le_antisymm (zeroLocus_vanishingIdeal_le _)
  intro x hx
  change π x∈Z
  rw [hZ]
  intro p hp
  have H:complexLinearPullback π p∈vanishingIdeal (π⁻¹'Z):=by
    intro z hz
    rw [complexLinearPullback_eval]
    exact hp _ hz
  rw [←complexLinearPullback_eval]
  exact hx _ H

theorem actual_linear_image_irred_of_algebraic {n m:ℕ} {Z:Set (ComplexCoords n)}
    (hZ:IsIrreducibleAlgebraic Z) (π:ComplexCoords n→ₗ[ℂ]ComplexCoords m)
    (hW:IsAlgebraic (π '' Z)):IsIrreducibleAlgebraic (π '' Z) := by
  refine ⟨hW,Ideal.isPrime_iff.mpr ⟨?_,?_⟩⟩
  · obtain ⟨z,hz⟩:=irred_nonempty_actual hZ
    intro he
    have h1:(1:CoordRing m)∈vanishingIdeal (π '' Z):=by rw [he];trivial
    exact (one_ne_zero:(1:ℂ)≠0) (by simpa using h1 (π z) ⟨z,hz,rfl⟩)
  · intro p q hpq
    have H:complexLinearPullback π p * complexLinearPullback π q∈vanishingIdeal Z:=by
      intro z hz
      rw [map_mul,complexLinearPullback_eval,complexLinearPullback_eval,←map_mul]
      exact hpq _ ⟨z,hz,rfl⟩
    rcases hZ.2.mem_or_mem H with H|H
    · left
      rintro x ⟨z,hz,rfl⟩
      rw [←complexLinearPullback_eval]
      exact H z hz
    · right
      rintro x ⟨z,hz,rfl⟩
      rw [←complexLinearPullback_eval]
      exact H z hz

theorem actual_surjective_image_dimension_le {n m d e:ℕ} {Z:Set (ComplexCoords n)}
    {W:Set (ComplexCoords m)} (hZ:IsIrreducibleAlgebraic Z) (hW:IsIrreducibleAlgebraic W)
    (hd:complexDimension Z=(d:WithBot ℕ∞)) (he:complexDimension W=(e:WithBot ℕ∞))
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords m) (hπ:π '' Z=W):e≤d := by
  by_cases h:e≤d
  · exact h
  exfalso
  obtain ⟨g,M,hgi,hgint,hM⟩:=actual_exact_linear_normalization hW he
  have hsurj:complexMatrixProjection M '' W=univ:=linearNormalization_surjective hW.1 g M hM hgint hgi
  let L:=(complexMatrixProjection M).comp π
  have hL:L '' Z=univ:=by change (fun z=>complexMatrixProjection M (π z)) '' Z=univ;rw [←Set.image_image (f:=π) (g:=complexMatrixProjection M),hπ,hsurj]
  obtain ⟨p,hp,hpval⟩:=actual_irred_image_polynomial hZ hd (Nat.lt_of_not_ge h) L
  apply hp
  apply MvPolynomial.funext
  intro x
  obtain ⟨z,hz,rfl⟩:x∈L '' Z:=hL.symm ▸ mem_univ _
  rw [map_zero]
  exact hpval z hz

theorem diagonal_receiver_preimage {n:ℕ} {Z:Set (ComplexCoords (n+n))} (hZ:IsDiagonal Z):
    blockLeftLinear n n '' Z=(diagonalLinear n)⁻¹'Z := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    change blockPack (blockLeft z) (blockLeft z)∈Z
    have he: blockPack (blockLeft z) (blockLeft z)=z:=(congrArg (blockPack (blockLeft z)) (hZ z hz)).trans (blockPack_parts z)
    rwa [he]
  · intro hx
    exact ⟨diagonalLinear n x,hx,blockLeft_pack _ _⟩

theorem diagonal_receiver_reverse_image {n:ℕ} {Z:Set (ComplexCoords (n+n))} (hZ:IsDiagonal Z):
    diagonalLinear n '' (blockLeftLinear n n '' Z)=Z := by
  rw [diagonal_receiver_preimage hZ]
  apply le_antisymm (image_preimage_subset _ _)
  intro z hz
  refine ⟨blockLeft z,?_ ,?_⟩
  · change blockPack (blockLeft z) (blockLeft z)∈Z
    have h: blockPack (blockLeft z) (blockLeft z)=z:=(congrArg (blockPack (blockLeft z)) (hZ z hz)).trans (blockPack_parts z)
    rwa [h]
  · change blockPack (blockLeft z) (blockLeft z)=z
    exact (congrArg (blockPack (blockLeft z)) (hZ z hz)).trans (blockPack_parts z)

def leftExtendRow {n:ℕ} (a:ComplexCoords (n+1)):ComplexCoords (n+n+1):=
  Fin.cons (a 0) (Fin.addCases (Fin.tail a) (fun _=>0))

theorem leftExtendRow_eval {n:ℕ} (a:ComplexCoords (n+1)) (z:ComplexCoords (n+n)):
    MvPolynomial.eval z (affineRowPoly (leftExtendRow a))=
      MvPolynomial.eval (blockLeft z) (affineRowPoly a) := by
  rw [affineRowPoly_eval,affineRowPoly_eval,Fin.sum_univ_add]
  simp only [leftExtendRow,blockLeft,Fin.cons_zero,Fin.cons_succ,Fin.addCases_left,Fin.addCases_right,Fin.tail,zero_mul,Finset.sum_const_zero,add_zero]

theorem diagonal_receiver_section {n d:ℕ} {Z:Set (ComplexCoords (n+n))} (hZ:IsDiagonal Z)
    (C:Fin d → ComplexCoords (n+1)):
    blockLeftLinear n n '' affineComplexSection Z (fun i=>leftExtendRow (C i))=
      affineComplexSection (blockLeftLinear n n '' Z) C := by
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    refine ⟨⟨z,hz.1,rfl⟩,?_⟩
    intro i
    have he:MvPolynomial.eval z (affineRowPoly (leftExtendRow (C i)))=0:=by rw [affineRowPoly_eval];exact hz.2 i
    rw [leftExtendRow_eval,affineRowPoly_eval] at he
    exact he
  · rintro ⟨⟨z,hz,rfl⟩,h⟩
    refine ⟨z,⟨hz,?_⟩,rfl⟩
    intro i
    have he:MvPolynomial.eval z (affineRowPoly (leftExtendRow (C i)))=0:=by
      rw [leftExtendRow_eval,affineRowPoly_eval]
      exact h i
    rwa [affineRowPoly_eval] at he

theorem diagonal_receiver_degree {n d B:ℕ} {Z:Set (ComplexCoords (n+n))}
    (hZ:ProjectiveIrredBudget d B Z) (hdiag:IsDiagonal Z):
    ProjectiveIrredBudget d B (blockLeftLinear n n '' Z) := by
  let W:=blockLeftLinear n n '' Z
  have hWa:IsAlgebraic W:=by
    change IsAlgebraic (blockLeftLinear n n '' Z)
    rw [diagonal_receiver_preimage hdiag]
    exact actual_linear_preimage_algebraic hZ.1.1 _
  have hWi:=actual_linear_image_irred_of_algebraic hZ.1 (blockLeftLinear n n) hWa
  obtain ⟨e,he⟩:=actual_irred_dim_nat hWi
  have hle:=actual_surjective_image_dimension_le hZ.1 hWi hZ.2.1 he (blockLeftLinear n n) rfl
  have hge:=actual_surjective_image_dimension_le hWi hZ.1 he hZ.2.1 (diagonalLinear n) (diagonal_receiver_reverse_image hdiag)
  have hed:d=e:=le_antisymm hge hle
  have hdW:complexDimension W=(d:WithBot ℕ∞):=by rwa [hed]
  have hinj:InjOn (blockLeftLinear n n) Z:=by
    intro x hx y hy h
    change blockLeft x=blockLeft y at h
    calc
      x=blockPack (blockLeft x) (blockLeft x):=((congrArg (blockPack (blockLeft x)) (hdiag x hx)).trans (blockPack_parts x)).symm
      _=blockPack (blockLeft y) (blockLeft y):=congrArg (fun v=>blockPack v v) h
      _=y:=(congrArg (blockPack (blockLeft y)) (hdiag y hy)).trans (blockPack_parts y)
  obtain ⟨b,G,hb,hG,hcount⟩:=actual_generic_projective_count_positive hWi hdW
  obtain ⟨E,hE,hEgen⟩:=actual_generic_no_infinity hWi hdW
  refine ⟨hWi,hdW,hZ.2.2.1,G*E,mul_ne_zero hG hE,?_⟩
  intro C hC
  rw [map_mul] at hC
  have hC1:=hcount C (left_ne_zero_of_mul hC)
  have hC2:=hEgen C (right_ne_zero_of_mul hC)
  have heq:=projective_section_affine_eq_of_no_infty hWa C hC2
  have hAf:(affineComplexSection W C).Finite:=(heq ▸ hC1.1).of_finite_image (affine_projective_embedding_inj n).injOn
  let D:Fin d → ComplexCoords (n+n+1):=fun i=>leftExtendRow (C i)
  have hReceiver:=diagonal_receiver_section hdiag C
  have hInj:InjOn (blockLeftLinear n n) (affineComplexSection Z D):=hinj.mono inter_subset_left
  have hDf:(affineComplexSection Z D).Finite:=((hReceiver.symm ▸ hAf)).of_finite_image hInj
  have hDb:=actual_special_affine_section_le hZ.1 hZ.2.1 hZ.2.2.2 D hDf
  have hAfB:(affineComplexSection W C).ncard≤B:=by
    rw [←hReceiver,Set.ncard_image_of_injOn hInj]
    exact hDb
  exact ⟨hC1.1,by rw [heq,Set.ncard_image_of_injective _ (affine_projective_embedding_inj n)];exact hAfB⟩

def diagonalRow (n:ℕ) (i:Fin n):ComplexCoords (n+n+1):=
  Fin.cons 0 (Fin.addCases (fun j=>if j=i then 1 else 0) (fun j=>if j=i then -1 else 0))

theorem diagonalRow_eval {n:ℕ} (i:Fin n) (z:ComplexCoords (n+n)):
    MvPolynomial.eval z (affineRowPoly (diagonalRow n i))=blockLeft z i-blockRight z i:=by
  rw [affineRowPoly_eval,Fin.sum_univ_add]
  simp only [diagonalRow,Fin.cons_zero,zero_add,Fin.cons_succ,Fin.addCases_left,Fin.addCases_right]
  rw [Finset.sum_eq_single i,Finset.sum_eq_single i]
  · simp [blockLeft,blockRight,sub_eq_add_neg]
  · intro j _ hj;simp [hj]
  · simp
  · intro j _ hj;simp [hj]
  · simp

theorem actual_affine_Bezout_full {n d e B1 B2:ℕ} {V W:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget d B1 V) (hW:ProjectiveIrredBudget e B2 W):
    ProjectiveVarietyBudget (d+e) (B1*B2) (V∩W) := by
  have hProd:=actual_product_degree_le hV hW
  have hBudget:ProjectiveVarietyBudget (d+e) (B1*B2) (actualProduct V W):=
    ⟨1,fun _=>actualProduct V W,fun _=>d+e,fun _=>B1*B2,by ext z;simp,fun _=>⟨le_rfl,hProd⟩,by simp⟩
  let L:=List.ofFn (diagonalRow n)
  let Z:={z∈actualProduct V W|∀ a∈L,MvPolynomial.eval z (affineRowPoly a)=0}
  have hZ:ProjectiveVarietyBudget (d+e) (B1*B2) Z:=actual_projective_variety_linear_cuts hBudget L
  have hdiag:IsDiagonal Z:=by
    intro z hz
    funext i
    have H:=hz.2 (diagonalRow n i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [diagonalRow_eval,sub_eq_zero] at H
    exact H
  have hImage:blockLeftLinear n n '' Z=V∩W:=by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change blockLeft z∈V∧blockLeft z∈W
      exact ⟨hz.1.1,by rw [hdiag z hz];exact hz.1.2⟩
    · rintro ⟨hx,hx'⟩
      refine ⟨blockPack x x,⟨?_,?_⟩,blockLeft_pack _ _⟩
      · change blockLeft (blockPack x x)∈V∧blockRight (blockPack x x)∈W
        rw [blockLeft_pack,blockRight_pack]
        exact ⟨hx,hx'⟩
      · intro a ha
        obtain ⟨i,hi⟩:=List.mem_ofFn.mp ha
        rw [←hi,diagonalRow_eval,blockLeft_pack,blockRight_pack,sub_self]
  obtain ⟨m,U,a,b,hU,hUi,hb⟩:=hZ
  let F:=fun i=>blockLeftLinear n n '' U i
  have hUiSub:∀ i,U i⊆Z:=by
    intro i z hz
    rw [hU]
    exact mem_iUnion.mpr ⟨i,hz⟩
  refine ⟨m,F,a,b,?_,fun i=>⟨(hUi i).1,diagonal_receiver_degree (hUi i).2 (fun z hz=>hdiag z (hUiSub i hz))⟩,hb⟩
  rw [←hImage,hU,Set.image_iUnion]


theorem actual_translation_vanishingIdeal_map {n:ℕ} (V:Set (ComplexCoords n)) (t:ComplexCoords n):
    vanishingIdeal (translated V t)=(vanishingIdeal V).map (translationEquiv t).toAlgHom.toRingHom := by
  ext p
  rw [Ideal.mem_map_iff_of_surjective (translationEquiv t).toAlgHom.toRingHom (translationEquiv t).surjective]
  constructor
  · intro hp
    let q:=(translationEquiv t).symm p
    refine ⟨q,?_,(translationEquiv t).apply_symm_apply p⟩
    intro x hx
    change MvPolynomial.eval x (translatePoly (-t) p)=0
    rw [translatePoly_eval]
    apply hp
    change x-(-t)-t∈V
    simpa [sub_eq_add_neg,add_assoc] using hx
  · rintro ⟨p,hp,rfl⟩
    intro x hx
    change MvPolynomial.eval x (translatePoly t p)=0
    rw [translatePoly_eval]
    exact hp _ hx

theorem actual_translation_irred_dim_full {n:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (t:ComplexCoords n):
    IsIrreducibleAlgebraic (translated V t)∧complexDimension (translated V t)=complexDimension V := by
  have hmap:=actual_translation_vanishingIdeal_map V t
  haveI:(vanishingIdeal V).IsPrime:=hV.2
  let f:CoordRing n≃+*CoordRing n:=(translationEquiv t).toRingEquiv
  have he:vanishingIdeal (translated V t)=(vanishingIdeal V).map f.toRingHom:=hmap
  refine ⟨⟨translated_algebraic hV.1 t,?_⟩,?_⟩
  · rw [he]
    have hker:RingHom.ker f.toRingHom≤vanishingIdeal V:=by
      rw [(RingHom.injective_iff_ker_eq_bot f.toRingHom).mp f.injective]
      exact bot_le
    exact Ideal.map_isPrime_of_surjective f.surjective hker
  · unfold complexDimension
    exact (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (vanishingIdeal V) (vanishingIdeal (translated V t)) f he)).symm

theorem actual_translation_intersection_degree_full {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget (k+1) B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    ProjectiveVarietyBudget k (B^2) (V∩translated V (realEmbed t)) := by
  have htrans:ProjectiveIrredBudget (k+1) B (translated V (realEmbed t)):= 
    ⟨(actual_translation_irred_dim_full hV.1 _).1,(actual_translation_irred_dim_full hV.1 _).2.trans hV.2.1,
      hV.2.2.1,actual_projective_degree_translation hV.2.2.2 _⟩
  obtain ⟨m,U,d,b,hU,hUi,hb⟩:=actual_affine_Bezout_full hV htrans
  have hdim:=translated_inter_dimension_drop hV.1 hp hl ht
  rw [hV.2.1] at hdim
  refine ⟨m,U,d,b,hU,fun i=>⟨?_,(hUi i).2⟩,by simpa [pow_two] using hb⟩
  have hsub:U i⊆V∩translated V (realEmbed t):=by
    intro x hx;rw [hU];exact mem_iUnion.mpr ⟨i,hx⟩
  have H:=actual_dimension_mono hsub
  rw [(hUi i).2.2.1] at H
  have HH:((d i:ℕ):WithBot ℕ∞)+1≤((k+1:ℕ):WithBot ℕ∞):=(add_le_add_right H 1).trans hdim
  rw [←Nat.cast_succ] at HH
  exact Nat.le_of_succ_le_succ (by exact_mod_cast HH)

end
end R163.Actual
