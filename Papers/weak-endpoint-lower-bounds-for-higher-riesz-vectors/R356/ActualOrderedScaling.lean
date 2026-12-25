import R356.ActualDistinctWeak
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

abbrev UnorderedCoordinates (d k:ℕ):= {S:Finset (Fin d)//S.card=k}
def orderedRange {d k:ℕ} (I:Fin k↪Fin d):UnorderedCoordinates d k:=
  ⟨univ.map I,by simp⟩

def orderedFiberEquiv {d k:ℕ} (S:UnorderedCoordinates d k):
    {I:Fin k↪Fin d // orderedRange I=S} ≃ (Fin k ≃ (S.1:Set (Fin d))) := by
  classical
  let F:=fun I:{I:Fin k↪Fin d//orderedRange I=S}=>fun a:Fin k=>
    (⟨I.1 a,by
      have h:univ.map I.1=S.1:=congrArg Subtype.val I.2
      rw [←h];exact mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩ : (S.1:Set (Fin d)))
  have hBij (I:{I:Fin k↪Fin d//orderedRange I=S}):Function.Bijective (F I):=by
    constructor
    · intro a b h;exact I.1.injective (congrArg Subtype.val h)
    · intro j
      have h:univ.map I.1=S.1:=congrArg Subtype.val I.2
      have hj:j.1∈S.1:=j.2
      have hj':j.1∈univ.map I.1:=h.symm ▸ hj
      obtain ⟨a,_,ha⟩:=mem_map.mp hj'
      exact ⟨a,Subtype.ext ha⟩
  let G:=fun E:(Fin k≃(S.1:Set (Fin d)))=>
    (⟨fun a=>(E a).1,fun a b he=>E.injective (Subtype.ext he)⟩ : Fin k↪Fin d)
  refine {toFun:=fun I=>Equiv.ofBijective (F I) (hBij I),invFun:=fun E=>⟨G E,?_⟩,left_inv:=?_,right_inv:=?_}
  · apply Subtype.ext
    change univ.map (G E)=S.1
    ext j
    constructor
    · intro hj
      obtain ⟨a,_,rfl⟩:=mem_map.mp hj
      exact (E a).2
    · intro hj
      obtain ⟨a,ha⟩:=E.surjective ⟨j,hj⟩
      exact mem_map.mpr ⟨a,mem_univ _,congrArg Subtype.val ha⟩
  · intro I
    apply Subtype.ext
    ext a
    rfl
  · intro E
    ext a
    rfl

lemma ordered_fiber_card {d k:ℕ} (S:UnorderedCoordinates d k):
    Fintype.card {I:Fin k↪Fin d//orderedRange I=S}=k.factorial:=by
  classical
  have h:Fintype.card (Fin k)=Fintype.card (S.1:Set (Fin d)):=by simp [S.2]
  let e:=Fintype.equivOfCardEq h
  rw [Fintype.card_congr (orderedFiberEquiv S),Fintype.card_equiv e,Fintype.card_fin]

theorem ordered_sum_repeat {d k:ℕ} {A:Type*} [AddCommMonoid A] (g:UnorderedCoordinates d k→A):
    ∑ I:Fin k↪Fin d,g (orderedRange I) = k.factorial • ∑ S,g S:=by
  classical
  rw [←Fintype.sum_fiberwise orderedRange (fun I=>g (orderedRange I))]
  have he (S:UnorderedCoordinates d k):
      (∑ I:{I:Fin k↪Fin d//orderedRange I=S},g (orderedRange I.1))=k.factorial • g S:=by
    simp_rw [show ∀ I:{I:Fin k↪Fin d//orderedRange I=S},orderedRange I.1=S from fun I=>I.2,
      sum_const,card_univ,ordered_fiber_card S]
  simp_rw [he,smul_sum]

def unorderedPoly {d k:ℕ} (S:UnorderedCoordinates d k):Space d→ℝ:=coordProduct S.1
lemma unordered_harmonic {d k:ℕ} (S:UnorderedCoordinates d k):SphereHarmonic k (unorderedPoly S):=by
  simpa [unorderedPoly,S.2] using coordProduct_harmonic S.1
lemma actualDistinct_eq_unordered {d k:ℕ} (I:Fin k↪Fin d):
    actualDistinctPoly I=unorderedPoly (orderedRange I):=actualDistinct_eq_coordProduct I

lemma unordered_multiplier_bound {d k:ℕ} (hk:0<k) (S:UnorderedCoordinates d k) (x:Space d):
    ‖harmonicMultiplier k (unorderedPoly S) x‖≤1:=by
  classical
  have h:Fintype.card (Fin k)=Fintype.card (S.1:Set (Fin d)):=by simp [S.2]
  let e:=Fintype.equivOfCardEq h
  let I:Fin k↪Fin d:=((orderedFiberEquiv S).symm e).1
  have hI:orderedRange I=S:=((orderedFiberEquiv S).symm e).2
  simpa [actualDistinct_eq_unordered,hI] using distinct_multiplier_norm_le hk I x

def unorderedOperator {d k:ℕ} (hk:0<k) (S:UnorderedCoordinates d k):L2Space d→L[ℂ]L2Space d:=
  higherScalarCLM k (unorderedPoly S) (unordered_harmonic S).1.smooth.continuous (unordered_multiplier_bound hk S)

lemma higherScalar_congr {d:ℕ} (k:ℕ) {P Q:Space d→ℝ} (h:P=Q)
    (hP:Continuous P) (hQ:Continuous Q)
    (hBdP:∀ x,‖harmonicMultiplier k P x‖≤1) (hBdQ:∀ x,‖harmonicMultiplier k Q x‖≤1):
    higherScalarCLM k P hP hBdP=higherScalarCLM k Q hQ hBdQ:=by
  subst Q;rfl

theorem actual_ordered_l2_repeat {d k:ℕ} (hk:0<k) (f:L2Space d):
    ∑ I:Fin k↪Fin d,‖distinctOperator hk I f‖^2=
      (k.factorial:ℝ)*∑ S:UnorderedCoordinates d k,‖unorderedOperator hk S f‖^2:=by
  have he (I:Fin k↪Fin d):distinctOperator hk I=unorderedOperator hk (orderedRange I):=
    higherScalar_congr k (actualDistinct_eq_unordered I) _ _ _ _
  simp only [he]
  rw [ordered_sum_repeat (fun S:UnorderedCoordinates d k=>‖unorderedOperator hk S f‖^2),nsmul_eq_mul]

lemma higherTrunc_repeat_coordinate {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) {ε:ℝ} (hε:0<ε)
    (x:Space d) (I:Fin k↪Fin d):
    higherTrunc k (actualDistinctPoly (d:=d) (k:=k)) f.f ε x I =
      higherTrunc k unorderedPoly f.f ε x (orderedRange I):=by
  rw [higherTrunc_coordinate hd hk actualDistinct_harmonic f hε x I,
    higherTrunc_coordinate hd hk unordered_harmonic f hε x (orderedRange I),actualDistinct_eq_unordered]

lemma higherPV_repeat_coordinate {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d) (I:Fin k↪Fin d):
    higherPV k (actualDistinctPoly (d:=d) (k:=k)) f.f x I =
      higherPV k unorderedPoly f.f x (orderedRange I):=by
  rw [higherPV_eq_true hd hk actualDistinct_harmonic f x,higherPV_eq_true hd hk unordered_harmonic f x]
  change (physicalScalarPV k (actualDistinctPoly I) _ x).re=(physicalScalarPV k (unorderedPoly (orderedRange I)) _ x).re
  rw [actualDistinct_eq_unordered]

lemma actual_ordered_norm_repeat {d k:ℕ} (v:EuclideanSpace ℝ (Fin k↪Fin d))
    (w:EuclideanSpace ℝ (UnorderedCoordinates d k)) (h:∀ I,v I=w (orderedRange I)):
    ‖v‖=Real.sqrt (k.factorial:ℝ)*‖w‖:=by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp only [h]
  rw [ordered_sum_repeat (fun S:UnorderedCoordinates d k=>‖w S‖^2),nsmul_eq_mul,Real.sqrt_mul (Nat.cast_nonneg _)]

theorem actual_ordered_pv_repeat {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d):
    higherV k (actualDistinctPoly (d:=d) (k:=k)) f.f x=
      ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))*higherV k (unorderedPoly (d:=d) (k:=k)) f.f x:=by
  unfold higherV
  rw [actual_ordered_norm_repeat _ _ (higherPV_repeat_coordinate hd hk f x),ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem actual_ordered_M_repeat {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d):
    higherM k (actualDistinctPoly (d:=d) (k:=k)) f.f x=
      ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))*higherM k (unorderedPoly (d:=d) (k:=k)) f.f x:=by
  unfold higherM
  rw [ENNReal.mul_iSup]
  congr 1
  funext ε
  rw [actual_ordered_norm_repeat _ _ (higherTrunc_repeat_coordinate hd hk f ε.2 x),ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

theorem actual_ordered_sep_repeat {d k:ℕ} (hd:0<d) (hk:0<k) (f:WeakTest d) (x:Space d):
    higherSep k (actualDistinctPoly (d:=d) (k:=k)) f.f x=
      ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))*higherSep k (unorderedPoly (d:=d) (k:=k)) f.f x:=by
  unfold higherSep
  let G:=fun S:UnorderedCoordinates d k=>(⨆ ε:{r:ℝ//0<r},ENNReal.ofReal |higherTrunc k (unorderedPoly (d:=d) (k:=k)) f.f ε.1 x S|)^2
  have hE: (∑ I:Fin k↪Fin d,(⨆ ε:{r:ℝ//0<r},ENNReal.ofReal |higherTrunc k actualDistinctPoly f.f ε.1 x I|)^2)=∑ I:Fin k↪Fin d,G (orderedRange I):=by
    apply sum_congr rfl
    intro I _
    unfold G
    congr 1
    congr 1
    funext ε
    rw [higherTrunc_repeat_coordinate hd hk f ε.2 x I]
  rw [hE,ordered_sum_repeat G,nsmul_eq_mul,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [Real.sqrt_eq_rpow,←ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num)]
  norm_cast

end
end R356.Actual
