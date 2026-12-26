import Directional.ActualComplexityNorm
namespace Directional
open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

def signCoord (s:Bool):ℝ:=if s then 1 else -1
lemma signCoord_sq (s:Bool):signCoord s*signCoord s=1:=by cases s<;>norm_num [signCoord]
lemma signCoord_abs (s:Bool):|signCoord s| =1:=by cases s<;>norm_num [signCoord]
lemma signCoord_ne_zero (s:Bool):signCoord s≠0:=by intro H;simpa [H] using signCoord_abs s

def reflectAxes (s:Fin d→Bool):EVec d≃ₗ[ℝ]EVec d where
  toFun x:=(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i=>signCoord (s i)*x i)
  invFun x:=(EuclideanSpace.equiv (Fin d) ℝ).symm (fun i=>signCoord (s i)*x i)
  map_add' x y:=by ext i;change signCoord (s i)*(x i+y i)=signCoord (s i)*x i+signCoord (s i)*y i;ring
  map_smul' a x:=by ext i;change signCoord (s i)*(a*x i)=a*(signCoord (s i)*x i);ring
  left_inv x:=by ext i;change signCoord (s i)*(signCoord (s i)*x i)=x i;rw [←mul_assoc,signCoord_sq,one_mul]
  right_inv x:=by ext i;change signCoord (s i)*(signCoord (s i)*x i)=x i;rw [←mul_assoc,signCoord_sq,one_mul]

lemma reflectAxes_apply (s:Fin d→Bool)(x:EVec d)(i:Fin d):
    reflectAxes s x i=signCoord (s i)*x i:=rfl
lemma reflectAxes_abs (s:Fin d→Bool)(x:EVec d)(i:Fin d):
    |coordForm i (reflectAxes s x)| =|coordForm i x|:=by
  change |signCoord (s i)*x i| =|x i|
  rw [abs_mul,signCoord_abs,one_mul]
lemma reflectAxes_ratio_abs (s:Fin d→Bool)(x:EVec d)(i j:Fin d):
    |coordForm j (reflectAxes s x)/coordForm i (reflectAxes s x)| =
      |coordForm j x/coordForm i x|:=by rw [abs_div,abs_div,reflectAxes_abs,reflectAxes_abs]
lemma reflectAxes_coord_nonzero (s:Fin d→Bool)(x:EVec d)(i:Fin d):
    coordForm i (reflectAxes s x)≠0↔coordForm i x≠0:=by
  change signCoord (s i)*x i≠0↔x i≠0
  simp [signCoord_ne_zero]

def orthantPart (S:Set (EVec d))(s:Fin d→Bool):Set (EVec d):=
  {x∈S|∀ i,0<signCoord (s i)*x i}

lemma orthant_image_positive (S:Set (EVec d))(s:Fin d→Bool):
    ∀ x∈reflectAxes s '' orthantPart S s,∀ i:Fin d,0<x i:=by
  rintro _ ⟨x,hx,rfl⟩ i
  exact hx.2 i

lemma image_ratioSlice_reflection (S:Set (EVec d))(s:Fin d→Bool)(i j:Fin d)(l:ℤ):
    reflectAxes s '' ratioSlice (coordForm i) (coordForm j) l S=
      ratioSlice (coordForm i) (coordForm j) l (reflectAxes s '' S):=by
  ext x;constructor
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,hu.1,rfl⟩,(reflectAxes_coord_nonzero s u i).mpr hu.2.1,?_⟩
    rw [reflectAxes_ratio_abs]
    exact hu.2.2
  · rintro ⟨⟨u,hu,rfl⟩,hn,hlo,hhi⟩
    rw [reflectAxes_ratio_abs] at hlo hhi
    exact ⟨u,⟨hu,(reflectAxes_coord_nonzero s u i).mp hn,hlo,hhi⟩,rfl⟩

theorem actual_axis_sign_cover (S:Set (EVec d)):
    S=(⋃ i:Fin d,coordinateZero coordForm i S)∪⋃ s:Fin d→Bool,orthantPart S s:=by
  classical
  ext x;constructor
  · intro hx
    by_cases h0:∃ i:Fin d,x i=0
    · obtain ⟨i,hi⟩:=h0
      exact Or.inl (mem_iUnion.mpr ⟨i,hx,hi⟩)
    · push_neg at h0
      let s:Fin d→Bool:=fun i=>decide (0<x i)
      apply Or.inr
      refine mem_iUnion.mpr ⟨s,hx,?_⟩
      intro i
      by_cases hp:0<x i
      · simp [s,signCoord,hp]
      · have hn:x i<0:=lt_of_le_of_ne (le_of_not_gt hp) (h0 i)
        simpa [s,signCoord,hp] using hn
  · rintro (hx|hx)
    · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact hi.1
    · obtain ⟨s,hs⟩:=mem_iUnion.mp hx;exact hs.1

theorem actual_finiteStrong_union {I:Type*}(J:Finset I)(F:I→Set (EVec d)){p C:ℝ}
    (hp:1<p)(hC:1≤C)(hFc:∀ i∈J,(F i).Countable)
    (hF:∀ i∈J,StrongEnergy (lineMax (F i)) volume p C):
    StrongEnergy (lineMax (⋃ i∈J,F i)) volume p ((2:ℝ)^J.card*C):=by
  classical
  induction J using Finset.induction_on with
  |empty=>
    have he:(⋃ i∈(∅:Finset I),F i)=∅:=by simp
    rw [he,Finset.card_empty,pow_zero,one_mul]
    intro f hf hfE
    have H:lineMax (∅:Set (EVec d)) f=(fun _=>0):=by funext x;unfold lineMax;simp
    rw [H]
    exact ⟨aemeasurable_const,by simp [ENNReal.zero_rpow_of_pos (show 0<p by linarith)]⟩
  |insert a J ha ih=>
    have h1:=ih (fun i hi=>hFc i (Finset.mem_insert_of_mem hi)) (fun i hi=>hF i (Finset.mem_insert_of_mem hi))
    have hCc:1≤(2:ℝ)^J.card*C:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC
    have hD:C≤(2:ℝ)^J.card*C:=by
      nth_rw 1 [←one_mul C];exact mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num)) (by linarith)
    have h0:=actual_strong_line_const_mono (F a) (by linarith) (by linarith) hD (hF a (Finset.mem_insert_self ..))
    have hc:(⋃ i∈J,F i).Countable:=J.finite_toSet.countable.biUnion (fun i hi=>hFc i (Finset.mem_insert_of_mem hi))
    have hU:=actual_strong_line_union (F a) (⋃ i∈J,F i) (hFc a (Finset.mem_insert_self ..)) hc hp hCc h0 h1
    have he:(⋃ i∈insert a J,F i)=F a∪⋃ i∈J,F i:=by ext x;simp [Finset.mem_insert,or_and_right,exists_or]
    rw [he,Finset.card_insert_of_notMem ha,pow_succ]
    rw [show (2:ℝ)^J.card*2*C=2*((2:ℝ)^J.card*C) by ring]
    exact hU

/-- Finite positive-orthant multiplier localization, as used in §6.
The ratio without absolute values agrees with the literal slices on
strictly positive points, so the interface keeps the exact dyadic indices. -/
def FinitePositiveLocalization (d:ℕ)(p K:ℝ):Prop:=
  ∀ S:Set (EVec d),S.Finite→(∀ u∈S,∀ i:Fin d,0<u i)→∀ C:ℝ,1≤C→
    (∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l S)) volume p C)→
    StrongEnergy (lineMax S) volume p (K*C)

/-- Reflection and coordinate-zero partition turn the actual positive
orthant estimate into the full standard-coordinate estimate without
altering the geometry of line averages. -/
theorem finiteLocalization_of_positive {p K:ℝ}(hp:1<p)(hK:1≤K)
    (hLoc:FinitePositiveLocalization d p K):
    FiniteLocalization d p ((2:ℝ)^(d+2^d+1)*K):=by
  classical
  intro S hSf C hC hzero hslice
  let B:=K*C
  have hB:1≤B:=one_le_mul_of_one_le_of_one_le hK hC
  have hCB:C≤B:=by dsimp [B];nth_rw 1 [←one_mul C];exact mul_le_mul_of_nonneg_right hK (by linarith)
  have hZ:∀ i:Fin d,StrongEnergy (lineMax (coordinateZero coordForm i S)) volume p B:=
    fun i=>actual_strong_line_const_mono _ (by linarith) (by linarith) hCB (hzero i)
  have hP:∀ s:Fin d→Bool,StrongEnergy (lineMax (orthantPart S s)) volume p B:=by
    intro s
    let T:=orthantPart S s
    let U:=reflectAxes s
    have hTS:T⊆S:=fun _ hu=>hu.1
    have hTc:T.Finite:=hSf.subset hTS
    have hUF:(U '' T).Finite:=hTc.image U
    have hUp:∀ u∈U '' T,∀ i:Fin d,0<u i:=orthant_image_positive S s
    have hUslice:∀ i j:Fin d,i<j→∀ l:ℤ,StrongEnergy (lineMax (ratioSlice (coordForm i) (coordForm j) l (U '' T))) volume p C:=by
      intro i j hij l
      have he:U '' ratioSlice (coordForm i) (coordForm j) l T=ratioSlice (coordForm i) (coordForm j) l (U '' T):=
        image_ratioSlice_reflection T s i j l
      rw [←he]
      have hsub:ratioSlice (coordForm i) (coordForm j) l T⊆ratioSlice (coordForm i) (coordForm j) l S:=fun _ hu=>⟨hTS hu.1,hu.2⟩
      exact actual_strong_line_image_equiv U _ (actual_strong_line_subset hsub
        (hTc.countable.mono (fun _ hu=>hu.1)) (by linarith) (hslice i j hij l))
    exact actual_strong_line_conjugation U T volume volume (hLoc _ hUF hUp C hC hUslice)
  have hZc:(⋃ i:Fin d,coordinateZero coordForm i S).Countable:=
    countable_iUnion (fun i=>hSf.countable.mono (fun _ hu=>hu.1))
  have hPc:(⋃ s:Fin d→Bool,orthantPart S s).Countable:=
    countable_iUnion (fun s=>hSf.countable.mono (fun _ hu=>hu.1))
  have hZU:StrongEnergy (lineMax (⋃ i:Fin d,coordinateZero coordForm i S)) volume p ((2:ℝ)^d*B):=by
    have H:=actual_finiteStrong_union (Finset.univ:Finset (Fin d)) (fun i=>coordinateZero coordForm i S)
      hp hB (fun i _=>hSf.countable.mono (fun _ hu=>hu.1)) (fun i _=>hZ i)
    simpa using H
  have hPU:StrongEnergy (lineMax (⋃ s:Fin d→Bool,orthantPart S s)) volume p ((2:ℝ)^(2^d:ℕ)*B):=by
    have H:=actual_finiteStrong_union (Finset.univ:Finset (Fin d→Bool)) (fun s=>orthantPart S s)
      hp hB (fun s _=>hSf.countable.mono (fun _ hu=>hu.1)) (fun s _=>hP s)
    simpa [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using H
  let L:ℝ:=(2:ℝ)^(d+2^d:ℕ)*B
  have hL:1≤L:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  have hZL:(2:ℝ)^d*B≤L:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right d (2^d))) (by linarith)
  have hPL:(2:ℝ)^(2^d:ℕ)*B≤L:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left (2^d) d)) (by linarith)
  rw [actual_axis_sign_cover S]
  have H:=actual_strong_line_union _ _ hZc hPc hp hL
    (actual_strong_line_const_mono _ (by linarith) (by positivity) hZL hZU)
    (actual_strong_line_const_mono _ (by linarith) (by positivity) hPL hPU)
  rw [show ((2:ℝ)^(d+2^d+1)*K)*C=2*L by unfold L B;rw [pow_succ];ring]
  exact H
end
end Directional
