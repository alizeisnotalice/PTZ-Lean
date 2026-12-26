import R339.CSWZThinning
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def LiteralGridKatzTao {d:ℕ}(δ t C:ℝ)(J:ℕ)(P:Finset (Param d)):Prop:=
  ∀i≤J,∀v:Lattice d,(projectionCoverCount δ (P.filter fun x=>x∈gridCell (dyScale i) v):ℝ)≤C*(dyScale i/δ)^t

lemma thin_coarse_count_bound {d B n j i:ℕ}(hij:i≤j)(hj:j≤n)
    {P Q:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(hQP:Q⊆P)
    (hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val))(u:Param d):
    ((Q.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤(cubeParent B j P).card/(cubeParent B i P).card:=by
  let V:=Q.filter fun x=>snap (baseScale B i) x=u
  have hf:Set.InjOn (snap (baseScale B j)) (V:Set (Param d)):=by
    intro x hx y hy h
    exact congrArg Subtype.val (hInj (a₁:=⟨x,(Finset.mem_filter.mp hx).1⟩) (a₂:=⟨y,(Finset.mem_filter.mp hy).1⟩) h)
  have hSub:V.image (snap (baseScale B j))⊆descendants B i j P u:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hxQ,hxu⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hQP hxQ),by rw [snap_base_nested hij];exact hxu⟩
  have H:((descendants B i j P u).card:ℝ)≤(cubeParent B j P).card/(cubeParent B i P).card:=by
    by_cases hu:u∈cubeParent B i P
    · exact (descendant_ratio hPg hU hij hj hu).le
    · rw [descendants_eq_empty_of_notparent hij P hu,Finset.card_empty,Nat.cast_zero];positivity
  change (V.card:ℝ)≤_
  rw [←Finset.card_image_of_injOn hf]
  exact (show ((V.image (snap (baseScale B j))).card:ℝ)≤_ by exact_mod_cast Finset.card_le_card hSub).trans H
lemma thin_coarse_singleton {d B j i:ℕ}(hji:j ≤ i){Q:Finset (Param d)}
    (hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val))(u:Param d):
    (Q.filter fun x=>snap (baseScale B i) x=u).card≤1:=by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxQ,hxu⟩:=Finset.mem_filter.mp hx
  obtain ⟨hyQ,hyu⟩:=Finset.mem_filter.mp hy
  have H:snap (baseScale B j) x=snap (baseScale B j) y:=by rw [←snap_base_nested hji x,←snap_base_nested hji y,hxu,hyu]
  exact congrArg Subtype.val (hInj (a₁:=⟨x,hxQ⟩) (a₂:=⟨y,hyQ⟩) H)

lemma thin_uniform_block_KT {d B n j:ℕ}{P Q:Finset (Param d)}(hj:j≤n)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(hQP:Q⊆P)
    (hQcard:Q.card=(cubeParent B j P).card)
    (hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val))
    {t C A:ℝ}(ht:0≤t)(hC:1≤C)(hA:1≤A)
    (hF:LiteralGridFrostman (baseScale B n) t C (B*n) P)
    (hQupper:(Q.card:ℝ)≤A*(baseScale B n)^(-t)):
    ∀i≤n,∀u:Param d,((Q.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤C*A*(baseScale B i/baseScale B n)^t:=by
  intro i hi u
  let r:=baseScale B i
  let δ:=baseScale B n
  have hr:=baseScale_pos B i
  have hδ:=baseScale_pos B n
  have hP:=cubeUniform_nonempty hU
  have hDen:0<(cubeParent B i P).card:=parentCard_pos P hP
  have hDenR:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast hDen
  by_cases hij:i≤j
  · have H:=thin_coarse_count_bound hij hj hPg hU hQP hInj u
    rw [←hQcard] at H
    have hLow:=uniform_frostman_coarse_count hPg hU (by linarith) hF hi
    have hRat:(Q.card:ℝ)/(cubeParent B i P).card≤(Q.card:ℝ)*(C*r^t):=by
      apply (div_le_iff₀ hDenR).mpr
      nlinarith [mul_le_mul_of_nonneg_left hLow (Nat.cast_nonneg Q.card)]
    exact (H.trans hRat).trans (calc
      _≤(A*δ^(-t))*(C*r^t):=mul_le_mul_of_nonneg_right hQupper (mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _))
      _=_:=by rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv];ring)
  · have H:((Q.filter fun x=>snap r x=u).card:ℝ)≤1:=by exact_mod_cast thin_coarse_singleton (le_of_not_ge hij) hInj u
    have hRatio:1≤r/δ:=(le_div_iff₀ hδ).mpr (by simpa using baseScale_monotone hi)
    have hRpow:1≤(r/δ)^t:=Real.one_le_rpow hRatio ht
    exact H.trans (by nlinarith [mul_le_mul hC hA (by norm_num) (by linarith),mul_le_mul_of_nonneg_right (show 1≤C*A by nlinarith) (show 0≤(r/δ)^t by positivity)])

lemma floor_block_scale {B i:ℕ}(hB:0<B):dyScale i≤baseScale B (i/B)∧baseScale B (i/B)≤(2:ℝ)^B*dyScale i:=by
  have h1:B*(i/B) ≤ i := by simpa [Nat.mul_comm] using Nat.div_mul_le_self i B
  have h2:i≤B*(i/B+1):=by
    have H:=Nat.mod_add_div i B
    have Hmod:=Nat.mod_lt i hB
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨dyScale_le _ _ h1,?_⟩
  rw [←baseScale_succ_mul B (i/B)]
  exact mul_le_mul_of_nonneg_left (dyScale_le i (B*(i/B+1)) h2) (by positivity)
lemma block_KT_to_literal {d B n:ℕ}(hB:0<B){Q:Finset (Param d)}(hQg:GridPoints (baseScale B n) Q)
    {t C:ℝ}(ht:0≤t)(hC:0≤C)
    (hBlock:∀i≤n,∀u:Param d,((Q.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤C*(baseScale B i/baseScale B n)^t):
    LiteralGridKatzTao (baseScale B n) t (C*((2:ℝ)^B)^t) (B*n) Q:=by
  intro i hi u
  let j:=i/B
  have hj:j≤n:=Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hi)
  let r:=dyScale i
  let δ:=baseScale B n
  let R:=baseScale B j
  have hRj:=floor_block_scale (i:=i) hB
  let v:=snap R (gridCenter r u)
  have hSub:Q.filter (fun x=>x∈gridCell r u)⊆Q.filter (fun x=>snap R x=v):=by
    intro x hx
    obtain ⟨hxQ,hxC⟩:=Finset.mem_filter.mp hx
    have hxEq:snap r x=gridCenter r u:=by unfold snap;rw [(gridCell_iff (dyScale_pos i) _ _).mp hxC]
    have hLe:B*j ≤ i := by dsimp [j];simpa [Nat.mul_comm] using Nat.div_mul_le_self i B
    have he:snap R (snap r x)=snap R x:=snap_nested hLe x
    exact Finset.mem_filter.mpr ⟨hxQ,by dsimp [v];rw [←hxEq,he]⟩
  rw [gridPoint_card (baseScale_pos B n) (gridPoint_subset hQg (Finset.filter_subset _ _))]
  calc
    _≤((Q.filter fun x=>snap R x=v).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _≤C*(R/δ)^t:=hBlock j hj v
    _≤C*(((2:ℝ)^B*r)/δ)^t:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (baseScale_pos B j).le (baseScale_pos B n).le) (div_le_div_of_nonneg_right hRj.2 (baseScale_pos B n).le) ht) hC
    _=_:=by rw [mul_div_assoc,Real.mul_rpow (by positivity) (by exact div_nonneg (dyScale_pos i).le (baseScale_pos B n).le)];ring

/-- A genuine deterministic thinning of a cube-uniform Frostman set
at any target cardinality A0 up to δ^{-t}. The output retains at
least A0 actual fine grid points and satisfies the all-dyadic-scale
Katz–Tao count with only fixed block/ambient constant loss. -/
theorem uniform_frostman_to_KatzTao {d B n:ℕ}(hB:0<B){P:Finset (Param d)}
    (hP:P.Nonempty)(hPg:GridPoints (baseScale B n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1)
    (hU:CubeUniform B n P){t C:ℝ}(ht:0≤t)(hC:1≤C)
    (hF:LiteralGridFrostman (baseScale B n) t C (B*n) P)
    {A0:ℕ}(hA:0<A0)(hAP:A0≤P.card)(hAr:(A0:ℝ)≤(baseScale B n)^(-t)):
    ∃Q⊆P,A0≤Q.card∧(Q.card:ℝ)≤((2:ℝ)^B)^d*(baseScale B n)^(-t)∧
      LiteralGridKatzTao (baseScale B n) t (C*((2:ℝ)^B)^d*((2:ℝ)^B)^t) (B*n) Q:=by
  obtain ⟨j,hj,hjA,hjUpper⟩:=find_coarse_count hP hPg hHalf hA hAP
  obtain ⟨Q,hQP,hQcard,hQparent,hInj⟩:=one_per_coarse_cube (B:=B) (j:=j) P
  have hUpper:(Q.card:ℝ)≤((2:ℝ)^B)^d*(baseScale B n)^(-t):=by
    rw [hQcard]
    exact (show ((cubeParent B j P).card:ℝ)≤((2:ℝ)^B)^d*(A0:ℝ) by exact_mod_cast hjUpper).trans (mul_le_mul_of_nonneg_left hAr (by positivity))
  have hA1:1≤((2:ℝ)^B)^d:=one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨Q,hQP,by rwa [hQcard],hUpper,?_⟩
  have H:=thin_uniform_block_KT hj hPg hU hQP hQcard hInj ht hC hA1 hF hUpper
  exact block_KT_to_literal hB (gridPoint_subset hPg hQP) ht (by positivity) H
end
end R339.CSWZ
