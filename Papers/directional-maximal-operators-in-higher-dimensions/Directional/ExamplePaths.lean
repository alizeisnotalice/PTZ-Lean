import Directional.ExampleComparison
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example
attribute [local instance] Classical.propDecidable

lemma prefixC_eq {n:ℕ} {a s:word n} {k:ℕ} (h:PrefixEq a s k):prefixC a k=prefixC s k:=by
  unfold prefixC
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [digit_eq_of_prefix h (Finset.mem_range.mp hj)]
lemma prefixD_eq {n:ℕ} {a s:word n} {k:ℕ} (h:PrefixEq a s k):prefixD a k=prefixD s k:=by
  unfold prefixD
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [digit_eq_of_prefix h (Finset.mem_range.mp hj)]
lemma detW_eq {n:ℕ} {a s:word n} {k:ℕ} (h:PrefixEq a s k) (A B c d:ℝ):
    detW a k A B c d=detW s k A B c d:=by
  unfold detW
  rw [prefixC_eq h,prefixD_eq h]

def nextBit {n:ℕ} (a:word n) {k:ℕ} (hk:k<n) (A B c d:ℝ) (v:Bool):Bool:=
  if hOrd:¬exception c d (rho k) then !(Classical.choose (good_child a hk A B c d hOrd)) else v

def buildPath (n:ℕ) (A B c d:ℝ) (v:Bool):ℕ→word n
  | 0 =>fun _=>false
  | k+1 =>if hk:k<n then Function.update (buildPath n A B c d v k) ⟨k,hk⟩
      (nextBit (buildPath n A B c d v k) hk A B c d v) else buildPath n A B c d v k

lemma buildPath_step {n:ℕ} (A B c d:ℝ) (v:Bool) {k:ℕ} (hk:k<n):
    buildPath n A B c d v (k+1)=Function.update (buildPath n A B c d v k) ⟨k,hk⟩
      (nextBit (buildPath n A B c d v k) hk A B c d v):=by rw [buildPath,dif_pos hk]

lemma buildPath_preserve (n:ℕ) (A B c d:ℝ) (v:Bool) (k:ℕ):
    PrefixEq (buildPath n A B c d v k) (buildPath n A B c d v (k+1)) k:=by
  intro j hj
  rw [buildPath]
  split_ifs with hk
  · rw [Function.update_of_ne (by intro h;have H:=congrArg Fin.val h;change j.val=k at H;omega)]
  · rfl

lemma buildPath_prefix (n:ℕ) (A B c d:ℝ) (v:Bool) {k m:ℕ} (hkm:k ≤ m):
    PrefixEq (buildPath n A B c d v k) (buildPath n A B c d v m) k:=by
  induction m with
  |zero=>
    have he:k=0:=by omega
    subst k
    exact fun _ _=>rfl
  |succ m ih=>
    by_cases he:k=m+1
    · subst k;exact fun _ _=>rfl
    · have hm:k ≤ m:=by omega
      intro j hj
      exact (ih hm j hj).trans (buildPath_preserve n A B c d v m j (by omega))

def finalPath (n:ℕ) (A B c d:ℝ) (v:Bool):word n:=buildPath n A B c d v n

lemma finalPath_bit {n:ℕ} (A B c d:ℝ) (v:Bool) {k:ℕ} (hk:k<n):
    finalPath n A B c d v ⟨k,hk⟩=nextBit (buildPath n A B c d v k) hk A B c d v:=by
  have hp:=buildPath_prefix n A B c d v (k:=k+1) (m:=n) (by omega)
  have H:=hp ⟨k,hk⟩ (by change k<k+1;omega)
  unfold finalPath
  rw [←H,buildPath_step A B c d v hk,Function.update_self]

lemma path_exception_bit {n:ℕ} (A B c d:ℝ) (v:Bool) {k:Fin n}
    (he:exception c d (rho k.val)):finalPath n A B c d v k=v:=by
  have H:=finalPath_bit (n:=n) A B c d v k.isLt
  change finalPath n A B c d v k=_ at H
  rw [H,nextBit,dif_neg (not_not.mpr he)]

lemma path_sibling_good {n:ℕ} (A B c d:ℝ) (v:Bool) {k:ℕ} (hk:k<n)
    (s:word n) (hp:PrefixEq (finalPath n A B c d v) s k)
    (hne:s ⟨k,hk⟩≠finalPath n A B c d v ⟨k,hk⟩)
    (hOrd:¬exception c d (rho k)):
    (2/5)*delta n k*max (|c| *rho k) |d| ≤ |detW s (k+1) A B c d|:=by
  let a:=buildPath n A B c d v k
  let good:=Classical.choose (good_child a hk A B c d hOrd)
  have hs: s ⟨k,hk⟩=good:=by
    have H:=finalPath_bit A B c d v hk
    rw [nextBit,dif_pos hOrd] at H
    change finalPath n A B c d v ⟨k,hk⟩= !good at H
    rw [H] at hne
    cases hg:good <;> cases hab:s ⟨k,hk⟩ <;> simp_all
  have he:PrefixEq (Function.update a ⟨k,hk⟩ good) s (k+1):=by
    intro j hj
    by_cases h:j=⟨k,hk⟩
    · rw [h,Function.update_self,hs]
    · have hval:j.val≠k:=fun H=>h (Fin.ext H)
      rw [Function.update_of_ne h]
      have hj':j.val<k:=by omega
      exact (buildPath_prefix n A B c d v hk.le j hj').trans (hp j hj')
  have H:=Classical.choose_spec (good_child a hk A B c d hOrd)
  change (2/5)*delta n k*max (|c| *rho k) |d| ≤ 
    |detW (Function.update a ⟨k,hk⟩ good) (k+1) A B c d| at H
  rwa [detW_eq he A B c d] at H

def matchesException {n:ℕ} (s:word n) (c d:ℝ) (v:Bool):Prop:=
  ∀ k:Fin n,exception c d (rho k.val) → s k=v

lemma every_word_matches {n:ℕ} (s:word n) (c d:ℝ):∃ v:Bool,matchesException s c d v:=by
  by_cases h:∃ k:Fin n,exception c d (rho k.val)
  · obtain ⟨k,hk⟩:=h
    refine ⟨s k,fun j hj=>?_⟩
    have H:=exceptional_unique rho_pos (fun _ _=>q_scales_sep) hj hk
    exact congrArg s (Fin.ext H)
  · exact ⟨false,fun j hj=>False.elim (h ⟨j,hj⟩)⟩

lemma different_digit_exists {n:ℕ} {a s:word n} (h:s≠a):
    ∃ k:ℕ,∃ hk:k<n,s ⟨k,hk⟩≠a ⟨k,hk⟩:=by
  by_contra! H
  apply h
  funext j
  exact H j.val j.isLt

def firstDiff {n:ℕ} {a s:word n} (h:s≠a):ℕ:=
  Nat.find (different_digit_exists h)
lemma firstDiff_lt {n:ℕ} {a s:word n} (h:s≠a):firstDiff h<n:=
  (Nat.find_spec (different_digit_exists h)).choose
lemma firstDiff_ne {n:ℕ} {a s:word n} (h:s≠a):
    s ⟨firstDiff h,firstDiff_lt h⟩≠a ⟨firstDiff h,firstDiff_lt h⟩:=
  (Nat.find_spec (different_digit_exists h)).choose_spec
lemma firstDiff_prefix {n:ℕ} {a s:word n} (h:s≠a):PrefixEq a s (firstDiff h):=by
  intro j hj
  by_contra! H
  have he:∃ hk:j.val<n,s ⟨j.val,hk⟩≠a ⟨j.val,hk⟩:=⟨j.isLt,fun hh=>H hh.symm⟩
  exact (Nat.find_min (different_digit_exists h) hj) he

lemma firstDiff_nonexception {n:ℕ} (A B c d:ℝ) (v:Bool)
    (s:word n) (hs:matchesException s c d v)
    (hne:s≠finalPath n A B c d v):
    ¬exception c d (rho (firstDiff hne)):=by
  intro h
  let k:Fin n:=⟨firstDiff hne,firstDiff_lt hne⟩
  have H:finalPath n A B c d v k=v:=path_exception_bit A B c d v h
  exact firstDiff_ne hne ((hs k h).trans H.symm)

end Example
end
end Directional
