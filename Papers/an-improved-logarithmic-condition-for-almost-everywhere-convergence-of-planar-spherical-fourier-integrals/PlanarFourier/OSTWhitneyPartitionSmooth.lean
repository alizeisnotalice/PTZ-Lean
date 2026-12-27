import PlanarFourier.WhitneyClasses
import PlanarFourier.DyadicNesting
import PlanarFourier.OSTModelRoot
import Mathlib.Topology.Algebra.InfiniteSum.Order

/- Canonical consolidated source component: PlanarFourier.WhitneyClassification -/


namespace PlanarFourier.OST
open Set
open scoped Classical
noncomputable section

def leftGap (a:ℝ)(J:Dyadic):ℝ := (J.lo-a)/J.len
def rightGap (b:ℝ)(J:Dyadic):ℝ := (b-J.hi)/J.len

lemma leftGap_mul (a:ℝ)(J:Dyadic):leftGap a J*J.len=J.lo-a:=
  div_mul_cancel₀ _ J.len_ne_zero
lemma rightGap_mul (b:ℝ)(J:Dyadic):rightGap b J*J.len=b-J.hi:=
  div_mul_cancel₀ _ J.len_ne_zero

lemma leftGap_ne_int {a:ℝ}(ha:OffDyadic a)(J:Dyadic)(k:ℤ):leftGap a J≠ (k:ℝ):=by
  intro h
  apply ha (J.translate (-k))
  rw [Dyadic.translate_lo]
  have H:=leftGap_mul a J
  rw [h] at H
  push_cast
  linarith
lemma rightGap_ne_int {b:ℝ}(hb:OffDyadic b)(J:Dyadic)(k:ℤ):rightGap b J≠ (k:ℝ):=by
  intro h
  apply hb (J.translate (k+1))
  rw [Dyadic.translate_lo]
  have H:=rightGap_mul b J
  rw [h,J.hi_eq_lo_add] at H
  push_cast
  linarith

lemma whitneyGood_gap (a b:ℝ)(J:Dyadic):
    whitneyGood a b J↔1≤leftGap a J∧1≤rightGap b J:=by
  unfold whitneyGood leftGap rightGap
  rw [le_div_iff₀ J.len_pos,le_div_iff₀ J.len_pos]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

lemma parentWhitney_gap (a b:ℝ)(J:Dyadic):
    whitneyGood a b J.parent ↔
      (if J.right then 3≤leftGap a J∧2≤rightGap b J
       else 2≤leftGap a J∧3≤rightGap b J):=by
  unfold whitneyGood
  rw [J.parent_lower,J.parent_upper,J.len_parent]
  cases h:J.right <;> simp [h,leftGap,rightGap,le_div_iff₀ J.len_pos] <;>
    constructor <;> intro h' <;> constructor <;> linarith [h'.1,h'.2]

def gapSelector (ρ:TreeClass)(J:Dyadic)(u v:ℝ):Prop :=
  J.right=rawRight ρ ∧ (rawM ρ:ℝ)<u ∧
  (rawType ρ=3 ∨ u≤ (rawM ρ:ℝ)+1) ∧
  (rawN ρ:ℝ)≤v ∧
  (rawType ρ=2 ∨ v<(rawN ρ:ℝ)+1)


lemma lowerFinite_gap (J:Dyadic)(m:ℕ)(a:ℝ):
    a∈ (J.translate (-(m:ℤ)-1)).cell↔ (m:ℝ)<leftGap a J∧leftGap a J≤ (m:ℝ)+1:=by
  unfold Dyadic.cell leftGap
  rw [mem_Ico,Dyadic.translate_lo,Dyadic.translate_hi,J.hi_eq_lo_add,lt_div_iff₀ J.len_pos,div_le_iff₀ J.len_pos]
  push_cast
  constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
lemma lowerInfinite_gap (J:Dyadic)(m:ℕ)(a:ℝ):
    a<(J.translate (-(m:ℤ)-1)).hi↔ (m:ℝ)<leftGap a J:=by
  unfold leftGap
  rw [Dyadic.translate_hi,J.hi_eq_lo_add,lt_div_iff₀ J.len_pos]
  push_cast
  constructor <;> intro H <;> linarith
lemma upperFinite_gap (J:Dyadic)(m:ℕ)(b:ℝ):
    b∈ (J.translate ((m:ℤ)+1)).cell↔ (m:ℝ)≤rightGap b J∧rightGap b J<(m:ℝ)+1:=by
  unfold Dyadic.cell rightGap
  rw [mem_Ico,Dyadic.translate_lo,Dyadic.translate_hi,J.hi_eq_lo_add,le_div_iff₀ J.len_pos,div_lt_iff₀ J.len_pos]
  push_cast
  constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
lemma upperInfinite_gap (J:Dyadic)(m:ℕ)(b:ℝ):
    (J.translate ((m:ℤ)+1)).lo≤b↔ (m:ℝ)≤rightGap b J:=by
  unfold rightGap
  rw [Dyadic.translate_lo,J.hi_eq_lo_add,le_div_iff₀ J.len_pos]
  push_cast
  constructor <;> intro H <;> linarith

lemma classSelector_gap (ρ:TreeClass)(J:Dyadic)(a b:ℝ):
    classSelector ρ J a b↔gapSelector ρ J (leftGap a J) (rightGap b J):=by
  unfold classSelector gapSelector
  have hL:(if rawType ρ=3 then a<(J.translate (-(rawM ρ:ℤ)-1)).hi
      else a∈(J.translate (-(rawM ρ:ℤ)-1)).cell)↔
      (rawM ρ:ℝ)<leftGap a J∧(rawType ρ=3∨leftGap a J≤(rawM ρ:ℝ)+1):=by
    by_cases h:rawType ρ=3
    · rw [if_pos h,lowerInfinite_gap]
      simp [h]
    · rw [if_neg h,lowerFinite_gap]
      simp [h]
  have hU:(if rawType ρ=2 then (J.translate ((rawN ρ:ℤ)+1)).lo≤b
      else b∈(J.translate ((rawN ρ:ℤ)+1)).cell)↔
      (rawN ρ:ℝ)≤rightGap b J∧(rawType ρ=2∨rightGap b J<(rawN ρ:ℝ)+1):=by
    by_cases h:rawType ρ=2
    · rw [if_pos h,upperInfinite_gap]
      simp [h]
    · rw [if_neg h,upperFinite_gap]
      simp [h]
  rw [hL,hU]
  tauto

lemma gapSelector_unique (J:Dyadic)(u v:ℝ){ρ σ:TreeClass}
    (hρ:gapSelector ρ J u v)(hσ:gapSelector σ J u v):ρ=σ:=by
  fin_cases ρ <;> fin_cases σ <;> norm_num [gapSelector,rawType,rawM,rawN,rawRight] at hρ hσ ⊢
  all_goals
    first | rfl | (
      rcases hρ with ⟨hside,hρ'⟩
      rcases hσ with ⟨hside',hσ'⟩
      first
      | (rw [hside] at hside'; contradiction)
      | (
        rcases hρ' with ⟨ha,hb⟩
        rcases hσ' with ⟨hc,hd⟩
        try rcases hb with ⟨hb,he⟩
        try rcases hd with ⟨hd,hf⟩
        try rcases he with ⟨he,hg⟩
        try rcases hf with ⟨hf,hh⟩
        linarith))

/-- Exact ten-class partition, including all one-sided branches. -/
theorem whitney_class_partition {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(J:Dyadic):
    whitneyCell a b J ↔ ∃! ρ:TreeClass,classSelector ρ J a b:=by
  let u:=leftGap a J
  let v:=rightGap b J
  have hu1:u≠1:=by simpa [u] using leftGap_ne_int ha J (1:ℤ)
  have hu2:u≠2:=by simpa [u] using leftGap_ne_int ha J (2:ℤ)
  have hu3:u≠3:=by simpa [u] using leftGap_ne_int ha J (3:ℤ)
  have hu4:u≠4:=by simpa [u] using leftGap_ne_int ha J (4:ℤ)
  have hv1:v≠1:=by simpa [v] using rightGap_ne_int hb J (1:ℤ)
  have hv2:v≠2:=by simpa [v] using rightGap_ne_int hb J (2:ℤ)
  have hv3:v≠3:=by simpa [v] using rightGap_ne_int hb J (3:ℤ)
  unfold whitneyCell
  rw [parentWhitney_gap,whitneyGood_gap]
  simp_rw [classSelector_gap]
  change (1≤u∧1≤v)∧¬ (if J.right then 3≤u∧2≤v else 2≤u∧3≤v)↔
      ∃!ρ:TreeClass,gapSelector ρ J u v
  constructor
  · rintro ⟨⟨hu,hv⟩,hm⟩
    have U:1<u:=lt_of_le_of_ne hu (Ne.symm hu1)
    have V:1<v:=lt_of_le_of_ne hv (Ne.symm hv1)
    have hex:∃ρ:TreeClass,gapSelector ρ J u v:=by
      cases h:J.right
      · simp only [h,Bool.false_eq_true,if_false] at hm
        by_cases H:u<2
        · exact ⟨4,by
            have ht:rawType (4:TreeClass)=2:=by decide
            have hm:rawM (4:TreeClass)=1:=by decide
            have hn:rawN (4:TreeClass)=1:=by decide
            have hs:rawRight (4:TreeClass)=false:=by decide
            norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
        · have H2:2<u:=lt_of_le_of_ne (le_of_not_gt H) (Ne.symm hu2)
          have HV:v<3:=lt_of_not_ge (fun hv3=>hm ⟨H2.le,hv3⟩)
          by_cases H3:u<3
          · by_cases V2:v<2
            · exact ⟨0,by
                have ht:rawType (0:TreeClass)=1:=by decide
                have hm:rawM (0:TreeClass)=2:=by decide
                have hn:rawN (0:TreeClass)=1:=by decide
                have hs:rawRight (0:TreeClass)=false:=by decide
                norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
            · exact ⟨1,by
                have ht:rawType (1:TreeClass)=1:=by decide
                have hm:rawM (1:TreeClass)=2:=by decide
                have hn:rawN (1:TreeClass)=2:=by decide
                have hs:rawRight (1:TreeClass)=false:=by decide
                norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
          · have HU3:3<u:=lt_of_le_of_ne (le_of_not_gt H3) (Ne.symm hu3)
            by_cases H4:u<4
            · by_cases V2:v<2
              · exact ⟨2,by
                  have ht:rawType (2:TreeClass)=1:=by decide
                  have hm:rawM (2:TreeClass)=3:=by decide
                  have hn:rawN (2:TreeClass)=1:=by decide
                  have hs:rawRight (2:TreeClass)=false:=by decide
                  norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
              · exact ⟨3,by
                  have ht:rawType (3:TreeClass)=1:=by decide
                  have hm:rawM (3:TreeClass)=3:=by decide
                  have hn:rawN (3:TreeClass)=2:=by decide
                  have hs:rawRight (3:TreeClass)=false:=by decide
                  norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
            · have HU4:4<u:=lt_of_le_of_ne (le_of_not_gt H4) (Ne.symm hu4)
              by_cases V2:v<2
              · exact ⟨7,by
                  have ht:rawType (7:TreeClass)=3:=by decide
                  have hm:rawM (7:TreeClass)=4:=by decide
                  have hn:rawN (7:TreeClass)=1:=by decide
                  have hs:rawRight (7:TreeClass)=false:=by decide
                  norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
              · exact ⟨9,by
                  have ht:rawType (9:TreeClass)=3:=by decide
                  have hm:rawM (9:TreeClass)=4:=by decide
                  have hn:rawN (9:TreeClass)=2:=by decide
                  have hs:rawRight (9:TreeClass)=false:=by decide
                  norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
      · simp only [h,if_true] at hm
        by_cases H:u<2
        · exact ⟨5,by
            have ht:rawType (5:TreeClass)=2:=by decide
            have hm:rawM (5:TreeClass)=1:=by decide
            have hn:rawN (5:TreeClass)=1:=by decide
            have hs:rawRight (5:TreeClass)=true:=by decide
            norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
        · have HU2:2<u:=lt_of_le_of_ne (le_of_not_gt H) (Ne.symm hu2)
          by_cases H3:u<3
          · exact ⟨6,by
              have ht:rawType (6:TreeClass)=2:=by decide
              have hm:rawM (6:TreeClass)=2:=by decide
              have hn:rawN (6:TreeClass)=1:=by decide
              have hs:rawRight (6:TreeClass)=true:=by decide
              norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
          · have HV2:v<2:=lt_of_not_ge (fun hv2=>hm ⟨le_of_not_gt H3,hv2⟩)
            have HU3:3<u:=lt_of_le_of_ne (le_of_not_gt H3) (Ne.symm hu3)
            exact ⟨8,by
                have ht:rawType (8:TreeClass)=3:=by decide
                have hm:rawM (8:TreeClass)=3:=by decide
                have hn:rawN (8:TreeClass)=1:=by decide
                have hs:rawRight (8:TreeClass)=true:=by decide
                norm_num [gapSelector,ht,hm,hn,hs,h] <;> and_intros <;> linarith⟩
    obtain ⟨ρ,hρ⟩:=hex
    exact ⟨ρ,hρ,fun σ hσ=>gapSelector_unique J u v hσ hρ⟩
  · rintro ⟨ρ,hρ,_⟩
    fin_cases ρ <;> norm_num [gapSelector,rawType,rawM,rawN,rawRight] at hρ
    all_goals
      rcases hρ with ⟨hside,hρ'⟩
      rw [hside]
      simp only [Bool.false_eq_true,if_false,if_true]
      rcases hρ' with ⟨hA,hB⟩
      all_goals try rcases hB with ⟨hB,hC⟩
      all_goals try rcases hC with ⟨hC,hD⟩
      constructor
      · exact ⟨by linarith,by linarith⟩
      · rintro ⟨H1,H2⟩
        first | linarith | (apply hu2; linarith) | (apply hu3; linarith) | (apply hu4; linarith)

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.WhitneyCover -/

namespace PlanarFourier.OST
open Set Filter
open scoped Classical Topology
noncomputable section

lemma whitneyGood_of_subset {a b:ℝ}{I J:Dyadic}(h:I.cell⊆J.cell)(hJ:whitneyGood a b J):
    whitneyGood a b I:=by
  have hb:=Dyadic.subset_bounds h
  have hl:=Dyadic.len_le_of_subset h
  unfold whitneyGood at *
  constructor <;> linarith [hb.1,hb.2,hJ.1,hJ.2]
lemma whitneyGood_small_cell {a b x:ℝ}(hx:a<x∧x<b){k:ℤ}
    (h:(2:ℝ)^k< min (x-a) (b-x)/2):
    whitneyGood a b (Dyadic.cellAt k x):=by
  let I:=Dyadic.cellAt k x
  have hm:=Dyadic.mem_cellAt k x
  change I.lo≤x∧x<I.hi at hm
  change I.len< min (x-a) (b-x)/2 at h
  have hh₁:=min_le_left (x-a) (b-x)
  have hh₂:=min_le_right (x-a) (b-x)
  rw [I.hi_eq_lo_add] at hm
  unfold whitneyGood
  rw [I.hi_eq_lo_add]
  constructor <;> linarith [hm.1,hm.2]
lemma exists_good_cell {a b x:ℝ}(hx:a<x∧x<b):
    ∃I:Dyadic,x∈I.cell∧whitneyGood a b I:=by
  have hp:0< min (x-a) (b-x)/2:=by
    apply div_pos
    exact lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    norm_num
  have ht:Tendsto (fun n:ℕ=>(1/2:ℝ)^n) atTop (𝓝 0):=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩:∃n:ℕ,(1/2:ℝ)^n< min (x-a) (b-x)/2:=
    (ht.eventually_lt_const hp).exists
  let k:ℤ:=-(n:ℤ)
  have hk:(2:ℝ)^k< min (x-a) (b-x)/2:=by
    simpa [k,zpow_neg,zpow_natCast,inv_pow] using hn
  exact ⟨Dyadic.cellAt k x,Dyadic.mem_cellAt k x,whitneyGood_small_cell hx hk⟩

lemma ancestor_len (I:Dyadic)(n:ℕ):(I.ancestor n).len=I.len*(2:ℝ)^n:=by
  induction n with
  | zero => simp
  | succ n ih=>rw [Dyadic.ancestor_succ,Dyadic.len_parent,ih,pow_succ];ring
lemma good_len_bound {a b:ℝ}{I:Dyadic}(h:whitneyGood a b I):3*I.len≤b-a:=by
  unfold whitneyGood at h
  rw [I.hi_eq_lo_add] at h
  linarith [h.1,h.2]
lemma ancestor_eventually_notGood (a b:ℝ)(I:Dyadic):
    ∃n:ℕ,¬whitneyGood a b (I.ancestor n):=by
  have ht:Tendsto (fun n:ℕ=>I.len*(2:ℝ)^n) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).const_mul_atTop I.len_pos
  obtain ⟨n,hn⟩:∃n:ℕ,b-a<I.len*(2:ℝ)^n:=(ht.eventually_gt_atTop (b-a)).exists
  refine ⟨n,fun h=>?_⟩
  have H:=good_len_bound h
  rw [ancestor_len] at H
  have hP:0<I.len*(2:ℝ)^n:=mul_pos I.len_pos (by positivity)
  linarith

theorem whitney_cover {a b x:ℝ}(hx:a<x∧x<b):
    ∃I:Dyadic,x∈I.cell∧whitneyCell a b I:=by
  obtain ⟨I,hxI,hI⟩:=exists_good_cell hx
  let k:=Nat.find (ancestor_eventually_notGood a b I)
  have hk:¬whitneyGood a b (I.ancestor k):=Nat.find_spec (ancestor_eventually_notGood a b I)
  have hk0:k≠0:=by intro h;apply hk;simpa [h] using hI
  let n:=k-1
  have hn:n+1=k:=Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
  have hgood:whitneyGood a b (I.ancestor n):=by
    by_contra h
    have H:=Nat.find_min' (ancestor_eventually_notGood a b I) h
    change k≤n at H
    omega
  have hbad:¬whitneyGood a b (I.ancestor n).parent:=by
    rw [←Dyadic.ancestor_succ,hn];exact hk
  exact ⟨I.ancestor n,Dyadic.subset_ancestor I n hxI,⟨hgood,hbad⟩⟩
lemma whitney_cell_inside {a b:ℝ}{I:Dyadic}(h:whitneyGood a b I):
    I.cell⊆Ioo a b:=by
  intro x hx
  exact ⟨lt_of_lt_of_le (by linarith [h.1,I.len_pos]) hx.1,
    hx.2.trans (by linarith [h.2,I.len_pos])⟩
lemma same_scale_of_subset_eq {I J:Dyadic}(h:I.cell⊆J.cell)(hs:I.scale=J.scale):I=J:=by
  by_contra he
  obtain ⟨x,hx⟩:=I.cell_nonempty
  exact Set.disjoint_left.mp (Dyadic.same_scale_disjoint hs he) hx (h hx)
lemma parent_subset_of_proper {I J:Dyadic}(h:I.cell⊆J.cell)(he:I≠J):I.parent.cell⊆J.cell:=by
  have hs:=Dyadic.scale_le_of_subset h
  have hs':I.scale<J.scale:=lt_of_le_of_ne hs (fun hh=>he (same_scale_of_subset_eq h hh))
  have hp:I.parent.scale≤J.scale:=by change I.scale+1≤J.scale;omega
  obtain ⟨x,hx⟩:=I.cell_nonempty
  exact Dyadic.subset_of_nondisjoint_scale_le hp ⟨x,I.subset_parent hx,h hx⟩
lemma whitneyCells_disjoint {a b:ℝ}{I J:Dyadic}(hI:whitneyCell a b I)(hJ:whitneyCell a b J)
    (hne:I≠J):Disjoint I.cell J.cell:=by
  rcases Dyadic.nested_or_disjoint I J with h|h|h
  · exact False.elim (hI.2 (whitneyGood_of_subset (parent_subset_of_proper h hne) hJ.1))
  · exact False.elim (hJ.2 (whitneyGood_of_subset (parent_subset_of_proper h (Ne.symm hne)) hI.1))
  · exact h

/-- Actual countable maximal Whitney partition on the open interval. -/
theorem whitney_partition (a b:ℝ):
    (⋃ I:{I:Dyadic//whitneyCell a b I}, I.1.cell)=Ioo a b:=by
  ext x;constructor
  · intro hx
    obtain ⟨I,hI⟩:=Set.mem_iUnion.mp hx
    exact whitney_cell_inside I.2.1 hI
  · intro hx
    obtain ⟨I,hxI,hI⟩:=whitney_cover hx
    exact Set.mem_iUnion.mpr ⟨⟨I,hI⟩,hxI⟩

def predCell (ρ:TreeClass)(I:Dyadic):Dyadic :=
  if predecessorExponent ρ=-1 then ⟨I.scale-1,2*I.index-1⟩
  else if predecessorExponent ρ=0 then ⟨I.scale,I.index-1⟩
  else ⟨I.scale+1,I.index/2-1⟩
lemma predCell_len (ρ:TreeClass)(I:Dyadic):
    (predCell ρ I).len=(2:ℝ)^(predecessorExponent ρ)*I.len:=by
  fin_cases ρ <;> norm_num [predCell,predecessorExponent,Dyadic.len,zpow_add₀,
    sub_eq_add_neg,(show (2:ℝ)≠0 by norm_num)] <;> ring
lemma predCell_hi {ρ:TreeClass}{I:Dyadic}(h:I.right=rawRight ρ):
    (predCell ρ I).hi=I.lo:=by
  have hm:=Int.emod_add_ediv I.index 2
  have h0:=Int.emod_nonneg I.index (by norm_num: (2:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos I.index (by norm_num: (0:ℤ)<2)
  by_cases he:predecessorExponent ρ=-1
  · unfold predCell;rw [if_pos he]
    simp [Dyadic.hi,Dyadic.lo,Dyadic.len,sub_eq_add_neg,zpow_add₀];ring
  · by_cases hz:predecessorExponent ρ=0
    · unfold predCell;rw [if_neg he,if_pos hz];simp [Dyadic.hi,Dyadic.lo,Dyadic.len] <;> ring
    · have hh:I.right=false:=by
        fin_cases ρ <;> norm_num [predecessorExponent,rawRight] at h he hz ⊢ <;> assumption
      have hev:I.index%2=0:=by
        have hne:I.index%2≠1:=by simpa [Dyadic.right] using hh
        omega
      have hind:(2:ℝ)*(I.index/2:ℤ)=I.index:=by exact_mod_cast (show 2*(I.index/2)=I.index by omega)
      unfold predCell;rw [if_neg he,if_neg hz]
      simp only [Dyadic.hi,Dyadic.lo,Dyadic.len,Int.cast_sub,Int.cast_one,zpow_add₀ (show (2:ℝ)≠0 by norm_num),zpow_one]
      calc
        _=(2*(I.index/2:ℤ):ℝ)*(2:ℝ)^I.scale:=by ring
        _=_:=by rw [hind]

lemma pred_gaps {ρ:TreeClass}{I:Dyadic}(h:I.right=rawRight ρ)(a b:ℝ):
    leftGap a (predCell ρ I)=leftGap a I/((2:ℝ)^(predecessorExponent ρ))-1 ∧
      rightGap b (predCell ρ I)=(rightGap b I+1)/((2:ℝ)^(predecessorExponent ρ)):=by
  have hh:=predCell_hi (ρ:=ρ) h
  have hl:=predCell_len ρ I
  have hP:(predCell ρ I).lo=I.lo-(predCell ρ I).len:=by
    rw [(predCell ρ I).hi_eq_lo_add] at hh;linarith
  unfold leftGap rightGap
  rw [hh,hP,hl,I.hi_eq_lo_add]
  constructor <;> field_simp [I.len_ne_zero,zpow_ne_zero _ (by norm_num:(2:ℝ)≠0)] <;> ring

lemma pred_parity_negative {ρ:TreeClass}(he:predecessorExponent ρ=-1)(I:Dyadic):
    (predCell ρ I).right=true:=by
  unfold predCell;rw [if_pos he];simp [Dyadic.right] <;> omega
lemma pred_parity_zero {ρ:TreeClass}(he:predecessorExponent ρ=0)(I:Dyadic):
    (predCell ρ I).right= !I.right:=by
  unfold predCell
  rw [if_neg (by omega:predecessorExponent ρ≠-1),if_pos he]
  unfold Dyadic.right
  have h0:=Int.emod_nonneg I.index (by norm_num:(2:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos I.index (by norm_num:(0:ℤ)<2)
  by_cases h:I.index%2=1
  · simp [h];omega
  · simp [h];omega

/-- True left-adjacent maximal Whitney cell and exact predecessor scale.
Every row of the ten-class table is checked; no predecessor is postulated. -/
theorem whitney_predecessor {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)
    {ρ:TreeClass}{I:Dyadic}(h:classSelector ρ I a b):
    whitneyCell a b (predCell ρ I) ∧ (predCell ρ I).hi=I.lo ∧
     (predCell ρ I).len=(2:ℝ)^(predecessorExponent ρ)*I.len:=by
  have hs:=h.1
  have hg:=pred_gaps hs a b
  have hpar:=classSelector_gap ρ I a b |>.mp h
  have hu2:leftGap a I≠2:=by simpa using leftGap_ne_int ha I (2:ℤ)
  have hu3:leftGap a I≠3:=by simpa using leftGap_ne_int ha I (3:ℤ)
  have hu4:leftGap a I≠4:=by simpa using leftGap_ne_int ha I (4:ℤ)
  refine ⟨?_,predCell_hi hs,predCell_len ρ I⟩
  unfold whitneyCell
  rw [whitneyGood_gap,parentWhitney_gap,hg.1,hg.2]
  fin_cases ρ
  all_goals
    norm_num [gapSelector,rawType,rawM,rawN,rawRight,predecessorExponent] at hpar ⊢
  all_goals
    rcases hpar with ⟨hside,hA,hB⟩
    try rcases hB with ⟨hB,hC⟩
    try rcases hC with ⟨hC,hD⟩
  all_goals
    first
    | rw [pred_parity_negative (by decide)]
    | rw [pred_parity_zero (by decide),hside]
    | skip
  all_goals
    try (have hLT2:leftGap a I<2:=lt_of_le_of_ne (by linarith) hu2)
    try (have hLT3:leftGap a I<3:=lt_of_le_of_ne (by linarith) hu3)
    try (have hLT4:leftGap a I<4:=lt_of_le_of_ne (by linarith) hu4)
  all_goals (try split) <;> norm_num at *
  all_goals
    constructor
    · constructor <;> linarith
    · first
      | (rintro ⟨H1,H2⟩;linarith)
      | (intro H1;linarith)
      | (intro H1 H2;linarith)
      | linarith

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTWhitneyTelescoping -/



namespace PlanarFourier.OST
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2400000

abbrev WhitneyIndex (a b:ℝ):= {I:Dyadic//whitneyCell a b I}
def whitneyClass {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b):TreeClass:=
  Classical.choose ((whitney_class_partition ha hb I.1).mp I.2).exists
lemma whitneyClass_spec {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b):
    classSelector (whitneyClass ha hb I) I.1 a b:=
  Classical.choose_spec ((whitney_class_partition ha hb I.1).mp I.2).exists
def whitneyPred {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b):WhitneyIndex a b:=
  ⟨predCell (whitneyClass ha hb I) I.1,(whitney_predecessor ha hb (whitneyClass_spec ha hb I)).1⟩
lemma whitneyPred_hi {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b):
    (whitneyPred ha hb I).1.hi=I.1.lo:=
  (whitney_predecessor ha hb (whitneyClass_spec ha hb I)).2.1
lemma whitneyPred_len {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b):
    (whitneyPred ha hb I).1.len=(2:ℝ)^(predecessorExponent (whitneyClass ha hb I))*I.1.len:=
  (whitney_predecessor ha hb (whitneyClass_spec ha hb I)).2.2

lemma whitney_same_left {a b:ℝ}(I J:WhitneyIndex a b)(he:I.1.lo=J.1.lo):I=J:=by
  by_contra hn
  exact Set.disjoint_left.mp (whitneyCells_disjoint I.2 J.2 (fun h=>hn (Subtype.ext h)))
    (show I.1.lo∈I.1.cell from ⟨le_rfl,I.1.lo_lt_hi⟩) (by rw [he];exact ⟨le_rfl,J.1.lo_lt_hi⟩)
lemma whitney_same_right {a b:ℝ}(I J:WhitneyIndex a b)(he:I.1.hi=J.1.hi):I=J:=by
  by_contra hn
  let x:=max I.1.lo J.1.lo
  have hxI:x∈I.1.cell:=⟨le_max_left ..,max_lt I.1.lo_lt_hi (he.symm ▸ J.1.lo_lt_hi)⟩
  have hxJ:x∈J.1.cell:=⟨le_max_right ..,max_lt (he ▸ I.1.lo_lt_hi) J.1.lo_lt_hi⟩
  exact Set.disjoint_left.mp (whitneyCells_disjoint I.2 J.2 (fun h=>hn (Subtype.ext h))) hxI hxJ

lemma whitneyPred_bijective {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b):
    Function.Bijective (whitneyPred ha hb):=by
  constructor
  · intro I J h
    apply whitney_same_left I J
    rw [←whitneyPred_hi ha hb I,←whitneyPred_hi ha hb J,h]
  · intro J
    have hJ:=J.2.1
    have hjhi:a<J.1.hi∧J.1.hi<b:=by
      unfold whitneyGood at hJ
      constructor <;> linarith [J.1.lo_lt_hi,J.1.len_pos,hJ.1,hJ.2]
    obtain ⟨I,hx,hI⟩:=whitney_cover hjhi
    let II:WhitneyIndex a b:=⟨I,hI⟩
    have hne:J.1≠I:=by intro h;rw [←h] at hx;exact (lt_irrefl _) hx.2
    have hLeft:I.lo=J.1.hi:=by
      rcases lt_or_eq_of_le hx.1 with h|h
      · let x:=max I.lo J.1.lo
        have hJ':x∈J.1.cell:=⟨le_max_right ..,max_lt h J.1.lo_lt_hi⟩
        have hI':x∈I.cell:=⟨le_max_left ..,max_lt I.lo_lt_hi (J.1.lo_lt_hi.trans hx.2)⟩
        exact False.elim (Set.disjoint_left.mp (whitneyCells_disjoint J.2 hI hne) hJ' hI')
      · exact h
    refine ⟨II,whitney_same_right _ _ ?_⟩
    rw [whitneyPred_hi ha hb II];exact hLeft

def whitneyPredEquiv {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b):
    WhitneyIndex a b≃WhitneyIndex a b:=
  Equiv.ofBijective (whitneyPred ha hb) (whitneyPred_bijective ha hb)

def cellStep (I:Dyadic)(ξ:ℝ):ℝ:=edgeStep ((ξ-I.hi)/I.len)
def cellIndicatorStep (I:Dyadic)(ξ:ℝ):ℝ:=if I.hi≤ξ then 1 else 0
def edgeCorrection (I:Dyadic)(ξ:ℝ):ℝ:=cellStep I ξ-cellIndicatorStep I ξ

lemma edgeCorrection_support {I:Dyadic}{ξ:ℝ}(h:edgeCorrection I ξ≠0):
    |ξ-I.hi|<I.len/100:=by
  by_contra! hn
  unfold edgeCorrection cellStep cellIndicatorStep at h
  apply h
  by_cases H:I.hi≤ξ
  · rw [if_pos H,edgeStep_full]
    · norm_num
    · rw [abs_of_nonneg (sub_nonneg.mpr H)] at hn
      exact (le_div_iff₀ I.len_pos).mpr (by linarith)
  · rw [if_neg H,edgeStep_zero]
    · norm_num
    · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge H))] at hn
      exact (div_le_iff₀ I.len_pos).mpr (by linarith)

lemma correction_finite_support {a b ξ:ℝ}(hξ:a<ξ∧ξ<b):
    Set.Finite (Function.support (fun I:WhitneyIndex a b=>edgeCorrection I.1 ξ)):=by
  let d:=min (ξ-a) (b-ξ)/5
  have hd:0<d:=by unfold d;(have hpos0:=sub_pos.mpr hξ.1; have hpos1:=sub_pos.mpr hξ.2; positivity)
  have hLen:∀I:WhitneyIndex a b,edgeCorrection I.1 ξ≠0→d≤I.1.len:=by
    intro I h
    have H:=edgeCorrection_support h
    have hbad:=I.2.2
    unfold whitneyGood at hbad
    have L:=I.1.len_parent
    have hp1:=I.1.parent_lower
    have hp2:=I.1.parent_upper
    have hb1:I.1.parent.lo≥I.1.lo-I.1.len:=by rw [hp1];split <;>linarith [I.1.len_pos]
    have hb2:I.1.parent.hi≤I.1.hi+I.1.len:=by rw [hp2];split <;>linarith [I.1.len_pos]
    rcases not_and_or.mp hbad with h|h
    · have H':ξ-a≤5*I.1.len:=by
        rw [I.1.hi_eq_lo_add] at H
        linarith [(abs_lt.mp H).2,lt_of_not_ge h,L,hb1,I.1.len_pos]
      exact (div_le_iff₀ (by norm_num:0<(5:ℝ))).mpr ((min_le_left _ _).trans (by simpa only [mul_comm] using H'))
    · have H':b-ξ≤5*I.1.len:=by
        linarith [(abs_lt.mp H).1,lt_of_not_ge h,L,hb2,I.1.len_pos]
      exact (div_le_iff₀ (by norm_num:0<(5:ℝ))).mpr ((min_le_right _ _).trans (by simpa only [mul_comm] using H'))
  obtain ⟨n,hn⟩:∃n:ℕ,(1/2:ℝ)^n<d:=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually_lt_const hd).exists
  obtain ⟨m,hm⟩:∃m:ℕ,b-a<(2:ℝ)^m:=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).eventually_gt_atTop (b-a)).exists
  let K:ℝ:=max |a| |b|/d+1
  let A:Set (ℤ×ℤ):=Icc (-(n:ℤ)) (m:ℤ) ×ˢ Icc (-⌈K⌉) ⌈K⌉
  have hAfin:A.Finite:=(Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  let f:WhitneyIndex a b→ℤ×ℤ:=fun I=>(I.1.scale,I.1.index)
  have hinj:Function.Injective f:=by
    intro I J he
    apply Subtype.ext
    have h1:=congrArg Prod.fst he
    have h2:=congrArg Prod.snd he
    cases I with | mk I hI=>cases J with | mk J hJ=>cases I;cases J;simp_all [f]
  refine (hAfin.preimage hinj.injOn).subset ?_
  intro I hI
  have hLo:=hLen I hI
  have hHi:=good_len_bound I.2.1
  have hsn:-(n:ℤ)≤I.1.scale:=by
    apply (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp
    have h:(2:ℝ)^(-(n:ℤ))=(1/2:ℝ)^n:=by rw [zpow_neg,zpow_natCast,←inv_pow];norm_num
    rw [h];exact hn.le.trans hLo
  have hsm:I.1.scale≤ (m:ℤ):=by
    apply (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp
    rw [zpow_natCast]
    change I.1.len≤(2:ℝ)^m
    linarith [hHi,hm,I.1.len_pos]
  have hab:a≤I.1.lo∧I.1.lo≤b:=by
    have hh:=I.2.1
    unfold whitneyGood at hh
    exact ⟨by linarith [hh.1,I.1.len_pos],by linarith [hh.2,I.1.lo_lt_hi,I.1.len_pos]⟩
  have hLoAbs:|I.1.lo|≤max |a| |b|:=by
    exact abs_le.mpr ⟨by linarith [hab.1,neg_abs_le a,le_max_left |a| |b|],by linarith [hab.2,le_abs_self b,le_max_right |a| |b|]⟩
  have hInd:|(I.1.index:ℝ)|≤K:=by
    have H:=hLoAbs
    rw [Dyadic.lo,abs_mul,abs_of_pos I.1.len_pos] at H
    unfold K
    have H':|(I.1.index:ℝ)| *d≤max |a| |b|:=(mul_le_mul_of_nonneg_left hLo (abs_nonneg _)).trans H
    have H'' := (le_div_iff₀ hd).mpr H'
    linarith
  have hceil:K≤ (⌈K⌉:ℤ):=Int.le_ceil K
  have habs:=abs_le.mp hInd
  change f I∈A
  exact ⟨⟨hsn,hsm⟩,⟨by exact_mod_cast (show ((-⌈K⌉:ℤ):ℝ)≤I.1.index by push_cast;linarith [habs.1]),
    by exact_mod_cast (show (I.1.index:ℝ)≤ (⌈K⌉:ℤ) by linarith [habs.2])⟩⟩

lemma rawWhitneyRoot_telescopes {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b)(ξ:ℝ):
    (rawModelRoot (whitneyClass ha hb I) ((ξ-I.1.center)/I.1.len))^2=
      cellStep (whitneyPred ha hb I).1 ξ-cellStep I.1 ξ:=by
  rw [rawModelRoot_sq]
  unfold cellStep
  rw [whitneyPred_hi,whitneyPred_len]
  congr 1
  · congr 1
    rw [Dyadic.center,zpow_neg]
    field_simp [I.1.len_ne_zero,zpow_ne_zero _ (by norm_num:(2:ℝ)≠0)];ring
  · congr 1
    rw [Dyadic.center,I.1.hi_eq_lo_add]
    field_simp [I.1.len_ne_zero];ring

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTWhitneyPartitionSmooth -/

namespace PlanarFourier.OST
open Set Filter
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2400000

def whitneyWeight {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b)(ξ:ℝ):ℝ:=
  (rawModelRoot (whitneyClass ha hb I) ((ξ-I.1.center)/I.1.len))^2
lemma whitneyWeight_nonneg {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b)(ξ:ℝ):
    0≤whitneyWeight ha hb I ξ:=sq_nonneg _

lemma step_difference_is_cell {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b)(ξ:ℝ):
    cellIndicatorStep (whitneyPred ha hb I).1 ξ-cellIndicatorStep I.1 ξ=
      (if ξ∈I.1.cell then 1 else 0):=by
  unfold cellIndicatorStep
  rw [whitneyPred_hi, Dyadic.cell,mem_Ico]
  by_cases hl:I.1.lo≤ξ
  · by_cases hh:I.1.hi≤ξ
    · simp [hl,hh,not_lt.mpr hh]
    · have hh':ξ<I.1.hi:=lt_of_not_ge hh
      simp [hl,hh,hh']
  · have hh:¬I.1.hi≤ξ:=fun H=>hl (I.1.lo_lt_hi.le.trans H)
    simp [hl,hh]

lemma whitneyWeight_decomp {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(I:WhitneyIndex a b)(ξ:ℝ):
    whitneyWeight ha hb I ξ=(if ξ∈I.1.cell then 1 else 0)+
      edgeCorrection (whitneyPred ha hb I).1 ξ-edgeCorrection I.1 ξ:=by
  unfold whitneyWeight
  rw [rawWhitneyRoot_telescopes,←step_difference_is_cell ha hb I ξ]
  unfold edgeCorrection;ring

lemma whitneyWeight_outside {a b ξ:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)
    (hξ:ξ≤a∨b≤ξ)(I:WhitneyIndex a b):whitneyWeight ha hb I ξ=0:=by
  unfold whitneyWeight
  rw [rawWhitneyRoot_telescopes]
  let P:=whitneyPred ha hb I
  have hI:=I.2.1
  have hP:=P.2.1
  unfold cellStep
  rcases hξ with h|h
  · have H:∀J:Dyadic,whitneyGood a b J→ (ξ-J.hi)/J.len≤ -1/100:=by
      intro J hJ
      unfold whitneyGood at hJ
      apply (div_le_iff₀ J.len_pos).mpr
      linarith [hJ.1,J.lo_lt_hi,J.len_pos]
    rw [edgeStep_zero (H P.1 hP),edgeStep_zero (H I.1 hI)];ring
  · have H:∀J:Dyadic,whitneyGood a b J→1/100≤ (ξ-J.hi)/J.len:=by
      intro J hJ
      unfold whitneyGood at hJ
      apply (le_div_iff₀ J.len_pos).mpr
      linarith [hJ.2,J.len_pos]
    rw [edgeStep_full (H P.1 hP),edgeStep_full (H I.1 hI)];ring

/-- Exact smooth square partition of each actual finite open
frequency interval by the ten original Whitney classes. The
transition correction cancels through the actual predecessor
bijection. -/
theorem actual_whitney_weight_sum {a b:ℝ}(ha:OffDyadic a)(hb:OffDyadic b)(ξ:ℝ):
    HasSum (fun I:WhitneyIndex a b=>whitneyWeight ha hb I ξ)
      (if ξ∈Ioo a b then 1 else 0):=by
  by_cases hξ:ξ∈Ioo a b
  · rw [if_pos hξ]
    obtain ⟨J,hJ,hJw⟩:=whitney_cover hξ
    let JJ:WhitneyIndex a b:=⟨J,hJw⟩
    let f:=fun I:WhitneyIndex a b=>edgeCorrection I.1 ξ
    let g:=fun I:WhitneyIndex a b=>if ξ∈I.1.cell then (1:ℝ) else 0
    let e:=whitneyPredEquiv ha hb
    have hf:Summable f:=summable_of_finite_support (correction_finite_support hξ)
    have hfp:Summable (fun I=>f (e I)):= (e.summable_iff).mpr hf
    have hgs:HasSum g 1:=by
      have H:g=fun I=>if I=JJ then 1 else 0:=by
        funext I
        by_cases he:I=JJ
        · subst I;simp [g,JJ,hJ]
        · have hne:I.1≠J:=fun h=>he (Subtype.ext h)
          have hn:ξ∉I.1.cell:=fun hx=>Set.disjoint_left.mp (whitneyCells_disjoint I.2 hJw hne) hx hJ
          simp [g,he,hn]
      rw [H]
      exact hasSum_ite_eq _ _
    have hSum:HasSum (fun I=>g I+f (e I)-f I) (1+(∑'I,f (e I))-(∑'I,f I)):=
      (hgs.add hfp.hasSum).sub hf.hasSum
    have heq:(∑'I,f (e I))=(∑'I,f I):=e.tsum_eq f
    rw [heq,add_sub_cancel_right] at hSum
    convert hSum using 1
    funext I
    exact whitneyWeight_decomp ha hb I ξ
  · rw [if_neg hξ]
    have H:∀I:WhitneyIndex a b,whitneyWeight ha hb I ξ=0:=by
      intro I
      apply whitneyWeight_outside ha hb
      by_contra! h;exact hξ h
    simpa [H] using (hasSum_zero : HasSum (fun I:WhitneyIndex a b=>(0:ℝ)) 0)

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.leftGap_mul
#print axioms PlanarFourier.OST.rightGap_mul
#print axioms PlanarFourier.OST.leftGap_ne_int
#print axioms PlanarFourier.OST.rightGap_ne_int
#print axioms PlanarFourier.OST.whitneyGood_gap
#print axioms PlanarFourier.OST.parentWhitney_gap
#print axioms PlanarFourier.OST.lowerFinite_gap
#print axioms PlanarFourier.OST.lowerInfinite_gap
#print axioms PlanarFourier.OST.upperFinite_gap
#print axioms PlanarFourier.OST.upperInfinite_gap
#print axioms PlanarFourier.OST.classSelector_gap
#print axioms PlanarFourier.OST.gapSelector_unique
#print axioms PlanarFourier.OST.whitney_class_partition
#print axioms PlanarFourier.OST.whitneyGood_of_subset
#print axioms PlanarFourier.OST.whitneyGood_small_cell
#print axioms PlanarFourier.OST.exists_good_cell
#print axioms PlanarFourier.OST.ancestor_len
#print axioms PlanarFourier.OST.good_len_bound
#print axioms PlanarFourier.OST.ancestor_eventually_notGood
#print axioms PlanarFourier.OST.whitney_cover
#print axioms PlanarFourier.OST.whitney_cell_inside
#print axioms PlanarFourier.OST.same_scale_of_subset_eq
#print axioms PlanarFourier.OST.parent_subset_of_proper
#print axioms PlanarFourier.OST.whitneyCells_disjoint
#print axioms PlanarFourier.OST.whitney_partition
#print axioms PlanarFourier.OST.predCell_len
#print axioms PlanarFourier.OST.predCell_hi
#print axioms PlanarFourier.OST.pred_gaps
#print axioms PlanarFourier.OST.pred_parity_negative
#print axioms PlanarFourier.OST.pred_parity_zero
#print axioms PlanarFourier.OST.whitney_predecessor
#print axioms PlanarFourier.OST.whitneyClass_spec
#print axioms PlanarFourier.OST.whitneyPred_hi
#print axioms PlanarFourier.OST.whitneyPred_len
#print axioms PlanarFourier.OST.whitney_same_left
#print axioms PlanarFourier.OST.whitney_same_right
#print axioms PlanarFourier.OST.whitneyPred_bijective
#print axioms PlanarFourier.OST.edgeCorrection_support
#print axioms PlanarFourier.OST.correction_finite_support
#print axioms PlanarFourier.OST.rawWhitneyRoot_telescopes
#print axioms PlanarFourier.OST.whitneyWeight_nonneg
#print axioms PlanarFourier.OST.step_difference_is_cell
#print axioms PlanarFourier.OST.whitneyWeight_decomp
#print axioms PlanarFourier.OST.whitneyWeight_outside
#print axioms PlanarFourier.OST.actual_whitney_weight_sum
