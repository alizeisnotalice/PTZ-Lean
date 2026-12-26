import R339.ActualUpperBox
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def prefixCode {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(N A:ℕ)(ω:Paths D):Fin D→ℕ:=
    fun i=>∑a∈Finset.range A,digitNat b (ω a i)*b^(N-n a)
def baseCell {D:ℕ}(b N:ℕ)(u:Fin D→ℕ):Set (Param D):=
    {x|∀i,(u i:ℝ)*(baseInv b)^N≤x i∧x i<((u i:ℝ)+1)*(baseInv b)^N}
lemma baseCell_measurable {D:ℕ}(b N:ℕ)(u:Fin D→ℕ):MeasurableSet (baseCell b N u):=by
  have H:baseCell b N u=⋂i:Fin D,{x| (u i:ℝ)*(baseInv b)^N≤x i∧x i<((u i:ℝ)+1)*(baseInv b)^N}:=by ext x;simp [baseCell]
  rw [H]
  exact MeasurableSet.iInter fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
    (measurableSet_lt (continuous_apply i).measurable measurable_const)
lemma baseCell_disjoint {D b N:ℕ}(hb:4≤b){u v:Fin D→ℕ}(h:u≠v):
    Disjoint (baseCell b N u) (baseCell b N v):=by
  rw [Set.disjoint_left]
  intro x hx hy
  apply h
  funext i
  have hQ:0<(baseInv b)^N:=pow_pos (baseInv_pos hb) _
  by_contra he
  rcases lt_or_gt_of_ne he with H|H
  · have h1:((u i:ℝ)+1)≤(v i:ℝ):=by exact_mod_cast H
    exact (not_lt_of_ge (hy i).1) ((hx i).2.trans_le (mul_le_mul_of_nonneg_right h1 hQ.le))
  · have h1:((v i:ℝ)+1)≤(u i:ℝ):=by exact_mod_cast H
    exact (not_lt_of_ge (hx i).1) ((hy i).2.trans_le (mul_le_mul_of_nonneg_right h1 hQ.le))

lemma digitPrefix_eq_grid {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(N A:ℕ)(ω:Paths D)(i:Fin D)
    (hA:∀a<A,n a≤N):
    digitPrefix b n ω i A=(prefixCode b n N A ω i:ℝ)*(baseInv b)^N:=by
  unfold digitPrefix prefixCode
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  have H:=hA a (Finset.mem_range.mp ha)
  unfold digitTerm baseInv
  rw [mul_assoc,inv_pow]
  congr 1
  have hbR:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  rw [inv_pow]
  -- both sides are equal as powers by splitting the exponent
  have he:(b:ℝ)^N=(b:ℝ)^(n a)*(b:ℝ)^(N-n a):=by rw [←pow_add,Nat.add_sub_of_le H]
  rw [he]
  field_simp [hbR.ne']


lemma digitPoint_mem_baseCell {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(ω:Paths D):
    digitPoint b n ω∈baseCell b N (prefixCode b n N (prefixCount n hn N) ω):=by
  intro i
  let A:=prefixCount n hn N
  have hA:∀a<A,n a≤N:=prefixCount_inside n hn N
  have H:=digitPoint_split hb n hn ω i A
  rw [digitPrefix_eq_grid hb n N A ω i hA] at H
  change (prefixCode b n N A ω i:ℝ)*(baseInv b)^N≤digitPoint b n ω i ∧
    digitPoint b n ω i<((prefixCode b n N A ω i:ℝ)+1)*(baseInv b)^N
  rw [H,add_mul,one_mul]
  exact ⟨le_add_of_nonneg_right (digitTail_pos hb n hn ω i A).le,
    add_lt_add_left (digitTail_lt_depth hb n hn ω i (prefixCount_spec n hn N)) _⟩

lemma digitPoint_first_gap {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)(i:Fin D)
    {a:ℕ}(hPre:∀j<a,ω j i=ξ j i)(hA:ω a i≠ξ a i):
    (baseInv b)^(n a) < |digitPoint b n ω i-digitPoint b n ξ i|:=by
  have hb4:4≤b:=by omega
  have hPrefix:=digitPrefix_eq_of_prefix n ω ξ i a hPre (b:=b)
  have h1:=digitPoint_split hb4 n hn ω i (a+1)
  have h2:=digitPoint_split hb4 n hn ξ i (a+1)
  rw [digitPrefix_succ] at h1 h2
  have ht1:=digitTail_pos hb4 n hn ω i (a+1)
  have ht2:=digitTail_pos hb4 n hn ξ i (a+1)
  have hd1:=digitTail_lt_depth hb4 n hn ω i (hn (Nat.lt_succ_self a))
  have hd2:=digitTail_lt_depth hb4 n hn ξ i (hn (Nat.lt_succ_self a))
  have hq:=pow_pos (baseInv_pos hb4) (n a)
  have hbR:5≤(b:ℝ):=by exact_mod_cast hb
  have hDigits:((b-2:ℕ):ℝ)=(b:ℝ)-2:=Nat.cast_sub (show 2≤b by omega)
  cases hω:ω a i <;> cases hξ:ξ a i
  · exact (hA (hω.trans hξ.symm)).elim
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    have H:(baseInv b)^(n a)<digitPoint b n ξ i-digitPoint b n ω i:=by
      nlinarith [mul_le_mul_of_nonneg_right (show 2≤(b:ℝ)-3 by linarith) hq.le]
    exact H.trans_le (by simpa [neg_sub] using neg_le_abs (digitPoint b n ω i-digitPoint b n ξ i))
  · simp only [digitTerm,hω,hξ,digitNat,Bool.false_eq_true,ite_false,ite_true,Nat.cast_one,hDigits] at h1 h2
    have H:(baseInv b)^(n a)<digitPoint b n ω i-digitPoint b n ξ i:=by
      nlinarith [mul_le_mul_of_nonneg_right (show 2≤(b:ℝ)-3 by linarith) hq.le]
    exact H.trans_le (le_abs_self _)
  · exact (hA (hω.trans hξ.symm)).elim

lemma baseCell_point_prefix_iff {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(ω ξ:Paths D):
    digitPoint b n ξ∈baseCell b N (prefixCode b n N (prefixCount n hn N) ω)↔
      ξ∈prefixCylinder (prefixCount n hn N) ω:=by
  have hb4:4≤b:=by omega
  let A:=prefixCount n hn N
  have hω:=digitPoint_mem_baseCell hb4 n hn N ω
  constructor
  · intro hCell
    intro a ha
    funext i
    by_contra h
    have he:∃j:ℕ,ω j i≠ξ j i:=⟨a,Ne.symm h⟩
    let j:=Nat.find he
    have hj:=Nat.find_spec he
    have hjPre:∀k<j,ω k i=ξ k i:=fun k hk=>by
      by_contra H
      exact not_lt_of_ge (Nat.find_min' he H) hk
    have hjA:j<A:=(Nat.find_min' he (Ne.symm h)).trans_lt ha
    have hN:=prefixCount_inside n hn N j hjA
    have hGap:=digitPoint_first_gap hb n hn ω ξ i hjPre hj
    have hPow:(baseInv b)^N≤(baseInv b)^(n j):=
      pow_le_pow_of_le_one (baseInv_pos hb4).le (baseInv_lt_one hb4).le hN
    have hclose:|digitPoint b n ω i-digitPoint b n ξ i|<(baseInv b)^N:=by
      have h1:=(hω i)
      have h2:=(hCell i)
      simp only [add_mul,one_mul] at h1 h2
      exact abs_lt.mpr ⟨by linarith [h1.1,h1.2,h2.1,h2.2],by linarith [h1.1,h1.2,h2.1,h2.2]⟩
    exact (not_lt_of_ge (hPow.trans hGap.le)) hclose
  · intro h
    have he:prefixCode b n N A ω=prefixCode b n N A ξ:=by
      funext i
      unfold prefixCode
      apply Finset.sum_congr rfl
      intro a ha
      rw [congrFun (h a (Finset.mem_range.mp ha)) i]
    rw [he]
    exact digitPoint_mem_baseCell hb4 n hn N ξ

lemma digitLaw_baseCell_mass {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(ω:Paths D):
    digitLaw b n (baseCell b N (prefixCode b n N (prefixCount n hn N) ω))=
      (((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
  rw [digitLaw,Measure.map_apply (digitPoint_continuous (by omega:4≤b) n hn).measurable (baseCell_measurable _ _ _)]
  have he:(digitPoint b n)⁻¹' baseCell b N (prefixCode b n N (prefixCount n hn N) ω)=
      prefixCylinder (prefixCount n hn N) ω:=by ext ξ;exact baseCell_point_prefix_iff hb n hn N ω ξ
  rw [he,prefixCylinder_mass]

def baseFamily {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):Finset (Fin D→ℕ):=
    Finset.univ.image (fun w:Fin (prefixCount n hn N)→Word D=>prefixCode b n N (prefixCount n hn N) (pathExtend w))
lemma prefixCode_extend_injective {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    Function.Injective (fun w:Fin (prefixCount n hn N)→Word D=>prefixCode b n N (prefixCount n hn N) (pathExtend w)):=by
  intro u v huv
  have H:=digitPoint_mem_baseCell (by omega:4≤b) n hn N (pathExtend v)
  change prefixCode b n N (prefixCount n hn N) (pathExtend u)=prefixCode b n N (prefixCount n hn N) (pathExtend v) at huv
  rw [←huv] at H
  have hP:=(baseCell_point_prefix_iff hb n hn N (pathExtend u) (pathExtend v)).mp H
  funext j
  have H:=hP j.val j.isLt
  simpa [pathExtend,j.isLt] using H.symm
lemma baseFamily_card {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    (baseFamily (D:=D) b n hn N).card=(2^D)^(prefixCount n hn N):=by
  unfold baseFamily
  rw [Finset.card_image_of_injective _ (prefixCode_extend_injective hb n hn N)]
  simp [Fintype.card_fun,Fintype.card_fin]
lemma baseFamily_cover {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ):
    digitSupport (D:=D) b n⊆⋃u∈baseFamily b n hn N,baseCell b N u:=by
  rintro x ⟨ω,rfl⟩
  let A:=prefixCount n hn N
  let w:Fin A→Word D:=fun j=>ω j
  let u:=prefixCode b n N A (pathExtend w)
  have hu:u∈baseFamily b n hn N:=Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have he:u=prefixCode b n N A ω:=by
    funext i
    unfold u prefixCode
    apply Finset.sum_congr rfl
    intro j hj
    rw [show pathExtend w j i=ω j i from by simp [pathExtend,w,Finset.mem_range.mp hj]]
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,he.symm ▸ digitPoint_mem_baseCell hb n hn N ω⟩⟩
lemma baseFamily_measure {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)
    {T:Finset (Fin D→ℕ)}(hT:T⊆baseFamily b n hn N):
    digitLaw b n (⋃u∈T,baseCell b N u)=
      (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
  rw [measure_biUnion_finset (fun u hu v hv hne=>baseCell_disjoint (by omega:4≤b) hne)
    (fun u _=>baseCell_measurable b N u)]
  have H:∀u∈T,digitLaw b n (baseCell b N u)=(((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
    intro u hu
    obtain ⟨w,hw,he⟩:=Finset.mem_image.mp (hT hu)
    rw [←he,digitLaw_baseCell_mass hb n hn N (pathExtend w)]
  rw [Finset.sum_congr rfl H,Finset.sum_const,nsmul_eq_mul]
end
end R339.Actual
