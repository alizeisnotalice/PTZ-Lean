import R411.ArrangementIndependent
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma sign_weighted_sum {S:Finset (Face a c C)} (w:Face a c C→ℝ)(hw:∑ i∈S,w i=1)(j:Fin F):
    value a c j (∑ i∈S,w i•center a c C i)=∑ i∈S,w i*value a c j (center a c C i):=by
  simp only [value,inner_sum,real_inner_smul_right,mul_add,Finset.sum_add_distrib,←Finset.sum_mul,hw,one_mul]

def IsTop (S:Finset (Face a c C))(r:Face a c C):Prop :=
  r∈S ∧ ∀ j∈S,below j.val r.val

lemma exists_top {S:Finset (Face a c C)}(h:Chain a c C S)(hn:S.Nonempty):
    ∃ r,IsTop a c C S r:=by
  obtain ⟨r,hr,hmin⟩:=S.exists_min_image (fun s=>normalRank a s.val) hn
  exact ⟨r,hr,fun j hj=>rank_le_below a c C h hj hr (hmin j hj)⟩

/-- Every strictly positive convex combination of a chain of centers has
exactly the signs of its unique outermost stratum. -/
lemma weighted_top_exact {S:Finset (Face a c C)}{r:Face a c C}(rt:IsTop a c C S r)
    (w:Face a c C→ℝ)(wp:∀ s∈S,0<w s)(ws:∑ i∈S,w i=1):
    (∑ i∈S,w i•center a c C i)∈exactFace a c r.val:=by
  change signVector a c _=r.val
  funext j
  unfold signVector
  rw [sign_weighted_sum a c C w ws j]
  have weak (i:Face a c C)(hi:i∈S):weakSign (r.val j) (value a c j (center a c C i)) :=
    closedFace_subset a c (rt.2 i hi) (center_closed a c C i) j
  cases h:r.val j with
  | none=>
    rw [sign_none]
    apply Finset.sum_eq_zero
    intro i hi
    have W:=weak i hi
    simp [h,weakSign] at W
    simp [W]
  | some b=>cases b
            · rw [sign_neg]
              have val:(value a c j (center a c C r))<0:=(exactFace_neg a c (center_exact a c C r) j).2 h
              rw [←Finset.sum_erase_add _ _ rt.1]
              have rest:(∑ i∈S.erase r,w i*value a c j (center a c C i))≤0:=by
                apply Finset.sum_nonpos
                intro i hi
                have W:=weak i (Finset.mem_erase.mp hi).2
                simp [h,weakSign] at W
                exact mul_nonpos_of_nonneg_of_nonpos ((wp i (Finset.mem_erase.mp hi).2).le) W
              linarith [mul_neg_of_pos_of_neg (wp r rt.1) val]
            · rw [sign_pos]
              have val:0<value a c j (center a c C r):=(exactFace_pos a c (center_exact a c C r) j).2 h
              rw [←Finset.sum_erase_add _ _ rt.1]
              have rest:0≤∑ i∈S.erase r,w i*value a c j (center a c C i):=by
                apply Finset.sum_nonneg
                intro i hi
                have W:=weak i (Finset.mem_erase.mp hi).2
                simp [h,weakSign] at W
                exact mul_nonneg ((wp i (Finset.mem_erase.mp hi).2).le) W
              linarith [mul_pos (wp r rt.1) val]

lemma erase_top_proper {S:Finset (Face a c C)}{r s:Face a c C}(rt:IsTop a c C S r)
    (hs:s∈S.erase r):Proper a c C s r:=
  ⟨rt.2 s (Finset.mem_erase.mp hs).2,fun eq=>(Finset.mem_erase.mp hs).1 (Subtype.ext eq)⟩

lemma chain_subset {S T:Finset (Face a c C)}(h:Chain a c C S)(hs:T⊆S):Chain a c C T :=
  fun r hr s hsr ne=>h r (hs hr) s (hs hsr) ne

lemma weighted_erase {S:Finset (Face a c C)}{r:Face a c C}(hr:r∈S)(hne:(S.erase r).Nonempty)
    (w:Face a c C→ℝ)(wp:∀ i∈S,0<w i)(ws:∑ i∈S,w i=1):
    ∃ t:ℝ,0<t ∧ t=1-w r ∧ ∀ z:DVec d,
      z=∑ i∈S,w i•center a c C i →
      z=center a c C r+t•((∑ i∈S.erase r,(w i/t)•center a c C i)-center a c C r) :=by
  let t:ℝ:=1-w r
  have sum:∑ i∈S.erase r,w i=t:=by
    have h:=Finset.sum_erase_add _ w hr;rw [ws] at h;dsimp[t];linarith
  have tp:0<t:=by rw [←sum];exact Finset.sum_pos (fun i hi=>wp i (Finset.mem_erase.mp hi).2) hne
  refine ⟨t,tp,rfl,?_⟩
  intro z hz
  rw [hz,←Finset.sum_erase_add _ _ hr,smul_sub,Finset.smul_sum]
  have eq (i:Face a c C):t*(w i/t)=w i:=by field_simp
  simp only [smul_smul,eq]
  have ht:1-t=w r:=by dsimp[t];ring
  rw [←ht,sub_smul,one_smul]
  abel

end
end R411.Arrangement
