import Directional.ActualGramExpansion
import Directional.ActualOrthogonalComplexity
namespace Directional
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {d m:ℕ}

lemma eval_ratio_comparison {C x y a b:ℝ}
    (hC:0 < C)(hx:0 < x)(hy:0 < y)(ha:0 < a)(hb:0 < b)
    (ha0:x/2 ≤ a)(ha1:a ≤ C*x)(hb0:y/2 ≤ b)(hb1:b ≤ C*y):
    (y/x)/(2*C) ≤ b/a∧b/a ≤ (2*C)*(y/x):=by
  constructor
  · calc
      _=(y/2)/(C*x):=by field_simp [hx.ne',hC.ne'] <;> ring <;> simp
      _ ≤ b/(C*x):=div_le_div_of_nonneg_right hb0 (by positivity)
      _ ≤ b/a:=div_le_div_of_nonneg_left hb.le ha ha1
  · calc
      _ ≤ (C*y)/a:=div_le_div_of_nonneg_right hb1 ha.le
      _ ≤ (C*y)/(x/2):=div_le_div_of_nonneg_left (by positivity) (by positivity) ha0
      _=_:=by field_simp [hx.ne',hC.ne'] <;> ring

def pivotRemainder (f:Fin m→EVec d)(σ:Equiv.Perm (Fin m))(S:Set (EVec d)):Set (EVec d):=
  {u∈S|PivotGood f u σ ∧ ∀i,⟪f (σ i),u⟫_ℝ≠0}

def pivotRetained (f:Fin m→EVec d)(σ:Equiv.Perm (Fin m))(S:Set (EVec d)):Set (EVec d):=
  {u∈pivotRemainder f σ S|∀i,|⟪f (σ i),u⟫_ℝ| / 2≤|⟪gramSchmidt ℝ (f∘σ) i,u⟫_ℝ|}

lemma gramNormed_ratio (f:Fin m→EVec d)(hf:LinearIndependent ℝ f)(u:EVec d)(i j:Fin m)
    (hU:⟪gramSchmidt ℝ f i,u⟫_ℝ≠0):
    |⟪gramSchmidtNormed ℝ f j,u⟫_ℝ/⟪gramSchmidtNormed ℝ f i,u⟫_ℝ|=
      (‖gramSchmidt ℝ f i‖/‖gramSchmidt ℝ f j‖)*
        (|⟪gramSchmidt ℝ f j,u⟫_ℝ| / |⟪gramSchmidt ℝ f i,u⟫_ℝ|):=by
  simp only [gramSchmidtNormed,real_inner_smul_left,abs_div,abs_mul,abs_inv,abs_of_nonneg (norm_nonneg _)]
  field_simp [norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hf),
    norm_ne_zero_iff.mpr (gramSchmidt_ne_zero j hf),abs_ne_zero.mpr hU] <;> ring

/-- One pivot region is decomposed by exceptional old bands and one
genuine orthonormal basis, using only uniform complexity overhead. -/
theorem orth_pivot_region (f:Fin m→EVec d)(hf:LinearIndependent ℝ f)(hm:2 ≤ m)
    (S:Set (EVec d))(hspan:S⊆Submodule.span ℝ (Set.range f))(σ:Equiv.Perm (Fin m))(b:ℕ)
    (hOld:∀i j,i≠j→∀l:ℤ,OrthComplexity d b (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S)):
    OrthComplexity d (b+(2*m+6)+m*m*m+1) (pivotRemainder f σ S):=by
  classical
  let F:=f∘σ
  let e:=gramSchmidtNormed ℝ F
  have hF:LinearIndependent ℝ F:=hf.comp _ σ.injective
  have he:Orthonormal ℝ e:=gramSchmidt_orthonormal hF
  have hSpanE:Submodule.span ℝ (Set.range e)=Submodule.span ℝ (Set.range f):=by
    rw [show e=gramSchmidtNormed ℝ F from rfl,span_gramSchmidtNormed_range,span_gramSchmidt]
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨σ i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨σ.symm i,by simp [F]⟩
  let G:=pivotRetained f σ S
  have hGS:G⊆S:=fun u hu=>hu.1.1
  have hGN:∀u∈G,∀i,⟪gramSchmidt ℝ F i,u⟫_ℝ≠0:=by
    intro u hu i h0
    have H:=hu.2 i
    change |⟪F i,u⟫_ℝ| / 2≤|⟪gramSchmidt ℝ F i,u⟫_ℝ| at H
    rw [h0,abs_zero] at H
    exact (not_le_of_gt (div_pos (abs_pos.mpr (hu.1.2.2 i)) (by norm_num))) H
  have hEN:∀u∈G,∀i,⟪e i,u⟫_ℝ≠0:=by
    intro u hu i
    rw [show e i=‖gramSchmidt ℝ F i‖⁻¹•gramSchmidt ℝ F i from rfl,real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i hF))) (hGN u hu i)
  let C:ℝ:=(2:ℝ)^m
  have hC:0 < C:=by positivity
  let N:=2*m+3
  have hSlice:∀i j:Fin m,i < j→∀l:ℤ,
      OrthComplexity d (b+(2*m+5)) (ratioSlice (vectorForm (e i)) (vectorForm (e j)) l G):=by
    intro i j hij l
    let a:=‖gramSchmidt ℝ F i‖
    let c:=‖gramSchmidt ℝ F j‖
    have ha:0 < a:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hF)
    have hc:0 < c:=norm_pos_iff.mpr (gramSchmidt_ne_zero _ hF)
    let r:ℝ:=(2:ℝ)^l*c/(2*C*a)
    have hr:0 < r:=by positivity
    let M:ℝ:=(2:ℝ)^N
    have hCover:ratioSlice (vectorForm (e i)) (vectorForm (e j)) l G⊆
        ratioInterval (vectorForm (F i)) (vectorForm (F j)) r M S:=by
      intro u hu
      have huG:u∈G:=hu.1
      let x:=|⟪F i,u⟫_ℝ|
      let y:=|⟪F j,u⟫_ℝ|
      let X:=|⟪gramSchmidt ℝ F i,u⟫_ℝ|
      let Y:=|⟪gramSchmidt ℝ F j,u⟫_ℝ|
      have hx:0 < x:=abs_pos.mpr (huG.1.2.2 i)
      have hy:0 < y:=abs_pos.mpr (huG.1.2.2 j)
      have hX:0 < X:=abs_pos.mpr (hGN u huG i)
      have hY:0 < Y:=abs_pos.mpr (hGN u huG j)
      have h0:x/2 ≤ X:=huG.2 i
      have h1:y/2 ≤ Y:=huG.2 j
      have h2:X ≤ C*x:=(pivot_upper f u σ huG.1.2.1 i).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) i.isLt.le) hx.le)
      have h3:Y ≤ C*y:=(pivot_upper f u σ huG.1.2.1 j).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt.le) hy.le)
      have hR:=eval_ratio_comparison hC hx hy hX hY h0 h2 h1 h3
      have hEr:|⟪e j,u⟫_ℝ/⟪e i,u⟫_ℝ|=(a/c)*(Y/X):=
        gramNormed_ratio F hF u i j (hGN u huG i)
      have hLo:(2:ℝ)^l < (a/c)*(Y/X):=by
        rw [←hEr];exact hu.2.2.1
      have hHi:(a/c)*(Y/X) ≤ (2:ℝ)^(l+1):=by
        rw [←hEr];exact hu.2.2.2
      have hLower:r ≤ y/x:=by
        have H:=mul_le_mul_of_nonneg_left hR.2 (div_nonneg ha.le hc.le)
        have H0:=hLo.le.trans H
        have H1:(2:ℝ)^l*c ≤ a*((2*C)*(y/x)):=by
          apply (le_div_iff₀ hc).mp
          convert H0 using 1 <;> ring
        exact (div_le_iff₀ (by positivity:0 < 2*C*a)).mpr (by nlinarith)
      have hUpper:y/x ≤ M*r:=by
        have H:=mul_le_mul_of_nonneg_left hR.1 (div_nonneg ha.le hc.le)
        have H0:=H.trans hHi
        have H1:y/x ≤ 2*C*c/a*(2:ℝ)^(l+1):=by
          rw [show (a/c)*((y/x)/(2*C))=(y/x)/(2*C*c/a) by field_simp <;> ring] at H0
          exact (div_le_iff₀ (by positivity:0 < 2*C*c/a)).mp H0 |>.trans_eq (by ring)
        have heq:M*r=2*C*c/a*(2:ℝ)^(l+1):=by
          have hM0:M=8*C^2:=by
            dsimp [M,N,C]
            rw [pow_add,Nat.mul_comm 2 m,pow_mul]
            norm_num
            ring
          rw [hM0,zpow_add_one₀ (by norm_num)]
          dsimp [r]
          field_simp [ha.ne',hC.ne'] <;> ring
        rwa [heq]
      refine ⟨hGS huG,huG.1.2.2 i,?_⟩
      simp only [vectorForm_apply,abs_div]
      exact ⟨hLower,hUpper⟩
    have hC':OrthComplexity d (b+(N+2)) (ratioInterval (vectorForm (F i)) (vectorForm (F j)) r M S):=
      orth_ratioInterval _ _ S hr le_rfl (fun l=>hOld (σ i) (σ j) (fun H=>hij.ne (σ.injective H)) l)
    exact orth_hereditary hC' hCover
  have hGood:OrthComplexity d (b+(2*m+6)) G:=by
    apply OrthComplexity.slice hm e he G (fun u hu=>hSpanE.symm ▸ hspan (hGS hu))
    · intro i
      have he0:coordinateZero (fun i=>vectorForm (e i)) i G=∅:=by
        ext x;constructor
        · intro hx;exact False.elim (hEN x hx.1 i hx.2)
        · intro hx;exact False.elim hx
      rw [he0];exact orth_empty d _
    · exact hSlice
  -- Exceptional pieces in a fixed permutation part: all come from
  -- pairs of comparable old summands, each in a ratio interval of
  -- bounded multiplicative width.
  let O:Fin m×Fin m×Fin m→Set (EVec d):=fun q=>
    if q.2.1≠q.2.2 ∧ gramExpansion F q.1 q.2.1≠0 ∧ gramExpansion F q.1 q.2.2≠0 then
      ratioInterval (vectorForm (F q.2.1)) (vectorForm (F q.2.2))
        (|gramExpansion F q.1 q.2.1| / (2*(m:ℝ)*|gramExpansion F q.1 q.2.2|)) (2*m) S
    else ∅
  have hM:(2*(m:ℝ)) ≤ (2:ℝ)^(2*m):=by
    have H:=Nat.two_mul_sq_add_one_le_two_pow_two_mul m
    have H':2*m ≤ 2*m^2+1:=by nlinarith
    exact_mod_cast H'.trans H
  have hO:∀ q,OrthComplexity d (b+(2*m+2)) (O q):=by
    intro q
    unfold O;split_ifs with hq
    · exact orth_ratioInterval _ _ S (div_pos (abs_pos.mpr hq.2.1)
        (mul_pos (by positivity) (abs_pos.mpr hq.2.2))) hM
        (fun l=>hOld (σ q.2.1) (σ q.2.2) (fun H=>hq.1 (σ.injective H)) l)
    · exact orth_empty d _
  have hCov:pivotRemainder f σ S⊆G∪⋃ q,O q:=by
    intro u hu
    by_cases hG:u∈G
    · exact Or.inl hG
    · have hb:∃j:Fin m,|⟪gramSchmidt ℝ F j,u⟫_ℝ| < |⟪F j,u⟫_ℝ| / 2:=by
        by_contra! hh
        exact hG ⟨hu,hh⟩
      obtain ⟨j,hj⟩:=hb
      obtain ⟨p,q,hpq,hp0,hq0,hLo,hHi⟩:=gramCancellation_pair (by omega:0 < m) F u j hu.2.2 hj
      apply Or.inr
      refine mem_iUnion.mpr ⟨(j,p,q),?_⟩
      let a:=gramExpansion F j p
      let c:=gramExpansion F j q
      have hr:2*(m:ℝ)*(|a| / (2*(m:ℝ)*|c|))=|a| / |c|:=by field_simp [abs_ne_zero.mpr hq0,show (m:ℝ)≠0 by positivity] <;> ring
      change u∈(if p≠q∧a≠0∧c≠0 then ratioInterval (vectorForm (F p)) (vectorForm (F q))
        (|a| / (2*(m:ℝ)*|c|)) (2*m) S else ∅)
      rw [if_pos ⟨hpq,hp0,hq0⟩]
      exact ⟨hu.1,hu.2.2 p,hLo,by rwa [hr]⟩
  have hU:=orth_fintype_cover O hO (S:=⋃ q,O q) Subset.rfl
  have hU':OrthComplexity d (b+(2*m+2)+m*m*m) (⋃ q,O q):=by
    simpa [Fintype.card_prod,mul_assoc] using hU
  exact orth_hereditary (OrthComplexity.union
    (orth_widen hGood (by omega : b+(2*m+6) ≤ b+(2*m+6)+m*m*m))
    (orth_widen hU' (by omega : b+(2*m+2)+m*m*m ≤ b+(2*m+6)+m*m*m))) hCov
end
end Directional
