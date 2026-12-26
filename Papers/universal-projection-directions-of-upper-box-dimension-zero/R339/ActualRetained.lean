import R339.ActualBaseCells
import R339.ActualScaleCount
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000

def pathRestrict {D:ℕ}(A:ℕ)(ω:Paths D):Fin A→Word D:=fun j=>ω j

def retained {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(Θ:Set (Param D))(A:ℕ):Finset (Fin A→Word D):=
    Finset.univ.filter fun w=>∃ω:Paths D,digitPoint b n ω∈Θ∧pathRestrict A ω=w

lemma retained_mem {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{w:Fin A→Word D}:
    w∈retained b n Θ A↔∃ω:Paths D,digitPoint b n ω∈Θ∧pathRestrict A ω=w:=by simp [retained]

lemma retained_mark {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{ω:Paths D}{a:Fin A}
    (h:∃w:Word D,∀ξ∈prefixCylinder a.val ω,ξ a.val=w→digitPoint b n ξ∉Θ):
    treeMark (retained b n Θ A) (pathRestrict A ω) a:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨v,?_⟩
  intro w hw hEq hwv
  obtain ⟨ξ,hξ,he⟩:=retained_mem.mp hw
  apply hv ξ _ _ hξ
  · intro j hj
    let i:Fin A:=⟨j,hj.trans a.isLt⟩
    have H:=hEq i hj
    rw [←he] at H
    exact H
  · rwa [←he] at hwv

lemma retained_measure_le {D b:ℕ}(hb:5 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (hΘ:MeasurableSet Θ)(N:ℕ):
    digitLaw b n Θ  ≤  ((retained b n Θ (prefixCount n hn N)).card:ℝ≥0∞)*
      (((2:ℝ≥0∞)^D)⁻¹)^(prefixCount n hn N):=by
  let A:=prefixCount n hn N
  let T:=retained b n Θ A
  let U:=T.image (fun w=>prefixCode b n N A (pathExtend w))
  have hU:U⊆baseFamily b n hn N:=by
    intro u hu
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩
  have hSub:(digitPoint b n)⁻¹' Θ⊆(digitPoint b n)⁻¹' (⋃u∈U,baseCell b N u):=by
    intro ω hω
    let w:=pathRestrict A ω
    have hw:w∈T:=retained_mem.mpr ⟨ω,hω,rfl⟩
    let u:=prefixCode b n N A (pathExtend w)
    have hu:u∈U:=Finset.mem_image.mpr ⟨w,hw,rfl⟩
    have hEq:prefixCode b n N A ω=u:=by
      funext i
      unfold prefixCode u
      apply Finset.sum_congr rfl
      intro a ha
      simp [pathExtend,pathRestrict,w,Finset.mem_range.mp ha]
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,hEq ▸ digitPoint_mem_baseCell (by omega:4 ≤ b) n hn N ω⟩⟩
  have hUnion:MeasurableSet (⋃u∈U,baseCell b N u):=MeasurableSet.biUnion U.countable_toSet (fun i _=>baseCell_measurable _ _ _)
  have hmap:= (digitPoint_continuous (D:=D) (by omega:4 ≤ b) n hn).measurable
  calc
    digitLaw b n Θ = pathMeasure D ((digitPoint b n)⁻¹'Θ):=Measure.map_apply hmap hΘ
    _  ≤  pathMeasure D ((digitPoint b n)⁻¹'(⋃u∈U,baseCell b N u)):=measure_mono hSub
    _ = digitLaw b n (⋃u∈U,baseCell b N u):=(Measure.map_apply hmap hUnion).symm
    _ = (U.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A:=baseFamily_measure hb n hn N hU
    _ = _ :=by rw [Finset.card_image_of_injective _ (prefixCode_extend_injective hb n hn N)]

lemma charge_budget {ι:Type*}[Fintype ι][Nonempty ι][DecidableEq ι]
    {A K:ℕ}(T:Finset (Fin A→ι))(w:Fin A→ι)(S:Finset ℕ)(f:ℕ→Fin A)
    (hMark:∀j∈S,treeMark T w (f j))
    (hFiber:∀a:Fin A,(S.filter fun j=>f j=a).card ≤ K):
    S.card ≤ K*treeMarks T w:=by
  let marks:Finset (Fin A):=Finset.univ.filter fun j=>treeMark T w j
  have hI:∀a:Fin A, (S.filter fun j=>f j=a).card ≤ if treeMark T w a then K else 0:=by
    intro a
    split_ifs with ha
    · exact hFiber a
    · have he:S.filter (fun j=>f j=a)=∅:=by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have H:=Finset.mem_filter.mp hi
        exact ha (H.2 ▸ hMark i H.1)
      simp [he]
  calc
    S.card=∑a:Fin A,(S.filter fun j=>f j=a).card:=by
      exact Finset.card_eq_sum_card_fiberwise (fun i hi=>Finset.mem_univ (f i))
    _ ≤ ∑a:Fin A,if treeMark T w a then K else 0:=Finset.sum_le_sum fun a _=>hI a
    _=K*treeMarks T w:=by
      unfold treeMarks
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split_ifs <;> simp
end
end R339.Actual
