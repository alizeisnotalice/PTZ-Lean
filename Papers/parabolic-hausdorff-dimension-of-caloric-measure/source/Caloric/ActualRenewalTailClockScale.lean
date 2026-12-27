import Caloric.ActualRenewalTailScale

/-! Exact scale/reindex of the contiguous physical old-to-new
clock list, normalized by the actual youngest window length.
The normalized oldest length is B^(n-m), all actual retained
phases are identified, and no discarded phase remains in the
hitting law. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

lemma renewalListScale_div {B:ℕ}(a d:ℝ≥0)(j:ℕ):
    renewalListScale B (a/d) j=renewalListScale B a j/(d:ℝ):=by
  unfold renewalListScale
  rw [NNReal.coe_div]
  ring

theorem renewalTailDomain_parabolic_normalization {n B:ℕ}(hB:0<B)
    {a d:ℝ≥0}(ha:0<a)(hd:0<d)(w:RenewalFamily (n+1))
    (C:Set (Spatial 1))(m:ℕ):
    actualParabolicNormalizedDomain d (renewalTailDomain B a w C m)=
      renewalTailDomain B (a/d) w (renewalNormalizedCarrier d C) m:=by
  ext z
  have he:z∉actualParabolicNormalizedDomain d (renewalTailDomain B a w C m)↔
      z∉renewalTailDomain B (a/d) w (renewalNormalizedCarrier d C) m:=by
    change actualParabolicDenormalize d z∉renewalTailDomain B a w C m↔_
    rw [renewalTailDomain_notMem_iff hB ha,
      renewalTailDomain_notMem_iff hB (div_pos ha hd)]
    have hdR:0<(d:ℝ):=hd
    have hTime(j:Fin (n+1)):
        timeValue (actualParabolicDenormalize d z).2/renewalListScale B a j.val=
          timeValue z.2/renewalListScale B (a/d) j.val:=by
      change timeValue (timeMake ((d:ℝ)*timeValue z.2))/renewalListScale B a j.val=_
      rw [timeValue_make,renewalListScale_div]
      have hP:=renewalListScale_pos hB ha j.val
      field_simp [hdR.ne',hP.ne'] <;> ring
    change ((√(d:ℝ)•z.1)∈C∧_)↔((√(d:ℝ)•z.1)∈C∧_)
    simp_rw [hTime]
  simpa only [not_not] using not_congr he

def renewalYoungestLength (B:ℕ)(a:ℝ≥0)(n:ℕ):ℝ≥0:=renewalTailA B a n

theorem renewalYoungestLength_pos {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(n:ℕ):
    0<renewalYoungestLength B a n:=renewalTailA_pos hB ha n

lemma renewalYoungestLength_coe {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(n:ℕ):
    (renewalYoungestLength B a n:ℝ)=renewalListScale B a n:=by
  unfold renewalYoungestLength renewalTailA
  exact Real.coe_toNNReal _ (renewalListScale_pos hB ha n).le

lemma renewalNormalizedYoungestLength {B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)(n:ℕ):
    a/renewalYoungestLength B a n=(B:ℝ≥0)^n:=by
  have hBR:0<(B:ℝ):=by exact_mod_cast hB
  have haR:0<(a:ℝ):=ha
  apply NNReal.eq
  rw [NNReal.coe_div,renewalYoungestLength_coe hB ha,NNReal.coe_pow,NNReal.coe_natCast]
  unfold renewalListScale anchorRad
  have hP:(B:ℝ)^n≠0:=pow_ne_zero _ hBR.ne'
  rw [inv_pow,div_eq_mul_inv]
  field_simp [haR.ne',hP]

/-- The exact coordinate of a retained finite tail inside the
original full family. Each retained index j maps to m+j. -/
def renewalTailClockIndex {n m:ℕ}(j:Fin (n+1-m)):Fin (n+1):=
  ⟨m+j.val,by have:=j.isLt;omega⟩

def renewalTailClocks {n:ℕ}(m:ℕ)(w:RenewalFamily (n+1)):RenewalFamily (n+1-m):=
  fun j=>w (renewalTailClockIndex j)

theorem renewalTailClocks_measurable {n:ℕ}(m:ℕ):
    Measurable (renewalTailClocks (n:=n) m):=
  measurable_pi_iff.mpr (fun j=>measurable_pi_apply (renewalTailClockIndex j))

/-- Exact oldest-length and phase reindexing within the tail. Use
m≤n so the normalized tail contains its actual youngest level. -/
theorem renewalTailDomain_reindexed {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1)){m:ℕ}(hm:m≤n):
    renewalTailDomain B a w C m=
      renewalTailDomain (n:=n-m) B (renewalTailA B a m)
        (fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩) C 0:=by
  let g:RenewalFamily ((n-m)+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
  ext z
  have he:z∉renewalTailDomain B a w C m↔z∉renewalTailDomain B (renewalTailA B a m) g C 0:=by
    rw [renewalTailDomain_notMem_iff hB ha,
      renewalTailDomain_notMem_iff hB (renewalTailA_pos hB ha m)]
    constructor
    · rintro ⟨hX,h⟩
      refine ⟨hX,?_⟩
      intro j hj
      rw [renewalTailA_scale hB ha]
      exact h (renewalTailClockIndex ⟨j.val,by have:=j.isLt;omega⟩) (by simp [renewalTailClockIndex])
    · rintro ⟨hX,h⟩
      refine ⟨hX,?_⟩
      intro j hj
      let i:Fin (n-m+1):=⟨j.val-m,by have:=j.isLt;omega⟩
      have hi:m+i.val=j.val:=by dsimp [i];omega
      have hEq:g i=w j:=by
        unfold g renewalTailClocks
        congr 1
        apply Fin.ext
        exact hi
      have H:=h i (Nat.zero_le i.val)
      rwa [renewalTailA_scale hB ha,hEq,hi] at H
  simpa only [not_not] using not_congr he

lemma renewalTailA_normalizedYoungest {n B:ℕ}(hB:0<B){m:ℕ}(hm:m≤n):
    renewalTailA B ((B:ℝ≥0)^n) m=(B:ℝ≥0)^(n-m):=by
  have hBR:0<(B:ℝ):=by exact_mod_cast hB
  have hP:0<((B:ℝ≥0)^n):=by positivity
  apply NNReal.eq
  unfold renewalTailA
  rw [Real.coe_toNNReal _ (renewalListScale_pos hB hP m).le]
  simp only [renewalListScale,anchorRad,NNReal.coe_pow,NNReal.coe_natCast]
  rw [inv_pow,←pow_sub₀ (B:ℝ) hBR.ne' hm]

/-- The physical tail normalized by its TRUE youngest window is
literally the finite list starting with B^(n−m), adjacent ratio
1/B and ending at 1, with actual retained phase family. -/
theorem renewalTailDomain_youngest_normalization {n B:ℕ}(hB:0<B)
    {a:ℝ≥0}(ha:0<a)(w:RenewalFamily (n+1))(C:Set (Spatial 1)){m:ℕ}(hm:m≤n):
    let d:=renewalYoungestLength B a n
    let g:RenewalFamily (n-m+1):=fun j=>renewalTailClocks m w ⟨j.val,by have:=j.isLt;omega⟩
    actualParabolicNormalizedDomain d (renewalTailDomain B a w C m)=
      renewalTailDomain B ((B:ℝ≥0)^(n-m)) g (renewalNormalizedCarrier d C) 0:=by
  intro d g
  have hd:0<d:=renewalYoungestLength_pos hB ha n
  rw [renewalTailDomain_parabolic_normalization hB ha hd,
    show a/d=(B:ℝ≥0)^n from renewalNormalizedYoungestLength hB ha n,
    renewalTailDomain_reindexed hB (by positivity :0<(B:ℝ≥0)^n) w _ hm,
    renewalTailA_normalizedYoungest hB hm]

end Caloric.Actual
