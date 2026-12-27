import Caloric.ActualImmediateReturn
import Caloric.ActualPositiveAnchorHit
import Caloric.ActualPeriodicAnchorBudget

/-! Literal closed old windows, true positive-lag anchor return at
an actual good scale, and almost sure immediate hit at every point
with arbitrarily fine good scales. Both physical time directions. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

def actualGoodScale (c:Clock)(B:ℕ)(u:ℕ→ℤ→ℝ)(m:ℕ)(T:ℝ):Prop:=
  ∀ i<m,∀j:ℤ,match c with
  | .forward=>u i j∉Icc T (T+5*anchorRad B m)
  | .backward=>u i j+anchorRad B i∉Icc (T-5*anchorRad B m) T

theorem actualGoodScale_old_closed {c:Clock}{B:ℕ}{u:ℕ→ℤ→ℝ}{m i:ℕ}{T:ℝ}
    (hGood:actualGoodScale c B u m T)(hi:i<m)
    (hClosed:T∉clockOpenWindows (anchorRad B i) (u i))
    {s:ℝ≥0}(hs:(s:ℝ)≤5*anchorRad B m):
    clockTime c T s∉clockOpenWindows (anchorRad B i) (u i):=by
  intro h
  obtain ⟨j,hj⟩:=mem_iUnion.mp h
  have hjGood:=hGood i hi j
  cases c
  · change u i j<T-(s:ℝ) ∧ T-(s:ℝ)<u i j+anchorRad B i at hj
    change u i j+anchorRad B i∉Icc (T-5*anchorRad B m) T at hjGood
    apply hClosed
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    constructor
    · linarith [hj.1,s.2]
    · by_contra! hEnd
      apply hjGood
      exact ⟨by linarith [hj.2],hEnd⟩
  · change u i j<T+(s:ℝ) ∧ T+(s:ℝ)<u i j+anchorRad B i at hj
    change u i j∉Icc T (T+5*anchorRad B m) at hjGood
    apply hClosed
    apply mem_iUnion.mpr
    refine ⟨j,?_⟩
    constructor
    · by_contra! hStart
      exact hjGood ⟨hStart,by linarith [hj.1]⟩
    · linarith [hj.2,s.2]

theorem anchorRad_add (B i j:ℕ):anchorRad B (i+j)=anchorRad B i*anchorRad B j:=by
  unfold anchorRad;rw [pow_add]

theorem actual_good_scale_positive_hit {K:ℕ}(hK:16≤K)
    {C:Set (Spatial 1)}(hC:IsCompact C)(u:ℕ→ℤ→ℝ)
    (hSep:∀k i j,i<j→26*anchorRad (2*K) k≤u k j-u k i)
    (c:Clock)(x:Spatial 1)(T:ℝ)(m:ℕ)
    (hx:(x,timeMake T)∈compactAbsorbingTarget C (2*K) 1 u none)
    (hGood:actualGoodScale c (2*K) u m T):
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      (actualPositiveHit c (compactAbsorbingTarget C (2*K) 1 u none)ᶜ
        (x,timeMake T) (5*Real.toNNReal (anchorRad (2*K) m))):=by
  let B:=2*K
  have hB:0<B:=by dsimp [B];omega
  let a:ℝ≥0:=Real.toNNReal (anchorRad B m)
  have ha:0<a:=Real.toNNReal_pos.mpr (anchorRad_pos hB _)
  have haEq:(a:ℝ)=anchorRad B m:=Real.coe_toNNReal _ (anchorRad_pos hB _).le
  let v (k:ℕ)(j:ℤ):ℝ:=u (m+k) j
  have hSep':∀k i j,i<j→26*(a:ℝ)*anchorRad B k≤v k j-v k i:=by
    intro k i j hij
    have h:=hSep (m+k) i j hij
    change 26*anchorRad B (m+k)≤v k j-v k i at h
    rw [anchorRad_add] at h
    rw [haEq,mul_assoc]
    exact h
  have h:=actual_scaled_anchor_positive_hit hK c T ha v x hSep'
  apply h.trans
  apply measure_mono
  intro p hp
  obtain ⟨s,hs,hHit⟩:=hp
  change p∈actualPositiveHit c (compactAbsorbingTarget C B 1 u none)ᶜ (x,timeMake T) (5*a)
  refine ⟨s,ha.trans_le hs.1,hs.2,?_⟩
  have hsR:(s:ℝ)≤5*anchorRad B m:=by
    have hR:(s:ℝ)≤5*(a:ℝ):=by exact_mod_cast hs.2
    rwa [haEq] at hR
  -- The spatial coordinate is the original anchor x. For old levels
  -- use good-scale persistence; for all later levels use the exact tail.
  change (trajectory c (x,timeMake T) p s).1=x ∧
    ∀k,clockTime c T s∉clockOpenWindows ((a:ℝ)*anchorRad B k) (v k) at hHit
  change ¬trajectory c (x,timeMake T) p s∈(compactAbsorbingTarget C B 1 u none)ᶜ
  apply not_not_intro
  change (trajectory c (x,timeMake T) p s).1∈C ∧
    ∀k,True→clockTime c T s∉clockOpenWindows (1*anchorRad B k) (u k)
  refine ⟨hHit.1.symm ▸ hx.1,?_⟩
  intro i _
  simp only [one_mul]
  by_cases hi:i<m
  · apply actualGoodScale_old_closed hGood hi
    · simpa using hx.2 i trivial
    · simpa only [haEq] using hsR
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
    have hK':=hHit.2 k
    rwa [haEq,←anchorRad_add] at hK'

/-- Source local germ, with the exact active strip restriction.
The hypothesis is the quantified absence of all coarser onsets,
not an assumed regularity or harmonic-measure statement. -/
theorem actual_good_scales_immediate {K:ℕ}(hK:16≤K)
    {C:Set (Spatial 1)}(hC:IsCompact C)(u:ℕ→ℤ→ℝ)
    (hSep:∀k i j,i<j→26*anchorRad (2*K) k≤u k j-u k i)
    (c:Clock)(x:Spatial 1)(T:ℝ)
    (hx:(x,timeMake T)∈actualSourceBlock C (2*K) u)
    (hT:0<T∧T<7)
    (hFine:∀N:ℕ,∃m≥N,actualGoodScale c (2*K) u m T):
    wienerMeasure 1 (actualImmediateReturn c (actualSourceBlock C (2*K) u)ᶜ (x,timeMake T))=1:=by
  let B:=2*K
  have hB:1<B:=by dsimp [B];omega
  let D:=compactAbsorbingTarget C B 1 u none
  let E:=actualSourceBlock C B u
  have hE:IsClosed E:=actualSourceBlock_closed hC.isClosed _ _
  change wienerMeasure 1 (actualImmediateReturn c Eᶜ (x,timeMake T))=1
  have hEC:(Eᶜ)ᶜ.Nonempty:=by rw [compl_compl];exact ⟨_,hx⟩
  refine actualImmediateReturn_of_small_hits (c:=c) hE.isOpen_compl hEC (x,timeMake T)
    (q:=1/4096) (by norm_num) ?_
  intro s hs
  let ε:=min (s:ℝ) (min T (7-T))
  have hε:0<ε:=lt_min hs (lt_min hT.1 (by linarith [hT.2]))
  have hLim:Tendsto (fun m=>5*anchorRad B m) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul (anchorRad_tendsto hB)
  obtain ⟨N,hN⟩:=eventually_atTop.1 (hLim.eventually (gt_mem_nhds hε))
  obtain ⟨m,hm,hGood⟩:=hFine N
  have hsmall:5*anchorRad B m<ε:=hN m hm
  have hTest:=actual_good_scale_positive_hit hK hC u hSep c x T m hx.1 hGood
  apply hTest.trans
  apply measure_mono
  intro p hp
  obtain ⟨t,ht,htb,hHit⟩:=hp
  have htb':(t:ℝ)≤5*anchorRad B m:=by
    have hR:(t:ℝ)≤5*(Real.toNNReal (anchorRad B m):ℝ):=by exact_mod_cast htb
    rwa [Real.coe_toNNReal _ (anchorRad_pos (zero_lt_one.trans hB) _).le] at hR
  have htε:(t:ℝ)<ε:=htb'.trans_lt hsmall
  refine ⟨t,ht,?_,?_⟩
  · exact_mod_cast htε.le.trans (min_le_left _ _)
  · apply not_not_intro
    refine ⟨not_not.mp hHit,?_⟩
    have hT1:(t:ℝ)≤T:=htε.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hT2:(t:ℝ)≤7-T:=htε.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    change 0≤clockTime c T t ∧ clockTime c T t≤7
    cases c <;> unfold clockTime <;>
      constructor <;> linarith [hT.1,hT.2,t.2,hT1,hT2]

end Caloric.Actual
