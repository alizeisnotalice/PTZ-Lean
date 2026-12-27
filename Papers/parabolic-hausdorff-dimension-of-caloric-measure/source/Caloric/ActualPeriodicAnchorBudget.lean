import Caloric.ActualWaitThenHitBound
import Caloric.ActualPeriodicBlockGeometry
import Caloric.ActualPointThenAnchorBudget
import Caloric.ActualAnchorLiteralDelay

/-! Exact fourteen-unit uniform probability (2^-13) for the
literal periodic block obstacle of the source. The anchor
input is the original all-window closed set and actual
verified anchor theorem; the intermediate block start and
nearest integer are selected without any independence of a
randomly selected future. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 2000000

theorem actual_nearest_integer (x:Spatial 1):
    ∃j:ℤ,|x 0-(renewalScalarPoint (j:ℝ)) 0|≤1/2:=by
  let j:ℤ:=⌊x 0+1/2⌋
  have hL:(j:ℝ)≤x 0+1/2:=Int.floor_le _
  have hR:x 0+1/2<(j:ℝ)+1:=Int.lt_floor_add_one _
  refine ⟨j,?_⟩
  change |x 0-(j:ℝ)|≤1/2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def actualSourceBlock (C:Set (Spatial 1))(B:ℕ)(onset:ℕ→ℤ→ℝ):Set (SpaceTime 1):=
  compactAbsorbingTarget C B 1 onset none∩{z|0≤timeValue z.2∧timeValue z.2≤7}

theorem actualSourceBlock_closed {C:Set (Spatial 1)}(hC:IsClosed C)(B:ℕ)(onset:ℕ→ℤ→ℝ):
    IsClosed (actualSourceBlock C B onset):=
  (compactAbsorbingTarget_closed hC B 1 onset none).inter
    ((isClosed_Icc: IsClosed (Icc (0:ℝ) 7)).preimage (continuous_timeValue.comp continuous_snd))

/-- The original anchor theorem survives the restriction to
the true [0,7] block whenever the starting time lies within
its first unit (forward), or its last unit (backward). -/
theorem actualSourceBlock_anchor {K:ℕ}(hK:16≤K)
    {C:Set (Spatial 1)}(hC:IsCompact C){x:Spatial 1}(hx:x∈C)
    (onset:ℕ→ℤ→ℝ)(hSep:∀k i j,i<j→26*anchorRad (2*K) k≤onset k j-onset k i)
    (c:Clock)(s:ℝ)(hs:match c with | .forward=>0≤s∧s≤1 | .backward=>6≤s∧s≤7):
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime c (actualSourceBlock C (2*K) onset)ᶜ (x,timeMake s) p≤5}:=by
  let D:=compactAbsorbingTarget C (2*K) 1 onset none
  have hD:IsClosed D:=compactAbsorbingTarget_closed hC.isClosed _ _ _ _
  have hB:IsClosed (actualSourceBlock C (2*K) onset):=actualSourceBlock_closed hC.isClosed _ _
  have hA:=actual_literal_anchor_hit hK c (a:=1) (by norm_num) onset
    (by simpa using hSep) hC hx none s
  simp only [ENNReal.coe_one,mul_one] at hA
  change (1/4096:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime c Dᶜ (x,timeMake s) p≤5} at hA
  apply hA.trans
  apply measure_mono
  intro p hp
  obtain ⟨t,ht,hHit⟩:∃t≤(5:ℝ≥0),t∈hitTimes c Dᶜ (x,timeMake s) p:=
    (exitTime_le_iff_hit hD.isOpen_compl (x,timeMake s) p 5).mp hp
  apply (exitTime_le_iff_hit hB.isOpen_compl (x,timeMake s) p 5).mpr
  refine ⟨t,ht,?_⟩
  have hD' :trajectory c (x,timeMake s) p t∈D:=not_not.mp hHit
  have hT:timeValue (trajectory c (x,timeMake s) p t).2∈Icc (0:ℝ) 7:=by
    have ht':(t:ℝ)≤5:=by exact_mod_cast ht
    have ht0:0≤(t:ℝ):=t.2
    cases c
    · change 6≤s∧s≤7 at hs
      change 0≤s-(t:ℝ)∧s-(t:ℝ)≤7
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
    · change 0≤s∧s≤1 at hs
      change 0≤s+(t:ℝ)∧s+(t:ℝ)≤7
      exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  exact not_not_intro ⟨hD',hT⟩

/-- The next actual complete block begins at most eight time
units later. The Bool label records literal direct/reflected
copies rather than replacing the period by an untracked shift. -/
theorem actualPeriodic_next_block (s:ℝ):
    ∃(m:ℤ)(b:Bool),let a:=16*(m:ℝ)-15/2+(if b then 8 else 0); s≤a∧a≤s+8:=by
  let m:ℤ:=⌊(s+15/2)/16⌋
  have hL:(m:ℝ)≤(s+15/2)/16:=Int.floor_le _
  have hR:(s+15/2)/16<(m:ℝ)+1:=Int.lt_floor_add_one _
  by_cases hs:s≤16*(m:ℝ)-15/2+8
  · exact ⟨m,true,by simp;constructor <;> linarith⟩
  · exact ⟨m+1,false,by simp;constructor <;> linarith⟩

/-- Every actual integer anchor reached during the first unit
of a real copy has the literal five-unit anchor budget in the
entire periodic obstacle. The comparison is pathwise. -/
theorem actualPeriodic_anchor_in_block {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hAnchor:∀c:Clock,∀s:ℝ,(match c with | .forward=>0≤s∧s≤1 | .backward=>6≤s∧s≤7)→
      (1/4096:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime c Dᶜ (renewalScalarPoint 0,timeMake s) p≤5})
    (j m:ℤ)(b:Bool){u:ℝ≥0}(hu:u≤1):
    let a:=16*(m:ℝ)-15/2+(if b then 8 else 0)
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward (actualPeriodicObstacle D)ᶜ (renewalScalarPoint (j:ℝ),timeMake (a+(u:ℝ))) p≤5}:=by
  intro a
  let Ω:=(actualPeriodicObstacle D)ᶜ
  have hΩ:IsOpen Ω:=(actualPeriodicObstacle_closed hD hX hT).isOpen_compl
  have huR:(u:ℝ)≤1:=by exact_mod_cast hu
  cases b
  · have h:=hAnchor .forward (u:ℝ) ⟨u.2,huR⟩
    apply h.trans
    apply measure_mono
    intro p hp
    obtain ⟨t,ht,hHit⟩:∃t≤(5:ℝ≥0),t∈hitTimes .forward Dᶜ (renewalScalarPoint 0,timeMake (u:ℝ)) p:=
      (exitTime_le_iff_hit hD.isClosed.isOpen_compl _ _ 5).mp hp
    apply (exitTime_le_iff_hit hΩ _ _ 5).mpr
    refine ⟨t,ht,?_⟩
    have hP:trajectory .forward (renewalScalarPoint 0,timeMake (u:ℝ)) p t∈D:=not_not.mp hHit
    apply not_not_intro
    refine mem_iUnion.mpr ⟨(j,m,false),trajectory .forward (renewalScalarPoint 0,timeMake (u:ℝ)) p t,?_,?_⟩
    · simpa [actualPeriodicBase] using hP
    · rw [actualPeriodicTranslation,actualBlockTranslate_trajectory]
      congr 1
      apply Prod.ext
      · ext i;fin_cases i;simp [renewalScalarPoint,actualBlockTranslate,actualBlockReflect]
      · change timeMake ((u:ℝ)+(16*(m:ℝ)-15/2))=timeMake (a+(u:ℝ))
        unfold a
        simp
        ring
  · have h:=hAnchor .backward (7-(u:ℝ)) ⟨by linarith,by linarith [u.2]⟩
    apply h.trans
    apply measure_mono
    intro p hp
    obtain ⟨t,ht,hHit⟩:∃t≤(5:ℝ≥0),t∈hitTimes .backward Dᶜ (renewalScalarPoint 0,timeMake (7-(u:ℝ))) p:=
      (exitTime_le_iff_hit hD.isClosed.isOpen_compl _ _ 5).mp hp
    apply (exitTime_le_iff_hit hΩ _ _ 5).mpr
    refine ⟨t,ht,?_⟩
    have hP:trajectory .backward (renewalScalarPoint 0,timeMake (7-(u:ℝ))) p t∈D:=not_not.mp hHit
    apply not_not_intro
    refine mem_iUnion.mpr ⟨(j,m,true),actualBlockReflect 15 (trajectory .backward (renewalScalarPoint 0,timeMake (7-(u:ℝ))) p t),?_,?_⟩
    · simpa [actualPeriodicBase] using (mem_image_of_mem (actualBlockReflect 15) hP)
    · rw [actualPeriodicTranslation,actualBlockReflect_trajectory,actualBlockTranslate_trajectory]
      change trajectory .forward _ p t=trajectory .forward _ p t
      congr 1
      apply Prod.ext
      · ext i;fin_cases i;simp [renewalScalarPoint,actualBlockTranslate,actualBlockReflect]
      · change timeMake (15-(7-(u:ℝ))+(16*(m:ℝ)-15/2))=timeMake (a+(u:ℝ))
        unfold a
        simp
        ring

theorem actualPeriodic_forward_fourteen {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hAnchor:∀c:Clock,∀s:ℝ,(match c with | .forward=>0≤s∧s≤1 | .backward=>6≤s∧s≤7)→
      (1/4096:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime c Dᶜ (renewalScalarPoint 0,timeMake s) p≤5})
    (z:SpaceTime 1):
    (1/8192:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime .forward (actualPeriodicObstacle D)ᶜ z p≤14}:=by
  let Ω:=(actualPeriodicObstacle D)ᶜ
  have hΩ:IsOpen Ω:=(actualPeriodicObstacle_closed hD hX hT).isOpen_compl
  let s:=timeValue z.2
  obtain ⟨m,b,h⟩:=actualPeriodic_next_block s
  let a:=16*(m:ℝ)-15/2+(if b then 8 else 0)
  have hB:s≤a∧a≤s+8:=h
  let u:=Real.toNNReal (a-s)
  have huR:(u:ℝ)=a-s:=Real.coe_toNNReal _ (sub_nonneg.2 hB.1)
  have hu:u≤8:=by exact_mod_cast (show (u:ℝ)≤8 by rw [huR];linarith [hB.2])
  have hAfter:∀x:Spatial 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward Ω (x,timeMake a) p≤6}:=by
    intro x
    obtain ⟨j,hj⟩:=actual_nearest_integer x
    apply actual_point_then_anchor_six hΩ x a _ hj
    intro v hv
    exact actualPeriodic_anchor_in_block hD hX hT hAnchor j m b hv
  have hAfter':∀y:Spatial 1,(1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime .forward Ω (y,timeMake (clockTime .forward s u)) p≤6}:=by
    intro y
    change _≤wienerMeasure 1 {p|exitTime .forward Ω (y,timeMake (s+(u:ℝ))) p≤6}
    rw [huR,show s+(a-s)=a by ring]
    exact hAfter y
  have hWait:=actual_wait_then_hit_bound hΩ .forward z.1 s u 6 (a:=1/8192) hAfter' 
  have hZ:z=(z.1,timeMake s):=by simp [s]
  rw [←hZ] at hWait
  apply hWait.trans
  apply measure_mono
  intro p hp
  have hU:u+6≤(14:ℝ≥0):=by linarith
  change exitTime .forward Ω z p≤((u+6:ℝ≥0):ℝ≥0∞) at hp
  change exitTime .forward Ω z p≤(14:ℝ≥0∞)
  exact hp.trans (by exact_mod_cast hU)

theorem actualPeriodic_both_clocks_fourteen {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hAnchor:∀c:Clock,∀s:ℝ,(match c with | .forward=>0≤s∧s≤1 | .backward=>6≤s∧s≤7)→
      (1/4096:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime c Dᶜ (renewalScalarPoint 0,timeMake s) p≤5})
    (c:Clock)(z:SpaceTime 1):
    (1/8192:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime c (actualPeriodicObstacle D)ᶜ z p≤14}:=by
  cases c
  · have h:=actualPeriodic_forward_fourteen hD hX hT hAnchor (timeReflect z)
    apply h.trans
    apply measure_mono
    intro p hp
    have hSym:timeReflect '' (actualPeriodicObstacle D)ᶜ=(actualPeriodicObstacle D)ᶜ:=by
      have hInv:=timeReflect_involutive (n:=1)
      rw [image_compl_eq hInv.bijective,actualPeriodicObstacle_timeReflect]
    have he:=reflection_exitTime .backward (actualPeriodicObstacle D)ᶜ z p
    rw [hSym] at he
    change exitTime .backward (actualPeriodicObstacle D)ᶜ z p≤14
    rwa [←he]
  · exact actualPeriodic_forward_fourteen hD hX hT hAnchor z

theorem actualSourceBlock_compact {C:Set (Spatial 1)}(hC:IsCompact C)
    (B:ℕ)(onset:ℕ→ℤ→ℝ):IsCompact (actualSourceBlock C B onset):=by
  let R:Set (SpaceTime 1):=paraMake '' (C×ˢ Icc (0:ℝ) 7)
  have hR:IsCompact R:=(hC.prod isCompact_Icc).image continuous_paraMake
  apply hR.of_isClosed_subset (actualSourceBlock_closed hC.isClosed B onset)
  intro z hz
  have h1:z.1∈C:=hz.1.1
  have h2:timeValue z.2∈Icc (0:ℝ) 7:=hz.2
  exact ⟨paraValue z,⟨h1,h2⟩,paraMake_value z⟩

theorem actualPhysicalCantor_unit_bound {ρ:ℝ}(hρ:0≤ρ)(hρ3:ρ≤1/3):
    ∀x∈renewalPhysicalCantor ρ,|x 0|≤1:=by
  have hρ1:ρ<1:=by linarith
  intro x hx
  have hNon:=renewalPhysicalCantor_nonpositive hρ hx
  rw [abs_of_nonpos hNon]
  rw [renewalPhysicalCantor,renewalScalarPoint_image_coord] at hx
  obtain ⟨e,he⟩:=hx
  rw [←he]
  unfold cantorValue
  have hTail:=cantor_tail_bounds hρ hρ1 e 0
  simp only [Nat.add_zero,pow_zero] at hTail
  have hB:(1/2:ℝ)^18/(1-ρ)≤1:=by
    apply (div_le_iff₀ (sub_pos.2 hρ1)).2
    norm_num
    linarith
  have h:=mul_le_mul_of_nonneg_left hTail.2 (by norm_num:0≤(1/2:ℝ)^18)
  rw [←mul_div_assoc,mul_one] at h
  linarith

/-- No abstract anchor premise remains in the original source
periodic fourteen-unit estimate, for every genuine admissible
infinite family of windows and literal original Cantor carrier. -/
theorem actualSourcePeriodic_fourteen {K:ℕ}(hK:16≤K)
    {ρ:ℝ}(hρ:0≤ρ)(hρ3:ρ≤1/3)
    (onset:ℕ→ℤ→ℝ)(hSep:∀k i j,i<j→26*anchorRad (2*K) k≤onset k j-onset k i)
    (c:Clock)(z:SpaceTime 1):
    (1/8192:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime c (actualPeriodicObstacle (actualSourceBlock (renewalPhysicalCantor ρ) (2*K) onset))ᶜ z p≤14}:=by
  let C:=renewalPhysicalCantor ρ
  have hC:IsCompact C:=renewalPhysicalCantor_compact hρ (by linarith)
  let D:=actualSourceBlock C (2*K) onset
  exact actualPeriodic_both_clocks_fourteen (actualSourceBlock_compact hC _ _)
    (fun y hy=>actualPhysicalCantor_unit_bound hρ hρ3 y.1 hy.1.1)
    (fun y hy=>hy.2)
    (fun c s hs=>actualSourceBlock_anchor hK hC (renewalPhysicalCantor_zero ρ) onset hSep c s hs) c z

end Caloric.Actual
