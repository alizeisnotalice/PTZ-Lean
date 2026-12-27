import Caloric.ActualBGPerronDefs
import Caloric.ActualInteriorExhaustion
import Caloric.ActualRenewalNestedMarkov

/-! Actual adaptive compact interior ball/cylinder exhaustion on the
same continuous backward Wiener path, with positive local radius
min(1,dist(z,Ωᶜ)/2) and finite exit. No probabilistic independence or
Perron inequality is assumed in the pathwise convergence theorem. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real
set_option maxHeartbeats 1800000

def bgLocalRadius {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):ℝ:=
  min 1 (infDist z Ωᶜ/2)

theorem bgLocalRadius_continuous {n:ℕ}(Ω:Set (SpaceTime n)):
    Continuous (bgLocalRadius Ω):=
  continuous_const.min ((continuous_infDist_pt Ωᶜ).div_const 2)

theorem bgLocalRadius_nonneg {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):
    0≤bgLocalRadius Ω z:=le_min (by norm_num) (div_nonneg infDist_nonneg (by norm_num))

theorem bgLocalRadius_pos {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω):0<bgLocalRadius Ω z:=by
  have h:0 < infDist z Ωᶜ:=(hΩ.isClosed_compl.notMem_iff_infDist_pos hC).mp
    (by simpa using hz)
  exact lt_min (by norm_num) (half_pos h)

theorem bgLocalClosedBall_inside {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω):
    closedBall z (bgLocalRadius Ω z)⊆Ω:=by
  intro w hw
  by_contra h
  have hpos:=bgLocalRadius_pos hΩ hC hz
  have hsep:infDist z Ωᶜ≤dist z w:=infDist_le_dist_of_mem h
  have hr:bgLocalRadius Ω z≤ infDist z Ωᶜ/2:=min_le_right _ _
  have hd:dist z w≤bgLocalRadius Ω z:=by simpa [dist_comm] using hw
  linarith

def bgLocalBall {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):Set (SpaceTime n):=
  ball z (bgLocalRadius Ω z)

def bgLocalTime {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n):ℝ≥0:=
  (exitTime .backward (bgLocalBall Ω z) z p).toNNReal

def bgLocalPoint {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n):SpaceTime n:=
  trajectory .backward z p (bgLocalTime Ω z p)

theorem bgLocalTime_finite {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n):
    exitTime .backward (bgLocalBall Ω z) z p≠⊤:=by
  let r:=bgLocalRadius Ω z
  let R:ℝ≥0:=Real.toNNReal (r^2)
  have hR:(R:ℝ)=r^2:=Real.coe_toNNReal _ (sq_nonneg _)
  have hRout:trajectory .backward z p R∉bgLocalBall Ω z:=by
    intro h
    change dist (trajectory .backward z p R) z<r at h
    rw [parabolic_dist,trajectory,timeValue_make,clockTime] at h
    have ht:√|(timeValue z.2-(R:ℝ))-timeValue z.2|=r:=by
      rw [show timeValue z.2-(R:ℝ)-timeValue z.2= -(R:ℝ) by ring,
        abs_neg,abs_of_nonneg (show 0≤(R:ℝ) from R.2),hR,Real.sqrt_sq (bgLocalRadius_nonneg Ω z)]
    rw [ht] at h
    exact (not_lt_of_ge (le_max_right _ _)) h
  exact (exitTime_ne_top_iff _ _ _ _).2 ⟨R,hRout⟩

/-- Borel joint time for the genuinely variable centered ball.
The witness parameter ranges over compact [0,R], so projection of
the closed distance inequality is closed. -/
theorem bgLocalTime_joint_measurable {n:ℕ}(Ω:Set (SpaceTime n)):
    Measurable (fun w:SpaceTime n×SpatialPath n=>bgLocalTime Ω w.1 w.2):=by
  have hM:Measurable (fun w:SpaceTime n×SpatialPath n=>
      exitTime .backward (bgLocalBall Ω w.1) w.1 w.2):=by
    apply measurable_of_Iic
    intro T
    by_cases hT:T=⊤
    · simp [hT]
    · let R:=T.toNNReal
      let I:=Icc (0:ℝ≥0) R
      letI:CompactSpace I:=isCompact_iff_compactSpace.mp isCompact_Icc
      let F (w:(SpaceTime n×SpatialPath n)×I):ℝ:=
        dist (trajectory .backward w.1.1 w.1.2 w.2.val) w.1.1
      have hF:Continuous F:=((actual_trajectory_all_continuous .backward).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).dist
        continuous_fst.fst
      let A: Set ((SpaceTime n×SpatialPath n)×I):=
        {w|bgLocalRadius Ω w.1.1≤F w}
      have hA:IsClosed A:=isClosed_le ((bgLocalRadius_continuous Ω).comp continuous_fst.fst) hF
      have he:(fun w:SpaceTime n×SpatialPath n=>exitTime .backward (bgLocalBall Ω w.1) w.1 w.2)⁻¹' Iic T
          =Prod.fst '' A:=by
        ext w
        rw [mem_preimage,mem_Iic,←ENNReal.coe_toNNReal hT,bgLocalBall,exitTime_le_iff_hit isOpen_ball]
        constructor
        · rintro ⟨u,hu,hout⟩
          change ¬dist (trajectory .backward w.1 w.2 u) w.1<bgLocalRadius Ω w.1 at hout
          exact ⟨(w,⟨u,(by positivity),hu⟩),le_of_not_gt hout,rfl⟩
        · rintro ⟨⟨q,u⟩,hu,rfl⟩
          change bgLocalRadius Ω q.1≤dist (trajectory .backward q.1 q.2 u.val) q.1 at hu
          refine ⟨u.val,u.property.2,?_⟩
          change ¬dist (trajectory .backward q.1 q.2 u.val) q.1 < bgLocalRadius Ω q.1
          exact not_lt_of_ge hu
      rw [he]
      exact (isClosedMap_fst_of_compactSpace _ hA).measurableSet
  exact ENNReal.measurable_toNNReal.comp hM

theorem bgLocalPoint_joint_measurable {n:ℕ}(Ω:Set (SpaceTime n)):
    Measurable (fun w:SpaceTime n×SpatialPath n=>bgLocalPoint Ω w.1 w.2):=
  (actual_trajectory_all_continuous .backward).measurable.comp
    (measurable_id.prodMk (bgLocalTime_joint_measurable Ω))

theorem bgLocalPoint_sphere {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0):
    dist (bgLocalPoint Ω z p) z=bgLocalRadius Ω z:=by
  have hIn:z∈bgLocalBall Ω z:=mem_ball_self (bgLocalRadius_pos hΩ hC hz)
  have h:=exitPoint_mem_frontier (c:=.backward) isOpen_ball hIn hp (bgLocalTime_finite Ω z p)
  exact frontier_ball_subset_sphere h

theorem bgLocalPoint_inside {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0):
    bgLocalPoint Ω z p∈Ω:=
  bgLocalClosedBall_inside hΩ hC hz (le_of_eq (bgLocalPoint_sphere hΩ hC hz hp))

theorem bgLocalTime_pos {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0):
    0<bgLocalTime Ω z p:=
  ENNReal.toNNReal_pos
    (exitTime_pos_of_start_inside (c:=.backward) isOpen_ball
      (mem_ball_self (bgLocalRadius_pos hΩ hC hz)) hp).ne'
    (bgLocalTime_finite Ω z p)

def bgChainTime {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n):ℕ→ℝ≥0
  | 0 => 0
  | j+1 => let s:=bgChainTime Ω z p j
    s+bgLocalTime Ω (trajectory .backward z p s) (spatialPathShift s p)

def bgChainPoint {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n)(j:ℕ):SpaceTime n:=
  trajectory .backward z p (bgChainTime Ω z p j)

theorem bgChainTime_measurable {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(j:ℕ):
    Measurable (fun p=>bgChainTime Ω z p j):=by
  induction j with
  |zero=>exact measurable_const
  |succ j ih=>
    let F (p:SpatialPath n):SpaceTime n×SpatialPath n:=
      (trajectory .backward z p (bgChainTime Ω z p j),spatialPathShift (bgChainTime Ω z p j) p)
    have hF:Measurable F:=((continuous_trajectory_joint .backward z).measurable.comp
      (measurable_id.prodMk ih)).prodMk
        ((spatialPathShift_joint_continuous n).measurable.comp (ih.prodMk measurable_id))
    have hG:Measurable (fun p:SpatialPath n=>bgLocalTime Ω (F p).1 (F p).2):=
      (bgLocalTime_joint_measurable Ω).comp hF
    change Measurable (fun p=>bgChainTime Ω z p j+bgLocalTime Ω (F p).1 (F p).2)
    exact ih.add hG

theorem bgChainPoint_measurable {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(j:ℕ):
    Measurable (fun p=>bgChainPoint Ω z p j):=
  (continuous_trajectory_joint .backward z).measurable.comp
    (measurable_id.prodMk (bgChainTime_measurable Ω z j))

theorem bgChainPoint_succ {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n)(j:ℕ):
    bgChainPoint Ω z p (j+1)=bgLocalPoint Ω (bgChainPoint Ω z p j)
      (spatialPathShift (bgChainTime Ω z p j) p):=by
  unfold bgChainPoint bgLocalPoint
  rw [bgChainTime,actual_trajectory_restart]

theorem bgShift_zero {n:ℕ}(p:SpatialPath n)(t:ℝ≥0):(spatialPathShift t p) 0=0:=by
  simp [spatialPathShift]

theorem bgChainPoint_inside {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0)(j:ℕ):
    bgChainPoint Ω z p j∈Ω:=by
  induction j with
  |zero=>simpa [bgChainPoint,bgChainTime,trajectory_zero _ _ _ hp] using hz
  |succ j ih=>
    rw [bgChainPoint_succ]
    exact bgLocalPoint_inside hΩ hC ih (bgShift_zero _ _)

theorem bgChainTime_mono {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)(p:SpatialPath n):
    Monotone (bgChainTime Ω z p):=
  monotone_nat_of_le_succ fun j=>le_add_of_nonneg_right (by positivity)

theorem bgChainTime_strict_before {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0)(j:ℕ):
    (bgChainTime Ω z p j:ℝ≥0∞)<exitTime .backward Ω z p:=by
  induction j with
  |zero=>simpa [bgChainTime] using (exitTime_pos_of_start_inside (c:=.backward) hΩ hz hp)
  |succ j ih=>
    let s:=bgChainTime Ω z p j
    let w:=bgChainPoint Ω z p j
    let q:=spatialPathShift s p
    let R:=bgLocalTime Ω w q
    have hw:=bgChainPoint_inside hΩ hC hz hp j
    have hsub:bgLocalBall Ω w⊆Ω:=ball_subset_closedBall.trans
      (bgLocalClosedBall_inside hΩ hC hw)
    have hM:=exitTime_mono_domain (c:=.backward) isOpen_ball hΩ hsub w q
    have hR:(R:ℝ≥0∞)=exitTime .backward (bgLocalBall Ω w) w q:=
      ENNReal.coe_toNNReal (bgLocalTime_finite Ω w q)
    have hle:(R:ℝ≥0∞)≤exitTime .backward Ω w q:=hR.trans_le hM
    have hEq:exitTime .backward Ω z p=(s:ℝ≥0∞)+exitTime .backward Ω w q:=
      exitTime_restart_eq hΩ z p s ih.le
    have he: bgChainTime Ω z p (j+1)=s+R:=rfl
    have hle':(bgChainTime Ω z p (j+1):ℝ≥0∞)≤exitTime .backward Ω z p:=by
      rw [he,ENNReal.coe_add,hEq]
      exact add_le_add (le_refl _) hle
    apply lt_of_le_of_ne hle'
    intro hfalse
    have hfin:exitTime .backward Ω z p≠⊤:=by rw [←hfalse];exact ENNReal.coe_ne_top
    have hT:(exitTime .backward Ω z p).toNNReal=bgChainTime Ω z p (j+1):=by
      rw [←hfalse,ENNReal.toNNReal_coe]
    have hOut:trajectory .backward z p (bgChainTime Ω z p (j+1))∉Ω:=by
      rw [←hT]
      exact (exitTime_isLeast hΩ hfin).1
    exact hOut (bgChainPoint_inside hΩ hC hz hp (j+1))

/-- The successive stopping points approach the true exit, not just
an arbitrary compact-exhaustion subsequence. Adjacent stops have
distance exactly the currently positive local radius. If their
limit were inside, continuity of the radius gives a contradiction. -/
theorem bgChainTime_tendsto_exit {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0)
    (hFin:exitTime .backward Ω z p≠⊤):
    Tendsto (bgChainTime Ω z p) atTop (𝓝 (exitTime .backward Ω z p).toNNReal):=by
  let T:ℝ≥0:=(exitTime .backward Ω z p).toNNReal
  let s:=bgChainTime Ω z p
  have hlt(j:ℕ):s j<T:=by
    rw [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hFin]
    exact bgChainTime_strict_before hΩ hC hz hp j
  have hB:BddAbove (range s):=⟨T,by rintro _ ⟨j,rfl⟩;exact (hlt j).le⟩
  let L:ℝ≥0:=⨆j,s j
  have hconv:Tendsto s atTop (𝓝 L):=tendsto_atTop_ciSup (bgChainTime_mono Ω z p) hB
  have hLT:L≤T:=ciSup_le fun j=>(hlt j).le
  have hEq:L=T:=by
    by_contra hneq
    have hL:L<T:=lt_of_le_of_ne hLT hneq
    let w:=trajectory .backward z p L
    have hw:w∈Ω:=trajectory_before_exit_mem hΩ (by
      rw [←ENNReal.coe_toNNReal hFin]
      exact_mod_cast hL)
    have hP:Tendsto (bgChainPoint Ω z p) atTop (𝓝 w):=
      (continuous_trajectory .backward z p).continuousAt.tendsto.comp hconv
    have hP':Tendsto (fun j=>bgChainPoint Ω z p (j+1)) atTop (𝓝 w):=
      hP.comp (tendsto_add_atTop_nat 1)
    have hdist:Tendsto (fun j=>dist (bgChainPoint Ω z p (j+1)) (bgChainPoint Ω z p j))
        atTop (𝓝 0):=by simpa using hP'.dist hP
    have hrad:Tendsto (fun j=>bgLocalRadius Ω (bgChainPoint Ω z p j)) atTop
        (𝓝 (bgLocalRadius Ω w)):=(bgLocalRadius_continuous Ω).continuousAt.tendsto.comp hP
    have he:(fun j=>dist (bgChainPoint Ω z p (j+1)) (bgChainPoint Ω z p j))=
        (fun j=>bgLocalRadius Ω (bgChainPoint Ω z p j)):=by
      funext j
      rw [bgChainPoint_succ]
      exact bgLocalPoint_sphere hΩ hC (bgChainPoint_inside hΩ hC hz hp j) (bgShift_zero _ _)
    rw [he] at hdist
    exact (bgLocalRadius_pos hΩ hC hw).ne' (tendsto_nhds_unique hrad hdist)
  simpa [hEq] using hconv

theorem bgChainPoint_tendsto_exit {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){z:SpaceTime n}(hz:z∈Ω){p:SpatialPath n}(hp:p 0=0)
    (hFin:exitTime .backward Ω z p≠⊤):
    Tendsto (bgChainPoint Ω z p) atTop (𝓝 (exitPoint .backward Ω z p)):=
  (continuous_trajectory .backward z p).continuousAt.tendsto.comp
    (bgChainTime_tendsto_exit hΩ hC hz hp hFin)

end Caloric.Actual
