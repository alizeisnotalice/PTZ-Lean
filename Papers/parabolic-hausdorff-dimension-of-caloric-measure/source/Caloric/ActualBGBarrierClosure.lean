import Caloric.ActualBGAnalyticClosure

/-! Actual analytic closure under positive smooth barrier series. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real Function
set_option maxHeartbeats 1800000

def bgBarrierPartial {n:ℕ}(w:ℕ→OrdinaryST n→ℝ)(j:ℕ)(z:OrdinaryST n):ℝ:=
  ∑i∈Finset.range j,w i z

theorem bgBarrierPartial_smooth {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hw:∀j,ContDiff ℝ 2 (w j))(j:ℕ):
    ContDiff ℝ 2 (bgBarrierPartial w j):=by
  induction j with
  |zero=>
    have he:bgBarrierPartial w 0=fun _=>0:=by funext y;simp [bgBarrierPartial]
    rw [he]
    exact contDiff_const
  |succ j ih=>
    have he:bgBarrierPartial w (j+1)=fun y=>bgBarrierPartial w j y+w j y:=by
      funext y;simp [bgBarrierPartial,Finset.sum_range_succ]
    rw [he]
    exact ih.add (hw j)

theorem bgBarrierPartial_defect {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hw:∀j,ContDiff ℝ 2 (w j))(hP:∀j z,physDefect (w j) z≤0)(j:ℕ)(z:OrdinaryST n):
    physDefect (bgBarrierPartial w j) z≤0:=by
  induction j with
  |zero=>
    have hz:bgBarrierPartial w 0=fun _=>0:=by funext y;simp [bgBarrierPartial]
    rw [hz]
    have h1(e:OrdinaryST n):ordinaryPartial e (fun _=>0)=fun _=>0:=by
      funext y;simp [ordinaryPartial]
    unfold physDefect physLap ordinarySecond
    simp_rw [h1,Finset.sum_const_zero,sub_zero]
    exact le_rfl
  |succ j ih=>
    have he:bgBarrierPartial w (j+1)=fun y=>bgBarrierPartial w j y+w j y:=by
      funext y;simp [bgBarrierPartial,Finset.sum_range_succ]
    rw [he,bgSmooth_add_defect (bgBarrierPartial_smooth hw j) (hw j)]
    exact add_nonpos ih (hP j z)

theorem bgBarrierPartial_mono {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hW:∀j z,0≤w j z)(z:OrdinaryST n):Monotone (fun j=>bgBarrierPartial w j z):=by
  apply monotone_nat_of_le_succ
  intro j
  simp only [bgBarrierPartial,Finset.sum_range_succ]
  linarith [hW j z]

theorem bgBarrierPartial_nonneg {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hW:∀j z,0≤w j z)(j:ℕ)(z:OrdinaryST n):0≤bgBarrierPartial w j z:=
  Finset.sum_nonneg fun i _=>hW i z

theorem bgBarrierPartial_ofReal {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hW:∀j z,0≤w j z)(j:ℕ)(z:OrdinaryST n):
    ENNReal.ofReal (bgBarrierPartial w j z)=∑i∈Finset.range j,ENNReal.ofReal (w i z):=by
  unfold bgBarrierPartial
  exact ENNReal.ofReal_sum_of_nonneg (fun i _=>hW i z)

theorem bgBarrierPartial_sup {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hW:∀j z,0≤w j z)(z:OrdinaryST n):
    (⨆j,ENNReal.ofReal (bgBarrierPartial w j z))=∑'j,ENNReal.ofReal (w j z):=by
  simp_rw [bgBarrierPartial_ofReal hW]
  exact ENNReal.tsum_eq_iSup_nat.symm

def bgUpperBarrierSum {n:ℕ}(u:SpaceTime n→ℝ)(w:ℕ→OrdinaryST n→ℝ)(z:SpaceTime n):EReal:=
  ⨆j,((u z+bgBarrierPartial w j (paraValue z):ℝ):EReal)

theorem bgUpperBarrierSum_ge_base {n:ℕ}(u:SpaceTime n→ℝ)(w:ℕ→OrdinaryST n→ℝ)(z:SpaceTime n):
    (u z:EReal)≤bgUpperBarrierSum u w z:=by
  simpa [bgUpperBarrierSum,bgBarrierPartial] using
    le_iSup (fun j:ℕ=>((u z+bgBarrierPartial w j (paraValue z):ℝ):EReal)) 0

theorem bgUpperBarrierSum_hypertemperature {n:ℕ}{Ω:Set (SpaceTime n)}
    {u:SpaceTime n→ℝ}(hu:ContinuousOn u Ω)(hA:bgLocalCaloricApprox Ω u)
    {w:ℕ→OrdinaryST n→ℝ}(hw:∀j,ContDiff ℝ 2 (w j))
    (hW:∀j z,0≤w j z)(hP:∀j z,physDefect (w j) z≤0):
    bgHypertemperature Ω (bgUpperBarrierSum u w):=by
  apply bg_increasing_real_hypertemperature (fun j z=>u z+bgBarrierPartial w j (paraValue z))
  · intro j
    exact hu.add ((bgBarrierPartial_smooth hw j).continuous.comp continuous_paraValue).continuousOn
  · intro z hz j k hjk
    exact add_le_add le_rfl (bgBarrierPartial_mono hW (paraValue z) hjk)
  · intro j
    exact bg_add_smooth_supersolution_of_approx hu hA (bgBarrierPartial w j)
      (bgBarrierPartial_smooth hw j) (bgBarrierPartial_defect hw hP j)

theorem bgUpperBarrierSum_boundary {n:ℕ}{Ω:Set (SpaceTime n)}(f:SpaceTime n→ℝ)
    {u:SpaceTime n→ℝ}{F:Set (SpaceTime n)}{w:ℕ→OrdinaryST n→ℝ}
    (hw:∀j,ContDiff ℝ 2 (w j))(hW:∀j z,0≤w j z)
    {L:ℝ}(hL:∀z,L≤u z)
    (hInf:∀e∈F,∑'j,ENNReal.ofReal (w j (paraValue e))=⊤)
    (hGood:∀e∈bgEssentialBoundary Ω \ F,Tendsto u (𝓝[bgBoundaryApproach Ω e] e) (𝓝 (f e))):
    bgPerronBoundaryLower Ω f (bgUpperBarrierSum u w):=by
  intro e he η hη
  by_cases hF:e∈F
  · have hSup:=bgBarrierPartial_sup hW (paraValue e)
    rw [hInf e hF] at hSup
    let R:ℝ:=max 0 (f e-η-L)+1
    have hR:0<R:=by unfold R;positivity
    have hLt:ENNReal.ofReal R<⨆j,ENNReal.ofReal (bgBarrierPartial w j (paraValue e)):=by
      rw [hSup];exact ENNReal.ofReal_lt_top
    obtain ⟨N,hN⟩:=lt_iSup_iff.mp hLt
    have hN':R<bgBarrierPartial w N (paraValue e):=by
      by_contra! hNot
      exact hN.not_ge (ENNReal.ofReal_le_ofReal hNot)
    have hNear:∀ᶠz in 𝓝[bgBoundaryApproach Ω e] e,f e-η-L<bgBarrierPartial w N (paraValue z):=by
      have hc:Continuous fun z=>bgBarrierPartial w N (paraValue z):=
        (bgBarrierPartial_smooth hw N).continuous.comp continuous_paraValue
      apply nhdsWithin_le_nhds
      apply hc.continuousAt.eventually
      apply Ioi_mem_nhds
      have hR':f e-η-L<R:=by unfold R;linarith [le_max_right 0 (f e-η-L)]
      exact hR'.trans hN'
    filter_upwards [hNear] with z hz
    exact (EReal.coe_le_coe_iff.mpr (by linarith [hL z])).trans
      (le_iSup (fun j=>((u z+bgBarrierPartial w j (paraValue z):ℝ):EReal)) N)
  · have ht:=hGood e ⟨he,hF⟩
    filter_upwards [ht.eventually (Ioi_mem_nhds (show f e-η<f e by linarith))] with z hz
    exact (EReal.coe_le_coe_iff.mpr hz.le).trans (bgUpperBarrierSum_ge_base u w z)

theorem bgUpperBarrierSum_small_at_pole {n:ℕ}{u:SpaceTime n→ℝ}
    {w:ℕ→OrdinaryST n→ℝ}(hW:∀j z,0≤w j z)(z:SpaceTime n){ε:ℝ}(hε:0≤ε)
    (hS:∑'j,ENNReal.ofReal (w j (paraValue z))≤ENNReal.ofReal ε):
    bgUpperBarrierSum u w z≤((u z+ε:ℝ):EReal):=by
  apply iSup_le
  intro j
  apply EReal.coe_le_coe_iff.mpr
  have hP:ENNReal.ofReal (bgBarrierPartial w j (paraValue z))≤ENNReal.ofReal ε:=by
    rw [bgBarrierPartial_ofReal hW]
    exact (ENNReal.sum_le_tsum _).trans hS
  have hR:= (ENNReal.ofReal_le_ofReal_iff hε).mp hP
  linarith


end Caloric.Actual
