import Caloric.ActualBGPerronResolution

/-! Actual analytical TW polarity: a genuine nonnegative
comparison hypertemperature on the whole parabolic space, infinite
on the exceptional carrier, finite on a dense set. The underlying
smooth supersolution series is already a real verified construction,
not a stochastic no-hit definition. Source-only until elaboration. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Real Metric
set_option maxHeartbeats 1500000

/-- The analytic polar condition used for the source BG comparison:
a nonnegative supertemperature (comparison and finite everywhere on
a dense set) with infinite values on E. -/
def bgAnalyticallyHeatPolar {n:ℕ}(E:Set (SpaceTime n)):Prop:=
  ∃ V:SpaceTime n→EReal,bgHypertemperature univ V ∧
    (∀z,0≤V z) ∧ Dense {z|V z≠⊤} ∧ ∀z∈E,V z=⊤

def bgPureBarrier {n:ℕ}(w:ℕ→OrdinaryST n→ℝ)(z:SpaceTime n):EReal:=
  ⨆j,(bgBarrierPartial w j (paraValue z):EReal)

theorem bgPureBarrier_nonneg {n:ℕ}(w:ℕ→OrdinaryST n→ℝ)(z:SpaceTime n):
    0≤bgPureBarrier w z:=by
  unfold bgPureBarrier
  simpa [bgBarrierPartial] using le_iSup
    (fun j:ℕ=>(bgBarrierPartial w j (paraValue z):EReal)) 0

theorem bgPureBarrier_eq_coe_series {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hw:∀j z,0≤w j z)(z:SpaceTime n):
    bgPureBarrier w z=((∑'j,ENNReal.ofReal (w j (paraValue z)):ℝ≥0∞):EReal):=by
  let S:ℝ≥0∞:=∑'j,ENNReal.ofReal (w j (paraValue z))
  have hS:(⨆j,ENNReal.ofReal (bgBarrierPartial w j (paraValue z)))=S:=bgBarrierPartial_sup hw _
  have hPart (j:ℕ):
      ((ENNReal.ofReal (bgBarrierPartial w j (paraValue z))):EReal)=
        (bgBarrierPartial w j (paraValue z):EReal):=by
    rw [EReal.coe_ennreal_ofReal,max_eq_left]
    exact_mod_cast bgBarrierPartial_nonneg hw j (paraValue z)
  change bgPureBarrier w z=(S:EReal)
  apply le_antisymm
  · unfold bgPureBarrier
    apply iSup_le
    intro j
    rw [←hPart j,EReal.coe_ennreal_le_coe_ennreal_iff,←hS]
    exact le_iSup (fun j:ℕ=>ENNReal.ofReal (bgBarrierPartial w j (paraValue z))) j
  · rw [←EReal.coe_toENNReal (bgPureBarrier_nonneg w z),EReal.coe_ennreal_le_coe_ennreal_iff,←hS]
    apply iSup_le
    intro j
    apply EReal.coe_ennreal_le_coe_ennreal_iff.mp
    rw [EReal.coe_toENNReal (bgPureBarrier_nonneg w z),hPart j]
    exact le_iSup (fun j:ℕ=>(bgBarrierPartial w j (paraValue z):EReal)) j

theorem bgPureBarrier_hypertemperature {n:ℕ}{w:ℕ→OrdinaryST n→ℝ}
    (hw:∀j,ContDiff ℝ 2 (w j))(hW:∀j z,0≤w j z)(hD:∀j z,physDefect (w j) z≤0):
    bgHypertemperature univ (bgPureBarrier w):=by
  apply bg_increasing_real_hypertemperature (fun j z=>bgBarrierPartial w j (paraValue z))
  · intro j
    exact ((bgBarrierPartial_smooth hw j).continuous.comp continuous_paraValue).continuousOn
  · intro z _
    exact bgBarrierPartial_mono hW _
  · intro j
    exact bg_hypertemperature_of_smooth_supersolution univ _ (bgBarrierPartial_smooth hw j)
      (bgBarrierPartial_defect hw hD j)

theorem bg_analytic_heat_polar_of_Hn_null {n:ℕ}(hn:0<n){E:Set (SpaceTime n)}
    (hE:μH[(n:ℝ)] E=0):bgAnalyticallyHeatPolar E:=by
  obtain ⟨w,hw,hAe,hInf,hAway⟩:=actual_heat_polar_smooth_series hn hE (by norm_num:0<(1:ℝ))
  have hS:∀j,ContDiff ℝ 2 (w j):=fun j=>(hw j).1
  have hW:∀j z,0≤w j z:=fun j z=>(hw j).2 z |>.1
  have hD:∀j z,physDefect (w j) z≤0:=fun j z=>(hw j).2 z |>.2
  refine ⟨bgPureBarrier w,bgPureBarrier_hypertemperature hS hW hD,bgPureBarrier_nonneg w,?_,?_⟩
  · apply dense_iff_inter_open.2
    intro U hU hUne
    have hO:IsOpen (paraMake ⁻¹' U:Set (OrdinaryST n)):=hU.preimage continuous_paraMake
    have hOn:(paraMake ⁻¹' U:Set (OrdinaryST n)).Nonempty:=by
      obtain ⟨z,hz⟩:=hUne
      exact ⟨paraValue z,by simpa using hz⟩
    have hm:(volume:Measure (OrdinaryST n)) (paraMake ⁻¹' U)>0:=hO.measure_pos _ hOn
    have hV:∀ᵐ z∂(volume:Measure (OrdinaryST n)),bgPureBarrier w (paraMake z)≠⊤:=by
      filter_upwards [hAe] with z hz
      rw [bgPureBarrier_eq_coe_series hW,paraValue_make]
      exact fun he=>hz (EReal.coe_ennreal_eq_top_iff.mp he)
    by_contra hBad
    have hM:(volume:Measure (OrdinaryST n)) (paraMake ⁻¹' U)=0:=by
      apply measure_mono_null _ (ae_iff.mp hV)
      intro z hz
      intro hf
      exact hBad ⟨paraMake z,⟨hz,hf⟩⟩
    exact hm.ne' hM
  · intro z hz
    rw [bgPureBarrier_eq_coe_series hW,hInf z hz]
    simp

end Caloric.Actual
