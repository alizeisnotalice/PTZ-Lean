import Directional.ActualCountableWeak
import Directional.Countability
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Actual measurable unions, fixed extension A, arbitrary positive
shrinking radii, divergent extended/original Haar-volume ratio. The
extended volume is allowed to be infinite, so this definition does
not discard potentially obstructing infinite families. -/
def HasKakeyaType (μ:Measure V) (S:Set V):Prop:=
  ∃ (A:ℝ) (δ:ℕ→ℝ) (T:ℕ→Set (ActualTube V)),1≤A ∧
    (∀ n,0<δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
    (∀ n,∀ P∈T n,P.admissible (δ n) ∧ axisAllowed S P.displacement) ∧
    (∀ n,NullMeasurableSet (allTubeUnion (T n) 1) μ ∧
      NullMeasurableSet (allTubeUnion (T n) A) μ ∧
      0<μ (allTubeUnion (T n) 1) ∧ μ (allTubeUnion (T n) 1)≠⊤) ∧
    (∀ K:ℝ,∀ᶠ n in atTop,ENNReal.ofReal K≤μ (allTubeUnion (T n) A)/μ (allTubeUnion (T n) 1))

theorem actual_infinite_rank_hasKakeya {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hR:adaptiveWeight η S=⊤):
    HasKakeyaType volume S:=by
  obtain ⟨T,hT,hpos,hlim⟩:=actual_infinite_rank_Kakeya hD S hη hη1 hR
  refine ⟨12,fun n=>(1/2:ℝ)^(n+2),fun n=>↑(T n),by norm_num,
    fun n=>by positivity,?_,?_,fun n=> (hT n).2,?_,?_⟩
  · intro n m hnm
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  · intro n
    exact ⟨(tubeUnion_measurable (T n) 1).nullMeasurableSet,
      (tubeUnion_measurable (T n) 12).nullMeasurableSet,
      (ENNReal.toReal_pos_iff.mp (hpos n)).1,((tubeUnion_bounded (T n) 1).measure_lt_top (μ:=volume)).ne⟩
  · intro K
    filter_upwards [hlim.eventually (eventually_ge_atTop K)] with n hn
    rw [finiteTubeUnion_eq,finiteTubeUnion_eq]
    have hEf:volume (tubeUnion (T n) 1)≠⊤:=((tubeUnion_bounded _ _).measure_lt_top (μ:=volume)).ne
    have hFp:volume (tubeUnion (T n) 12)≠⊤:=((tubeUnion_bounded _ _).measure_lt_top (μ:=volume)).ne
    rw [←ENNReal.ofReal_toReal hFp,←ENNReal.ofReal_toReal hEf,
      ←ENNReal.ofReal_div_of_pos (show 0<(volume (tubeUnion (T n) 1)).toReal from hpos n)]
    exact ENNReal.ofReal_le_ofReal hn

/-- Item (2) implies item (1) of the source theorem B in dimensions≥2. -/
theorem actual_weak_implies_finiteRank {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    HasFiniteRank η S:=by
  intro hR
  obtain ⟨hL,hT⟩:=actual_infinite_rank_no_weak hD S hη hη1 hp hC hR
  exact hweak.elim hL hT

/-- Item (4) implies item (1) of the source theorem B. -/
theorem actual_noKakeya_implies_finiteRank {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hK:¬HasKakeyaType volume S):
    HasFiniteRank η S:=
  fun hR=>hK (actual_infinite_rank_hasKakeya hD S hη hη1 hR)

/-- The source (2) implies (4) for genuine countably many axes and
arbitrary measurable unions. Countability is also proven from rank. -/
theorem actual_weak_excludes_Kakeya {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    (hS:∀ u∈S,‖u‖=1) {η p C:ℝ} (hη:0<η) (hη1:η<1/2)
    (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    ¬HasKakeyaType volume S:=by
  intro hK
  have hc:=finiteRank_sphere_countable hη S hS (actual_weak_implies_finiteRank hD S hη hη1 hp hC hweak)
  obtain ⟨A,δ,T,hA,hδ,hanti,hzero,hT,hvol,hlim⟩:=hK
  obtain ⟨n,hn⟩:=(hlim (((A+2)*C)^p+1)).exists
  have hP:∀ P∈T n,tubeProper P∧axisAllowed S P.displacement:=by
    intro P hP
    obtain ⟨hadm,hax⟩:=hT n P hP
    exact ⟨⟨by linarith [hadm.1],hadm.2.1,hadm.2.2.2⟩,hax⟩
  obtain ⟨hF,hb⟩:=actual_countable_union_weak_gain volume hc (T n) hA hp hC hP
    (hvol n).1 (hvol n).2.2.1 (hvol n).2.2.2 hweak
  have hEf:volume (allTubeUnion (T n) 1)≠⊤:=(hvol n).2.2.2
  have hEp:0<volume.real (allTubeUnion (T n) 1):=
    ENNReal.toReal_pos (hvol n).2.2.1.ne' hEf
  rw [←ENNReal.ofReal_toReal hF,←ENNReal.ofReal_toReal hEf,←ENNReal.ofReal_div_of_pos (show 0<(volume (allTubeUnion (T n) 1)).toReal from hEp)] at hn
  have hh:0≤((A+2)*C)^p:=Real.rpow_nonneg (by positivity) _
  have H:=hn.trans (ENNReal.ofReal_le_ofReal hb)
  have H':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  simp only [ENNReal.toReal_ofReal hh,ENNReal.toReal_ofReal (by linarith:0≤((A+2)*C)^p+1)] at H'
  linarith
end
end Directional
