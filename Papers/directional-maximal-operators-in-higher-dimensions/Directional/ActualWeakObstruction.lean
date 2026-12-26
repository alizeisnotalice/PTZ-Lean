import Directional.ActualIndicator
namespace Directional
open MeasureTheory Set Metric Bornology Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def allTubeUnion (T:Set (ActualTube V)) (A:ℝ):Set V:=⋃ P∈T,P.set A

lemma finiteTubeUnion_eq (T:Finset (ActualTube V)) (A:ℝ):
    allTubeUnion (↑T:Set (ActualTube V)) A=tubeUnion T A:=rfl

/-- The two genuine physical indicator tests, for arbitrary tube
families, without restriction to a common axis or equal lengths. -/
theorem actual_family_indicator_tests (μ:Measure V) [μ.IsAddHaarMeasure]
    (S:Set V) (T:Set (ActualTube V)) {A:ℝ} (hA:1≤A)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    {x:V} (hx:x∈allTubeUnion T A):
    ENNReal.ofReal (1/(A+1))≤lineMax S (ind (allTubeUnion T 1)) x ∧
    ENNReal.ofReal (1/A)≤tubeMax μ S (ind (allTubeUnion T 1)) x:=by
  obtain ⟨P,hP,hxP⟩:=mem_iUnion.mp hx |>.imp (fun _ H=>mem_iUnion.mp H)
  have hE:P.set 1⊆allTubeUnion T 1:=fun _ hy=>mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨hP,hy⟩⟩
  exact ⟨actual_line_indicator_tube hA (hT P hP).1 (hT P hP).2 hxP hE,
    actual_tube_indicator_tube μ hA (hT P hP).1 (hT P hP).2 hxP hE⟩

def distribution (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V)
    (E:Set V) (α:ℝ):ℝ≥0∞:=μ {x|ENNReal.ofReal α<T (ind E) x}

def WeakIndicator (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V) (p C:ℝ):Prop:=
  ∀ E:Set V,NullMeasurableSet E μ→0<μ E→μ E≠⊤→∀ α:ℝ,0<α→
    distribution T μ E α≤ENNReal.ofReal ((C/α)^p)*μ E

def UniformWeakLine (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→WeakIndicator (lineMax (↑W:Set V)) μ p C

def UniformWeakTube (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→WeakIndicator (tubeMax μ (↑W:Set V)) μ p C

lemma actual_weak_gain_ennreal (μ:Measure V) [μ.IsAddHaarMeasure]
    (S:Set V) (T:Set (ActualTube V)) {A p C:ℝ} (hA:1≤A) (hC:0≤C)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    (hE:NullMeasurableSet (allTubeUnion T 1) μ) (hEp:0<μ (allTubeUnion T 1))
    (hEf:μ (allTubeUnion T 1)≠⊤)
    (hweak:WeakIndicator (lineMax S) μ p C ∨ WeakIndicator (tubeMax μ S) μ p C):
    μ (allTubeUnion T A)≤ENNReal.ofReal (((A+2)*C)^p)*μ (allTubeUnion T 1):=by
  let α:ℝ:=1/(A+2)
  have hα:0<α:=by dsimp [α];positivity
  have hαl:ENNReal.ofReal α<ENNReal.ofReal (1/(A+1)):=by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    dsimp [α]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hαt:ENNReal.ofReal α<ENNReal.ofReal (1/A):=by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    dsimp [α]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hconst:C/α=(A+2)*C:=by dsimp [α];field_simp [show A+2≠0 by linarith];ring
  rcases hweak with hl|ht
  · have hs:allTubeUnion T A⊆{x|ENNReal.ofReal α<lineMax S (ind (allTubeUnion T 1)) x}:=
      fun _ hx=>hαl.trans_le (actual_family_indicator_tests μ S T hA hT hx).1
    exact (measure_mono hs).trans (by simpa only [distribution,hconst] using hl _ hE hEp hEf α hα)
  · have hs:allTubeUnion T A⊆{x|ENNReal.ofReal α<tubeMax μ S (ind (allTubeUnion T 1)) x}:=
      fun _ hx=>hαt.trans_le (actual_family_indicator_tests μ S T hA hT hx).2
    exact (measure_mono hs).trans (by simpa only [distribution,hconst] using ht _ hE hEp hEf α hα)

theorem actual_weak_gain_bound (μ:Measure V) [μ.IsAddHaarMeasure]
    (S:Set V) (T:Set (ActualTube V)) {A p C:ℝ} (hA:1≤A) (hp:1≤p) (hC:0≤C)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    (hE:NullMeasurableSet (allTubeUnion T 1) μ) (hEp:0<μ (allTubeUnion T 1))
    (hEf:μ (allTubeUnion T 1)≠⊤)
    (hweak:WeakIndicator (lineMax S) μ p C ∨ WeakIndicator (tubeMax μ S) μ p C):
    (μ (allTubeUnion T A))≠⊤ ∧
    μ.real (allTubeUnion T A)/μ.real (allTubeUnion T 1)≤((A+2)*C)^p:=by
  have H:=actual_weak_gain_ennreal μ S T hA hC hT hE hEp hEf hweak
  have hfin:(ENNReal.ofReal (((A+2)*C)^p)*μ (allTubeUnion T 1))≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf
  have hF:μ (allTubeUnion T A)≠⊤:=ne_top_of_le_ne_top hfin H
  refine ⟨hF,?_⟩
  have H':=(ENNReal.toReal_mono hfin H)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at H'
  exact (div_le_iff₀ (ENNReal.toReal_pos hEp.ne' hEf)).mpr H'

lemma log_gain_tendsto: Tendsto (fun n:ℕ=>Real.log ((n:ℝ)+1)/256) atTop atTop:=
  (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num)

/-- Actual finite-axis uniform restricted weak obstruction, all finite
real exponents p≥1. No unformalized maximal-operator implication. -/
theorem actual_infinite_rank_no_weak {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1≤p) (hC:0≤C)
    (hR:adaptiveWeight η S=⊤):
    ¬UniformWeakLine volume S p C ∧ ¬UniformWeakTube volume S p C:=by
  have hE:∀ᶠ n:ℕ in atTop, (14*C)^p<Real.log ((n:ℝ)+1)/256:=
    log_gain_tendsto.eventually (eventually_gt_atTop _)
  obtain ⟨n,hgain,hn⟩:=(hE.and (eventually_ge_atTop (2:ℕ))).exists
  obtain ⟨W,hW,hcard,T,hTne,hT,htpos,htgain⟩:=
    actual_geometric_realization hD hn S hη hη1 (by norm_num:0<(1:ℝ))
      (by rw [hR];exact le_top)
  have hf:(volume:Measure (EVec D)) (tubeUnion T 1)≠⊤:=
    ((tubeUnion_bounded T 1).measure_lt_top (μ:=volume)).ne
  have hTp:∀ P∈(↑T:Set (ActualTube (EVec D))),
      tubeProper P∧axisAllowed (↑W:Set (EVec D)) P.displacement:=by
    intro P hP
    obtain ⟨hA,hax⟩:=hT P hP
    exact ⟨⟨by linarith [hA.1],hA.2.1,hA.2.2.2⟩,hax⟩
  have hbad:¬(WeakIndicator (lineMax (↑W:Set (EVec D))) volume p C ∨
      WeakIndicator (tubeMax volume (↑W:Set (EVec D))) volume p C):=by
    intro hw
    obtain ⟨_,hb⟩:=actual_weak_gain_bound volume (↑W:Set (EVec D))
      (↑T:Set (ActualTube (EVec D))) (by norm_num:1≤(12:ℝ)) hp hC hTp
      ((tubeUnion_measurable T 1).nullMeasurableSet)
      (by exact ENNReal.toReal_pos_iff.mp htpos |>.1) hf hw
    change volume.real (tubeUnion T 12)/volume.real (tubeUnion T 1)≤((12+2)*C)^p at hb
    norm_num at hb
    exact (not_lt_of_ge (htgain.trans hb)) hgain
  constructor
  · intro h;exact hbad (Or.inl (h W hW))
  · intro h;exact hbad (Or.inr (h W hW))

/-- Exact finite family Kakeya witnesses for every n≥2 with prescribed
dyadic radii, and the fixed extension 12. The log gain diverges. -/
theorem actual_infinite_rank_dyadic {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hR:adaptiveWeight η S=⊤):
    ∀ n:ℕ,2≤n→GeometricTubeWitness S n ((1/2:ℝ)^n):=by
  intro n hn
  exact actual_geometric_realization hD hn S hη hη1 (by positivity)
    (by rw [hR];exact le_top)

/-- Real finite-family gain tending to infinity with shrinking
dyadic radius. All indices, tubes, and volumes are actual. -/
theorem actual_infinite_rank_Kakeya {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hR:adaptiveWeight η S=⊤):
    ∃ T:ℕ→Finset (ActualTube (EVec D)),
      (∀ n,(T n).Nonempty ∧ ∀ P∈T n,P.admissible ((1/2:ℝ)^(n+2)) ∧ axisAllowed S P.displacement) ∧
      (∀ n,0<volume.real (tubeUnion (T n) 1)) ∧
      Tendsto (fun n=>volume.real (tubeUnion (T n) 12)/volume.real (tubeUnion (T n) 1)) atTop atTop:=by
  classical
  have he (n:ℕ): ∃ T:Finset (ActualTube (EVec D)),T.Nonempty ∧
      (∀ P∈T,P.admissible ((1/2:ℝ)^(n+2)) ∧ axisAllowed S P.displacement) ∧
      0<volume.real (tubeUnion T 1) ∧
      Real.log ((n+2:ℕ)+1:ℝ)/256≤volume.real (tubeUnion T 12)/volume.real (tubeUnion T 1):=by
    obtain ⟨W,hW,_,T,hT,hTa,hTp,hg⟩:=actual_infinite_rank_dyadic hD S hη hη1 hR (n+2) (by omega)
    refine ⟨T,hT,?_,hTp,hg⟩
    intro P hP
    obtain ⟨ha,u,hu,b,hb,hdis⟩:=hTa P hP
    exact ⟨ha,u,hW hu,b,hb,hdis⟩
  choose T hT hA hP hG using he
  refine ⟨T,fun n=>⟨hT n,hA n⟩,hP,?_⟩
  exact tendsto_atTop_mono (fun n=>hG n) (log_gain_tendsto.comp (tendsto_add_atTop_nat 2))

end
end Directional
