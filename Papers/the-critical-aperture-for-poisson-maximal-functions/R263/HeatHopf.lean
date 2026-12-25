import R245.ActualHeatJensen
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000
abbrev HSpace (d:ℕ) := R245.HeatSpace d

lemma heatPos_const {d:ℕ} (h:ℝ) (hh:0≤h) (c:ℝ≥0∞) (x:HSpace d) :
    heatPos h (fun _=>c) x=c := by
  by_cases hz:h=0
  · rw [hz,heatPos_zero]
  have hp:0<h:=lt_of_le_of_ne hh (Ne.symm hz)
  unfold heatPos
  rw [if_neg hz]
  change (∫⁻ y,heatDensity h x y*c)=c
  rw [lintegral_mul_const _ (heatDensity_section_measurable _ _),heatDensity_mass _ _ hp,one_mul]

lemma heatPos_add {d:ℕ} (h:ℝ) {g f:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (hf:Measurable f) (x:HSpace d):
    heatPos h (fun y=>g y+f y) x=heatPos h g x+heatPos h f x := by
  by_cases hz:h=0
  · simp [hz,heatPos_zero]
  unfold heatPos
  simp only [if_neg hz,mul_add]
  change (∫⁻ y,heatDensity h x y*g y+heatDensity h x y*f y)=_
  rw [lintegral_add_left ((heatDensity_section_measurable _ _).mul hg)]
  rfl

def heatSums {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) : ℕ→HSpace d→ℝ≥0∞
  | 0 => fun _=>0
  | n+1 => fun x=>g x+heatPos h (heatSums h g n) x

def hopfPositive {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (l:ℝ≥0∞) : ℕ→HSpace d→ℝ≥0∞
  | 0 => fun _=>0
  | n+1 => fun x=>(g x+heatPos h (hopfPositive h g l n) x)-l

lemma heatSums_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (n:ℕ):
    Measurable (heatSums h g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact hg.add (heatPos_measurable _ ih)

lemma hopfPositive_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (l:ℝ≥0∞) (n:ℕ) :
    Measurable (hopfPositive h g l n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (hg.add (heatPos_measurable _ ih)).sub measurable_const

lemma hopfPositive_monotone {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (l:ℝ≥0∞) (x:HSpace d):
    Monotone (fun n=>hopfPositive h g l n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact bot_le
  | succ n ih =>
    exact tsub_le_tsub_right (add_le_add_left (heatPos_mono h ih x) _) _

lemma hopfPositive_mass_bound {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (l:ℝ≥0∞) (n:ℕ):
    ∫⁻ x,hopfPositive h g l n x ≤ (n:ℝ≥0∞)*(∫⁻ x,g x) := by
  induction n with
  | zero => simp [hopfPositive]
  | succ n ih =>
    calc
      _ ≤ ∫⁻ x,g x+heatPos h (hopfPositive h g l n) x :=
        lintegral_mono fun x=>tsub_le_self
      _ = (∫⁻ x,g x)+(∫⁻ x,hopfPositive h g l n x) := by
        rw [lintegral_add_left hg,heatPos_preserves_mass _ hh (hopfPositive_measurable h hg l n)]
      _ ≤ _ := by rw [Nat.cast_succ,add_mul,one_mul,add_comm]; exact add_le_add_right ih _

lemma heatSums_le_hopf {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (l:ℝ≥0∞)
    (n:ℕ) (x:HSpace d):
    heatSums h g n x ≤ hopfPositive h g l n x+(n:ℝ≥0∞)*l := by
  induction n generalizing x with
  | zero => simp [heatSums,hopfPositive]
  | succ n ih =>
    calc
      _ = g x+heatPos h (heatSums h g n) x := rfl
      _ ≤ g x+heatPos h (fun z=>hopfPositive h g l n z+(n:ℝ≥0∞)*l) x :=
        add_le_add_left (heatPos_mono h ih x) _
      _ = (g x+heatPos h (hopfPositive h g l n) x)+(n:ℝ≥0∞)*l := by
        rw [heatPos_add h (hopfPositive_measurable h hg l n) measurable_const,
            heatPos_const h hh]; ac_rfl
      _ ≤ _ := by
        rw [hopfPositive,Nat.cast_succ,add_mul,one_mul]
        calc
          _ ≤ ((g x+heatPos h (hopfPositive h g l n) x)-l+l)+(n:ℝ≥0∞)*l :=
            add_le_add_right (le_tsub_add) _
          _ = _ := by dsimp; rw [add_assoc,add_comm l ((n:ℝ≥0∞)*l)]

def hopfSet {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (l:ℝ≥0∞) (N:ℕ) : Set (HSpace d) :=
  {x|0<hopfPositive h g l N x}

lemma hopfSet_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (l:ℝ≥0∞) (N:ℕ) : MeasurableSet (hopfSet h g l N) :=
  measurableSet_lt measurable_const (hopfPositive_measurable h hg l N)

theorem hopf_weak_local {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (hgi:(∫⁻ x,g x)≠⊤) (l:ℝ≥0∞) (N:ℕ):
    l*volume (hopfSet h g l N) ≤ ∫⁻ x in hopfSet h g l N,g x := by
  cases N with
  | zero => simp [hopfSet,hopfPositive]
  | succ n =>
    let E:=hopfSet h g l (n+1)
    have hE:MeasurableSet E:=hopfSet_measurable h hg l _
    let V:=hopfPositive h g l (n+1)
    have hV:Measurable V:=hopfPositive_measurable h hg l _
    have hfin:(∫⁻ x,V x)≠⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hgi) (hopfPositive_mass_bound h hh hg l _)
    have hVintegral:(∫⁻ x in E,V x)=∫⁻ x,V x := by
      rw [← lintegral_indicator hE]
      apply lintegral_congr
      intro x
      by_cases hx:x∈E
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        change ¬ 0 < V x at hx
        exact ((not_lt.mp hx).antisymm bot_le).symm
    have hpt (x:HSpace d) (hx:x∈E):
        V x + l = g x+heatPos h (hopfPositive h g l n) x := by
      have hv:0<(g x+heatPos h (hopfPositive h g l n) x)-l:=hx
      have hl:l≤g x+heatPos h (hopfPositive h g l n) x :=
        le_of_lt (tsub_pos_iff_lt.mp hv)
      exact tsub_add_cancel_of_le hl
    have he:(∫⁻ x in E,V x)+l*volume E =
        (∫⁻ x in E,g x)+(∫⁻ x in E,heatPos h (hopfPositive h g l n) x) := by
      rw [← setLIntegral_const E l,← lintegral_add_left hV,← lintegral_add_left hg]
      exact setLIntegral_congr_fun hE (Eventually.of_forall hpt)
    have hbound : (∫⁻ x in E,heatPos h (hopfPositive h g l n) x) ≤ ∫⁻ x,V x := by
      calc
        _ ≤ ∫⁻ x,heatPos h (hopfPositive h g l n) x := setLIntegral_le_lintegral _ _
        _ = ∫⁻ x,hopfPositive h g l n x := heatPos_preserves_mass _ hh (hopfPositive_measurable h hg l n)
        _ ≤ _ := lintegral_mono (fun x=>hopfPositive_monotone h g l x (Nat.le_succ _))
    have hab : (∫⁻ x,V x)+l*volume E ≤ (∫⁻ x,V x)+(∫⁻ x in E,g x) := by
      rw [← hVintegral,he]
      rw [hVintegral,add_comm]
      exact add_le_add_right hbound _
    exact (ENNReal.add_le_add_iff_left hfin).mp hab

def discreteHeatAvg {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (n:ℕ) (x:HSpace d):ℝ≥0∞ :=
  (n:ℝ≥0∞)⁻¹*heatSums h g n x

lemma discreteHeatAvg_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (n:ℕ):
    Measurable (discreteHeatAvg h g n) := measurable_const.mul (heatSums_measurable _ hg _)

def discreteHeatMax {d:ℕ} (h:ℝ) (g:HSpace d→ℝ≥0∞) (N:ℕ) (x:HSpace d):ℝ≥0∞ :=
  ⨆ n:Fin N,discreteHeatAvg h g (n.val+1) x
lemma discreteHeatMax_measurable {d:ℕ} (h:ℝ) {g:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (N:ℕ):Measurable (discreteHeatMax h g N) :=
  Measurable.iSup fun n=>discreteHeatAvg_measurable h hg _

lemma discreteHeatMax_weak {d:ℕ} (h:ℝ) (hh:0≤h) {g:HSpace d→ℝ≥0∞} (hg:Measurable g)
    (hgi:(∫⁻ x,g x)≠⊤) (l:ℝ≥0∞) (N:ℕ) :
    l*volume {x|l<discreteHeatMax h g N x}≤∫⁻ x,g x := by
  have hsub:{x|l<discreteHeatMax h g N x}⊆hopfSet h g l N := by
    intro x hx
    change l<⨆ n:Fin N,discreteHeatAvg h g (n.val+1) x at hx
    obtain ⟨n,hn⟩:=lt_iSup_iff.mp hx
    by_contra hn'
    change ¬ 0 < hopfPositive h g l N x at hn'
    have hzero:hopfPositive h g l N x=0 := (not_lt.mp hn').antisymm bot_le
    have hle:hopfPositive h g l (n.val+1) x=0 :=
      ((hopfPositive_monotone h g l x n.isLt).trans (le_of_eq hzero)).antisymm bot_le
    have hs:=heatSums_le_hopf h hh hg l (n.val+1) x
    rw [hle,zero_add] at hs
    have hc:(↑(n.val+1):ℝ≥0∞)≠0:=by positivity
    have htop:(↑(n.val+1):ℝ≥0∞)≠⊤:=ENNReal.natCast_ne_top _
    apply not_lt_of_ge _ hn
    unfold discreteHeatAvg
    calc
      _ ≤ (↑(n.val+1):ℝ≥0∞)⁻¹*((↑(n.val+1):ℝ≥0∞)*l) := mul_le_mul_left' hs _
      _ = l := by rw [← mul_assoc,ENNReal.inv_mul_cancel hc htop,one_mul]
  exact ((mul_le_mul_left' (measure_mono hsub) _).trans (hopf_weak_local h hh hg hgi l N)).trans
    (setLIntegral_le_lintegral _ _)

end
end R263
