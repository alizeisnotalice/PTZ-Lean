import R136.ActualWeakType
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

def highHalf {d:ℕ} (x e:X d):Set (X d):={y|0<@inner ℝ _ _ (y-x) e}
def capSet {d:ℕ} (β:ℝ) (e:X d):Set (X d):=ball 0 1∩{z| -β<@inner ℝ _ _ z e}
def capRate {d:ℕ} (β:ℝ) (e:X d):ℝ≥0∞:=volume (capSet β e)/unitVolume d

def stepData {d:ℕ} (a b:ℝ≥0∞) (x e:X d) (y:X d):ℝ≥0∞:=
  a+(b-a)*(highHalf x e).indicator (fun _=>1) y

lemma measurableSet_highHalf {d:ℕ} (x e:X d):MeasurableSet (highHalf x e) := by
  unfold highHalf
  exact measurableSet_lt measurable_const (by fun_prop)
lemma measurableSet_capSet {d:ℕ} (β:ℝ) (e:X d):MeasurableSet (capSet β e) :=
  measurableSet_ball.inter (measurableSet_lt measurable_const (by fun_prop))
lemma stepData_measurable {d:ℕ} (a b:ℝ≥0∞) (x e:X d):Measurable (stepData a b x e) :=
  measurable_const.add (measurable_const.mul (measurable_const.indicator (measurableSet_highHalf x e)))

lemma capRate_mono {d:ℕ} (e:X d) {a b:ℝ} (h:a≤b):capRate a e≤capRate b e := by
  unfold capRate
  apply ENNReal.div_le_div_right
  apply measure_mono
  intro y hy
  exact ⟨hy.1,(neg_le_neg h).trans_lt hy.2⟩

lemma capRate_le_one {d:ℕ} (β:ℝ) (e:X d):capRate β e≤1 := by
  unfold capRate
  apply (ENNReal.div_le_iff_le_mul (Or.inl (unitVolume_pos d).ne') (Or.inl (unitVolume_ne_top d))).mpr
  rw [one_mul]
  exact measure_mono inter_subset_left

lemma capRate_eq_one {d:ℕ} {α:ℝ} (hα:1≤α) (e:X d) (he:‖e‖=1):capRate α e=1 := by
  have hC:capSet α e=ball 0 1:=sphericalCap_eq_ball_of_ge_one hα he.le
  unfold capRate
  rw [hC]
  exact ENNReal.div_self (unitVolume_pos d).ne' (unitVolume_ne_top d)

lemma step_cap_preimage {d:ℕ} (x y e:X d) {r:ℝ} (hr:0<r):
    (fun z:X d=> y+r•z) ⁻¹' (ball y r∩highHalf x e)=capSet (@inner ℝ _ _ (y-x) e/r) e := by
  ext z
  change (dist (y+r•z) y<r ∧ 0<@inner ℝ _ _ (y+r•z-x) e) ↔
    (dist z 0<1 ∧ -(@inner ℝ _ _ (y-x) e/r)<@inner ℝ _ _ z e)
  rw [dist_eq_norm,show y+r•z-y=r•z by abel, norm_smul,Real.norm_of_nonneg hr.le,
    dist_zero_right,mul_lt_iff_lt_one_right hr,
    show y+r•z-x=(y-x)+r•z by abel,inner_add_left,real_inner_smul_left]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    rw [← neg_div,(div_lt_iff₀ hr)]
    nlinarith only [h2]
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    rw [← neg_div,(div_lt_iff₀ hr)] at h2
    nlinarith only [h2]

end
end R136
