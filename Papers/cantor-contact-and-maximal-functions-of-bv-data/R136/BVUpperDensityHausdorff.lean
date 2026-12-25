import R136.ActualWeakType
import Mathlib.MeasureTheory.Measure.Hausdorff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

def codimUpperDensitySet {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ):Set (X d):=
  {x|∀ ε:ℝ,0<ε→∃ r:ℝ,0<r ∧ r≤ε ∧ c*(ENNReal.ofReal r)^n≤μ (ball x r)}

lemma density_disjoint_cover {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ) {ε:ℝ} (hε:0<ε):
    ∃ U:Set (X d×ℝ),U.Countable ∧
      (∀ a∈U,0<a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)) ∧
      U.PairwiseDisjoint (fun a=>ball a.1 a.2) ∧
      codimUpperDensitySet μ c n⊆⋃a∈U,ball a.1 (3*a.2):=by
  let T:Set (X d×ℝ):={a|0<a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)}
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) ε
    (fun a ha=>ha.2.1) (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  refine ⟨U,hcount,fun a ha=>hUT ha,hdisj,?_⟩
  intro x hx
  obtain ⟨r,hr,hrε,hμ⟩:=hx ε hε
  obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,hrε,hμ⟩
  obtain ⟨z,hzx,hzb⟩:=hint
  refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
  change dist x b.1<3*b.2
  have H:=dist_triangle x z b.1
  rw [dist_comm x z] at H
  change dist z x<r at hzx
  change dist z b.1<b.2 at hzb
  change r≤2*b.2 at hR
  linarith only [H,hzx,hzb,hR]

/-- A positive upper n-density of a finite measure lies in a set of finite
n-dimensional Hausdorff measure. Quantitative bound via actual countable
Vitali coverings, including n=0. -/
theorem codimUpperDensitySet_hausdorff_le {d:ℕ} (μ:Measure (X d)) [IsFiniteMeasure μ]
    {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) (n:ℕ):
    μH[(n:ℝ)] (codimUpperDensitySet μ c n) ≤ (6:ℝ≥0∞)^n*μ univ/c:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hR(k:ℕ):0<r k:=by unfold r;positivity
  choose U hcount hU hD hcov using (fun k:ℕ=>density_disjoint_cover μ c n (hR k))
  letI(k:ℕ):Countable (U k):=hcount k
  let D(k:ℕ)(a:U k):Set (X d):=ball a.1.1 (3*a.1.2)
  have hDiam(k:ℕ)(a:U k):EMetric.diam (D k a)≤6*ENNReal.ofReal a.1.2:=by
    unfold D
    rw [←Metric.emetric_ball,ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    exact EMetric.diam_ball.trans_eq (by ring)
  have hRD:Tendsto (fun k=>6*ENNReal.ofReal (r k)) atTop (𝓝 0):=by
    simpa [r,Function.comp_def] using ((ENNReal.continuous_const_mul (a:=6) (by norm_num)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat))
  have HC:=hausdorffMeasure_le_liminf_tsum (n:ℝ) (codimUpperDensitySet μ c n)
    (fun k=>6*ENNReal.ofReal (r k)) hRD D
    (Eventually.of_forall (fun k a=>(hDiam k a).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hU k a.1 a.2).2.1) _)))
    (Eventually.of_forall (fun k=>by simpa only [iUnion_subtype] using hcov k))
  refine HC.trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k=>?_).frequently)
  have Hbudget:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤μ univ:=by
    have H:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤∑' a:U k,μ (ball a.1.1 a.1.2):=
      ENNReal.tsum_le_tsum (fun a=>(hU k a.1 a.2).2.2)
    rw [←measure_biUnion (hcount k) (hD k) (fun _ _=>measurableSet_ball)] at H
    exact H.trans (measure_mono (subset_univ _))
  rw [ENNReal.tsum_mul_left] at Hbudget
  have Hsmall:(∑' a:U k,(ENNReal.ofReal a.1.2)^n)≤μ univ/c:=
    (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa only [mul_comm] using Hbudget)
  calc
    _ ≤ ∑' a:U k,((6:ℝ≥0∞)*ENNReal.ofReal a.1.2)^n:=by
      simp only [ENNReal.rpow_natCast]
      exact ENNReal.tsum_le_tsum fun a=>pow_le_pow_left' (hDiam k a) n
    _ = (6:ℝ≥0∞)^n*(∑' a:U k,(ENNReal.ofReal a.1.2)^n):=by simp_rw [mul_pow,ENNReal.tsum_mul_left]
    _ ≤ _:=by rw [mul_div_assoc];exact mul_le_mul_left' Hsmall _

end
end R136
