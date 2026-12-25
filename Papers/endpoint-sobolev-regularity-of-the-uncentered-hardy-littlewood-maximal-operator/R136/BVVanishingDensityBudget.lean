import R136.BVUpperDensityHausdorff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
lemma fixedScale_density_disjoint_cover {d:ℕ} (μ:Measure (X d)) (c:ℝ≥0∞) (n:ℕ) {ε:ℝ} (hε:0<ε) (S:Set (X d))
    (hw:∀x∈S,∃ r:ℝ,0<r ∧ r≤ε ∧ c*(ENNReal.ofReal r)^n≤μ (ball x r)):
    ∃ U:Set (X d×ℝ),U.Countable ∧
      (∀ a∈U,0<a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)) ∧
      U.PairwiseDisjoint (fun a=>ball a.1 a.2) ∧
      S⊆⋃a∈U,ball a.1 (3*a.2):=by
  let T:Set (X d×ℝ):={a|0<a.2 ∧ a.2≤ε ∧ c*(ENNReal.ofReal a.2)^n≤μ (ball a.1 a.2)}
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) ε
    (fun a ha=>ha.2.1) (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  refine ⟨U,hcount,fun a ha=>hUT ha,hdisj,?_⟩
  intro x hx
  obtain ⟨r,hr,hrε,hμ⟩:=hw x hx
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

/-- A set admitting shrinking-radius density certificates with vanishing
total variation budgets has zero Hausdorff measure. -/
theorem hausdorff_null_of_vanishing_density_budget {d:ℕ} (μ:ℕ→Measure (X d))
    (hM:Tendsto (fun k=>(μ k) univ) atTop (𝓝 0)) (r:ℕ→ℝ) (hR:∀ k,0<r k)
    (hRt:Tendsto r atTop (𝓝 0)) (S:Set (X d)) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) (n:ℕ)
    (hw:∀ k (x:X d),x∈S→∃ s:ℝ,0<s ∧ s≤r k ∧ c*(ENNReal.ofReal s)^n≤(μ k) (ball x s)):
    μH[(n:ℝ)] S=0:=by
  choose U hcount hU hD hcov using (fun k:ℕ=>fixedScale_density_disjoint_cover (μ k) c n (hR k) S (hw k))
  letI(k:ℕ):Countable (U k):=hcount k
  let D(k:ℕ)(a:U k):Set (X d):=ball a.1.1 (3*a.1.2)
  have hDiam(k:ℕ)(a:U k):EMetric.diam (D k a)≤6*ENNReal.ofReal a.1.2:=by
    unfold D
    rw [←Metric.emetric_ball,ENNReal.ofReal_mul (by norm_num:0≤(3:ℝ)),ENNReal.ofReal_ofNat]
    exact EMetric.diam_ball.trans_eq (by ring)
  have hRD:Tendsto (fun k=>6*ENNReal.ofReal (r k)) atTop (𝓝 0):=by
    simpa [Function.comp_def] using ((ENNReal.continuous_const_mul (a:=6) (by norm_num)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hRt))
  have HC:=hausdorffMeasure_le_liminf_tsum (n:ℝ) S
    (fun k=>6*ENNReal.ofReal (r k)) hRD D
    (Eventually.of_forall (fun k a=>(hDiam k a).trans (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hU k a.1 a.2).2.1) _)))
    (Eventually.of_forall (fun k=>by simpa only [iUnion_subtype] using hcov k))
  have hcost(k:ℕ):(∑' a:U k,EMetric.diam (D k a)^(n:ℝ))≤(6:ℝ≥0∞)^n*(μ k) univ/c:=by
    have Hbudget:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤(μ k) univ:=by
      have H:(∑' a:U k,c*(ENNReal.ofReal a.1.2)^n)≤∑' a:U k,(μ k) (ball a.1.1 a.1.2):=
        ENNReal.tsum_le_tsum (fun a=>(hU k a.1 a.2).2.2)
      rw [←measure_biUnion (hcount k) (hD k) (fun _ _=>measurableSet_ball)] at H
      exact H.trans (measure_mono (subset_univ _))
    rw [ENNReal.tsum_mul_left] at Hbudget
    have Hsmall:(∑' a:U k,(ENNReal.ofReal a.1.2)^n)≤(μ k) univ/c:=
      (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa only [mul_comm] using Hbudget)
    calc
      _ ≤ ∑' a:U k,((6:ℝ≥0∞)*ENNReal.ofReal a.1.2)^n:=by
        simp only [ENNReal.rpow_natCast]
        exact ENNReal.tsum_le_tsum fun a=>pow_le_pow_left' (hDiam k a) n
      _ = (6:ℝ≥0∞)^n*(∑' a:U k,(ENNReal.ofReal a.1.2)^n):=by simp_rw [mul_pow,ENNReal.tsum_mul_left]
      _ ≤ _:=by rw [mul_div_assoc];exact mul_le_mul_left' Hsmall _
  have HT:Tendsto (fun k=> (6:ℝ≥0∞)^n*(μ k) univ/c) atTop (𝓝 0):=by
    have HB:Tendsto (fun k=> (6:ℝ≥0∞)^n*(μ k) univ) atTop (𝓝 0):=by
      simpa using ((ENNReal.continuous_const_mul (a:=(6:ℝ≥0∞)^n) (by simp)).continuousAt.tendsto.comp hM)
    simpa only [div_eq_mul_inv,zero_mul] using ((ENNReal.continuous_mul_const (a:=c⁻¹) (ENNReal.inv_ne_top.mpr hc.ne')).continuousAt.tendsto.comp HB)
  have hlim:liminf (fun k=>∑' a:U k,EMetric.diam (D k a)^(n:ℝ)) atTop≤0:=
    (liminf_le_liminf (Eventually.of_forall hcost)).trans_eq HT.liminf_eq
  exact le_antisymm (HC.trans hlim) (zero_le _)

end
end R136
