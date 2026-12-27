import R136.ActualMaximal
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma radius_level_bound {d:ℕ} (hd:0<d) [Nonempty (Fin d)] (g:X d→ℝ≥0∞)
    (hg:(∫⁻ z,g z)≠⊤) {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤)
    {r:ℝ} (hr:0<r) (x:X d) (h:c<posBallAvg g x r):
    r ≤ max 1 ((∫⁻ z,g z).toReal/(c.toReal*(unitVolume d).toReal)) := by
  have hh:=((lt_posBallAvg_iff g x hr).mp h).le.trans
    (lintegral_mono' (Measure.restrict_le_self (s:=ball x r)) le_rfl)
  have hB:0<(unitVolume d).toReal:=ENNReal.toReal_pos (unitVolume_pos d).ne' (unitVolume_ne_top d)
  have hC:0<c.toReal:=ENNReal.toReal_pos hc.ne' hct
  have H:=ENNReal.toReal_mono hg hh
  rw [volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity :0≤r^d)] at H
  by_cases h1:r≤1
  · exact h1.trans (le_max_left _ _)
  · have h1':1≤r:=le_of_not_ge h1
    have H2:r≤r^d:=le_self_pow₀ h1' hd.ne'
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ (mul_pos hC hB)).mpr
    have H3:=mul_le_mul_of_nonneg_right H2 (mul_nonneg hC.le hB.le)
    nlinarith only [H,H3]

theorem centered_weak_11 {d:ℕ} (hd:0<d) (g:X d→ℝ≥0∞) (hg:(∫⁻ z,g z)≠⊤)
    {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤):
    volume {x:X d|c<posMax 0 g x}≤(3:ℝ≥0∞)^d*(∫⁻ z,g z)/c := by
  letI : Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let T:Set (X d×ℝ):={a|0<a.2 ∧ c<posBallAvg g a.1 a.2}
  let R:=max 1 ((∫⁻ z,g z).toReal/(c.toReal*(unitVolume d).toReal))
  obtain ⟨U,hUT,hdisj,hcov⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun a:X d×ℝ=>ball a.1 a.2) T Prod.snd 2 (by norm_num)
    (fun a ha=>ha.1.le) R
    (fun a ha=>radius_level_bound hd g hg hc hct ha.1 a.1 ha.2)
    (fun a ha=>⟨a.1,mem_ball_self ha.1⟩)
  have hcount:U.Countable:=hdisj.countable_of_isOpen (fun _ _=>isOpen_ball)
    (fun a ha=>⟨a.1,mem_ball_self (hUT ha).1⟩)
  have hcoverage:{x:X d|c<posMax 0 g x}⊆⋃ a∈U,ball a.1 (3*a.2) := by
    intro x hx
    obtain ⟨r,hr,y,hxy,ha⟩:=posMax_witness hx
    have hy:y=x:=dist_eq_zero.mp (le_antisymm (by simpa using hxy) dist_nonneg)
    subst y
    obtain ⟨b,hb,hint,hR⟩:=hcov (x,r) ⟨hr,ha⟩
    obtain ⟨z,hzx,hzb⟩:=hint
    refine mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,?_⟩⟩
    change dist x b.1<3*b.2
    have H:=dist_triangle x z b.1
    rw [dist_comm x z] at H
    change dist z x<r at hzx
    change dist z b.1<b.2 at hzb
    change r≤2*b.2 at hR
    linarith only [H,hzx,hzb,hR]
  have hScale (a: X d×ℝ) (ha:a∈U):
      volume (ball a.1 (3*a.2))=(3:ℝ≥0∞)^d*volume (ball a.1 a.2) := by
    have hp:0<a.2:=(hUT ha).1
    rw [volume_ball_scale a.1 (by positivity :0<3*a.2),volume_ball_scale a.1 hp,mul_pow,
      ENNReal.ofReal_mul (by positivity:0≤(3:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤(3:ℝ))]
    norm_num
    rw [mul_assoc]
  have hBudget:(∑' a:U,c*volume (ball a.1.1 a.1.2))≤∫⁻ z,g z := by
    have H:(∑' a:U,c*volume (ball a.1.1 a.1.2))≤
        ∑' a:U,(∫⁻ z in ball a.1.1 a.1.2,g z):=
      ENNReal.tsum_le_tsum fun a=>((lt_posBallAvg_iff g a.1.1 (hUT a.2).1).mp (hUT a.2).2).le
    rw [← lintegral_biUnion hcount (fun _ _=>measurableSet_ball) hdisj] at H
    exact H.trans (lintegral_mono' (Measure.restrict_le_self (s:=⋃a∈U,ball a.1 a.2)) le_rfl)
  have hSum:∑' a:U,volume (ball a.1.1 a.1.2)≤(∫⁻ z,g z)/c := by
    rw [ENNReal.tsum_mul_left] at hBudget
    exact (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl hct)).mpr (by simpa [mul_comm] using hBudget)
  calc
    volume {x:X d|c<posMax 0 g x}≤volume (⋃a∈U,ball a.1 (3*a.2)):=measure_mono hcoverage
    _≤∑' a:U,volume (ball a.1.1 (3*a.1.2)):=measure_biUnion_le volume hcount _
    _=(3:ℝ≥0∞)^d*(∑' a:U,volume (ball a.1.1 a.1.2)):=by
      rw [← ENNReal.tsum_mul_left]
      congr 1;funext a;exact hScale a.1 a.2
    _≤_:=by rw [mul_div_assoc];exact mul_le_mul_left' hSum _

end
end R136
