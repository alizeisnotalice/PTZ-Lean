import R263.HeatGridMax
namespace R263
open MeasureTheory Set Filter Real R245
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def mesh (m:ℕ):ℝ := (1/2:ℝ)^m
lemma mesh_pos (m:ℕ):0 < mesh m := pow_pos (by norm_num) _
lemma mesh_succ (m:ℕ):mesh m=2*mesh (m+1) := by unfold mesh; rw [pow_succ]; ring

def heatContinuousMax {d:ℕ} (g:HSpace d→ℝ≥0∞) (x:HSpace d):ℝ≥0∞ :=
  ⨆ m:ℕ,heatGridMax (mesh m) g x
lemma heatContinuousMax_measurable {d:ℕ} {g:HSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (heatContinuousMax g) :=
  Measurable.iSup fun m=>heatGridMax_measurable _ hg

lemma meshGrid_monotone {d:ℕ} (g:HSpace d→ℝ≥0∞) (x:HSpace d):
    Monotone (fun m=>heatGridMax (mesh m) g x) := by
  apply monotone_nat_of_le_succ
  intro m
  apply iSup_le
  intro n
  have ht:((n+1:ℕ):ℝ)*mesh m=((2*n+1+1:ℕ):ℝ)*mesh (m+1) := by
    rw [mesh_succ m]; push_cast; ring
  rw [ht]
  exact le_iSup (fun n:ℕ=>heatAverage ((n+1:ℕ)*mesh (m+1)) g x) (2*n+1)

theorem heatContinuousMax_energy_bounded {d:ℕ} {g:HSpace d→ℝ≥0∞}
    (hg:Measurable g) (hgi:(∫⁻ x,g x)≠⊤) (B:ℝ≥0∞) (hBfin:B≠⊤) (hB:∀x,g x≤B)
    {p:ℝ} (hp:1<p):
    ∫⁻ x,heatContinuousMax g x^p≤ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p) := by
  unfold heatContinuousMax
  simp_rw [rpow_iSup_pos _ (by linarith:0<p)]
  rw [lintegral_iSup (fun m=>(heatGridMax_measurable (mesh m) hg).pow_const p)
    (fun m n hmn x=>ENNReal.rpow_le_rpow (meshGrid_monotone g x hmn) (by linarith:0≤p))]
  exact iSup_le fun m=>heatGridMax_energy (mesh m) (mesh_pos m) hg hgi B hBfin hB hp

lemma heatAverage_comparison {d:ℕ} {s s':ℝ} (hs:0<s) (hss:s≤s') (hs2:s'≤2*s)
    (g:HSpace d→ℝ≥0∞) (x:HSpace d):
    heatAverage s g x≤2*heatAverage s' g x := by
  unfold heatAverage
  have hs' : 0<s':=hs.trans_le hss
  have hI : Ioc 0 s⊆Ioc 0 s':=Ioc_subset_Ioc le_rfl hss
  have hmul : (ENNReal.ofReal s)⁻¹ ≤ 2*(ENNReal.ofReal s')⁻¹ := by
    rw [← div_eq_mul_inv,ENNReal.le_div_iff_mul_le (Or.inl (by simp [hs'])) (Or.inl ENNReal.ofReal_ne_top)]
    rw [mul_comm,← div_eq_mul_inv,← ENNReal.ofReal_div_of_pos hs]
    exact (ENNReal.ofReal_le_ofReal ((div_le_iff₀ hs).mpr hs2)).trans_eq (by norm_num)

  calc
    _ ≤ (ENNReal.ofReal s)⁻¹*(∫⁻ t in Ioc 0 s',heatPos t g x) :=
      mul_le_mul_left' (lintegral_mono' (Measure.restrict_mono hI le_rfl) le_rfl) _
    _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_right' hmul _

lemma heatAverage_le_continuousMax {d:ℕ} {s:ℝ} (hs:0<s) (g:HSpace d→ℝ≥0∞) (x:HSpace d):
    heatAverage s g x≤2*heatContinuousMax g x := by
  have ht:Tendsto mesh atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩:∃m:ℕ,mesh m<s:=(ht.eventually (gt_mem_nhds hs)).exists
  let n:ℕ:=Nat.ceil (s/mesh m)
  have hmesh:=mesh_pos m
  have hn:0<n:=Nat.ceil_pos.mpr (div_pos hs hmesh)
  have hsn:s≤(n:ℝ)*mesh m:=(div_le_iff₀ hmesh).mp (Nat.le_ceil _)
  have hsn2:(n:ℝ)*mesh m≤2*s:=by
    have hc:(n:ℝ)<s/mesh m+1:=Nat.ceil_lt_add_one (by positivity)
    have hh:((n:ℝ)*mesh m)<(s/mesh m+1)*mesh m:=mul_lt_mul_of_pos_right hc hmesh
    rw [add_mul,div_mul_cancel₀ _ hmesh.ne',one_mul] at hh
    linarith
  obtain ⟨k,hk⟩:=Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [hk] at hsn hsn2
  exact (heatAverage_comparison hs hsn hsn2 g x).trans
    (mul_le_mul_left' ((le_iSup (fun j:ℕ=>heatAverage ((j+1:ℕ)*mesh m) g x) k).trans
      (le_iSup (fun m=>heatGridMax (mesh m) g x) m)) _)

lemma heatPos_iSup {d:ℕ} (t:ℝ) {g:ℕ→HSpace d→ℝ≥0∞} (hg:∀m,Measurable (g m))
    (hm:Monotone g) (x:HSpace d):
    heatPos t (fun x=>⨆ m,g m x) x=⨆m,heatPos t (g m) x := by
  by_cases hz:t=0
  · subst t; simp [heatPos_zero]
  unfold heatPos
  simp only [if_neg hz,ENNReal.mul_iSup]
  exact lintegral_iSup (fun m=>(heatDensity_section_measurable _ _).mul (hg m))
    (fun i j hij y=>mul_le_mul_left' (hm hij y) _)

lemma heatAverage_iSup {d:ℕ} (s:ℝ) {g:ℕ→HSpace d→ℝ≥0∞} (hg:∀m,Measurable (g m))
    (hm:Monotone g) (x:HSpace d):
    heatAverage s (fun x=>⨆ m,g m x) x=⨆ m,heatAverage s (g m) x := by
  unfold heatAverage
  simp_rw [heatPos_iSup _ hg hm]
  rw [lintegral_iSup (fun m=>timeHeatSlice_measurable (hg m) x)
    (fun i j hij t=>heatPos_mono t (hm hij) x),ENNReal.mul_iSup]

lemma heatContinuousMax_iSup {d:ℕ} {g:ℕ→HSpace d→ℝ≥0∞} (hg:∀m,Measurable (g m))
    (hm:Monotone g) (x:HSpace d):
    heatContinuousMax (fun x=>⨆ m,g m x) x=⨆ m,heatContinuousMax (g m) x := by
  unfold heatContinuousMax heatGridMax
  simp_rw [heatAverage_iSup _ hg hm]
  apply le_antisymm
  · apply iSup_le
    intro m
    apply iSup_le
    intro n
    apply iSup_le
    intro k
    exact le_iSup_of_le k (le_iSup_of_le m (le_iSup_of_le n le_rfl))
  · apply iSup_le
    intro k
    apply iSup_le
    intro m
    apply iSup_le
    intro n
    exact le_iSup_of_le m (le_iSup_of_le n (le_iSup_of_le k le_rfl))

def heatTrunc {d:ℕ} (g:HSpace d→ℝ≥0∞) (m:ℕ) : HSpace d→ℝ≥0∞ :=
  (Metric.closedBall 0 (m:ℝ)).indicator (fun x=>min (g x) (m:ℝ≥0∞))
lemma heatTrunc_measurable {d:ℕ} {g:HSpace d→ℝ≥0∞} (hg:Measurable g) (m:ℕ):
    Measurable (heatTrunc g m) := (hg.min measurable_const).indicator Metric.isClosed_closedBall.measurableSet
lemma heatTrunc_bound {d:ℕ} (g:HSpace d→ℝ≥0∞) (m:ℕ) (x:HSpace d):
    heatTrunc g m x≤(m:ℝ≥0∞) := by
  unfold heatTrunc
  by_cases hx:x∈Metric.closedBall 0 (m:ℝ) <;> simp [hx]
lemma heatTrunc_le {d:ℕ} (g:HSpace d→ℝ≥0∞) (m:ℕ) (x:HSpace d):
    heatTrunc g m x≤g x := by
  unfold heatTrunc
  by_cases hx:x∈Metric.closedBall 0 (m:ℝ) <;> simp [hx]
lemma heatTrunc_integral_finite {d:ℕ} (g:HSpace d→ℝ≥0∞) (m:ℕ):
    (∫⁻x,heatTrunc g m x)≠⊤ := by
  unfold heatTrunc
  rw [lintegral_indicator Metric.isClosed_closedBall.measurableSet]
  apply ne_top_of_le_ne_top (b:=(m:ℝ≥0∞)*volume (Metric.closedBall (0:HSpace d) (m:ℝ)))
  · exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_closedBall_lt_top.ne
  · rw [← setLIntegral_const]
    exact lintegral_mono fun x=>min_le_right _ _

lemma heatTrunc_mono {d:ℕ} (g:HSpace d→ℝ≥0∞):
    Monotone (heatTrunc g) := by
  intro m n hmn x
  unfold heatTrunc
  by_cases hx:x∈Metric.closedBall (0:HSpace d) (m:ℝ)
  · have hy:x∈Metric.closedBall (0:HSpace d) (n:ℝ):=Metric.closedBall_subset_closedBall (by exact_mod_cast hmn) hx
    simp only [Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    exact min_le_min le_rfl (by exact_mod_cast hmn)
  · simp [hx]
lemma heatTrunc_sup {d:ℕ} (g:HSpace d→ℝ≥0∞) (x:HSpace d):
    (⨆ m,heatTrunc g m x)=g x := by
  apply le_antisymm
  · exact iSup_le fun m=>heatTrunc_le g m x
  · by_contra hn
    have ha:(⨆ m:ℕ,heatTrunc g m x) < g x:=lt_of_not_ge hn
    obtain ⟨m,hm⟩:=ENNReal.exists_nat_gt (ne_top_of_lt ha)
    obtain ⟨j,hj⟩:=exists_nat_gt ‖x‖
    let k:=max m j
    have hx:x∈Metric.closedBall (0:HSpace d) (k:ℝ) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact hj.le.trans (by exact_mod_cast le_max_right m j)
    have H:(⨆ m:ℕ,heatTrunc g m x) < min (g x) (k:ℝ≥0∞):=
      lt_min ha (hm.trans_le (by exact_mod_cast le_max_left m j))
    have hle:=le_iSup (fun m=>heatTrunc g m x) k
    exact (not_lt_of_ge (by simpa [heatTrunc,hx] using hle)) H

theorem heatContinuousMax_energy {d:ℕ} {g:HSpace d→ℝ≥0∞} (hg:Measurable g) {p:ℝ} (hp:1<p):
    ∫⁻ x,heatContinuousMax g x^p≤ENNReal.ofReal (hopfConstant p)*(∫⁻ x,g x^p) := by
  have he:g=(fun x=>⨆ m,heatTrunc g m x):=(funext (heatTrunc_sup g)).symm
  conv_lhs => rw [he]
  simp_rw [heatContinuousMax_iSup (heatTrunc_measurable hg) (heatTrunc_mono g),rpow_iSup_pos _ (by linarith:0<p)]
  rw [lintegral_iSup (fun m=>(heatContinuousMax_measurable (heatTrunc_measurable hg m)).pow_const p)
    (fun i j hij x=>ENNReal.rpow_le_rpow (by
      unfold heatContinuousMax heatGridMax heatAverage
      gcongr
      exact heatPos_mono _ (heatTrunc_mono g hij) _) (by linarith:0≤p))]
  apply iSup_le
  intro m
  exact (heatContinuousMax_energy_bounded (heatTrunc_measurable hg m) (heatTrunc_integral_finite g m)
    (m:ℝ≥0∞) (ENNReal.natCast_ne_top _) (heatTrunc_bound g m) hp).trans
    (mul_le_mul_left' (lintegral_mono fun x=>ENNReal.rpow_le_rpow (heatTrunc_le g m x) (by linarith:0≤p)) _)

end
end R263
