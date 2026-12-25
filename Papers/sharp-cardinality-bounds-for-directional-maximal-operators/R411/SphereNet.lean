import R411.RadialHilbert
namespace R411
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma pow_difference_bound {a b : ℝ} (hb : 0≤b) (hba : b≤a) (ha : a≤2) (n : ℕ) :
    a^n-b^n≤(n:ℝ)*2^n*(a-b) := by
  have ha0 := hb.trans hba
  induction n with
  | zero=>simp
  | succ n ih=>
    have H := mul_le_mul_of_nonneg_left ih ha0
    have H' := pow_le_pow_left₀ hb (hba.trans ha) n
    have H'' := mul_le_mul_of_nonneg_left H' (sub_nonneg.mpr hba)
    have hbnd := mul_le_mul_of_nonneg_right ha (mul_nonneg (mul_nonneg (by positivity : (0:ℝ)≤n) (by positivity : (0:ℝ)≤2^n)) (sub_nonneg.mpr hba))
    calc
      _ = a*(a^n-b^n)+(a-b)*b^n := by rw [pow_succ,pow_succ]; ring
      _ ≤ a*((n:ℝ)*2^n*(a-b))+(a-b)*2^n := add_le_add H H''
      _ ≤ 2*((n:ℝ)*2^n*(a-b))+(a-b)*2^n := add_le_add_right hbnd _
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ]
        nlinarith [mul_nonneg (show (0:ℝ)≤2^n by positivity) (sub_nonneg.mpr hba)]
def sphereSeparated {n : ℕ} (δ : ℝ) (V : Finset (DVec n)) : Prop :=
  (∀ v∈V,‖v‖=1) ∧ ∀ v∈V,∀ w∈V,v≠w→δ≤dist v w

lemma sphereSeparated_card_mul {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1)
    {V : Finset (DVec n)} (hV : sphereSeparated δ V) :
    (V.card:ℝ)*δ^(n-1)≤(n:ℝ)*4^n := by
  let r := δ/2
  have hr : 0<r := by unfold r; positivity
  have hr1 : r≤1/2 := by unfold r; linarith
  let U : Set (DVec n) := ⋃ v∈V,Metric.ball v r
  let A : Set (DVec n) := Metric.ball 0 (1+r) \ Metric.ball 0 (1-r)
  let C := volume (Metric.ball (0:DVec n) 1)
  have hC0 : 0<C := Metric.measure_ball_pos volume _ (by norm_num)
  have hCt : C≠⊤ := ne_of_lt measure_ball_lt_top
  have hCr : 0<C.toReal := ENNReal.toReal_pos hC0.ne' hCt
  have hpair : (↑V:Set (DVec n)).PairwiseDisjoint (fun v=>Metric.ball v r) := by
    intro v hv w hw hne
    apply Metric.ball_disjoint_ball
    exact (show r+r=δ by unfold r; ring) ▸ hV.2 v hv w hw hne
  have hUA : U⊆A := by
    intro x hx
    obtain ⟨v,hv,hxv⟩ := by simpa [U,Set.mem_iUnion] using hx
    have hvn := hV.1 v hv
    have hdist : ‖x-v‖<r := by simpa [Metric.mem_ball,dist_eq_norm] using hxv
    have h1 : ‖x‖≤‖x-v‖+‖v‖ := by simpa using norm_add_le (x-v) v
    have h2 : ‖v‖-‖x‖≤‖x-v‖ := by
      rw [← norm_sub_rev]
      exact norm_sub_norm_le _ _
    exact ⟨by simpa [Metric.mem_ball,dist_zero_right] using (show ‖x‖<1+r by linarith),by
      simpa [Metric.mem_ball,dist_zero_right] using (show ¬ ‖x‖<1-r by linarith)⟩
  have hU : volume U=(V.card:ℝ≥0∞)*(ENNReal.ofReal (r^n)*C) := by
    rw [measure_biUnion_finset hpair (fun _ _=>Metric.isOpen_ball.measurableSet)]
    simp_rw [(volume:Measure (DVec n)).addHaar_ball_of_pos _ hr,finrank_euclideanSpace_fin]
    simp [C,nsmul_eq_mul]
  have hA : volume A=ENNReal.ofReal ((1+r)^n)*C-ENNReal.ofReal ((1-r)^n)*C := by
    unfold A
    rw [measure_diff (Metric.ball_subset_ball (by linarith : 1-r≤1+r)) Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (ne_of_lt measure_ball_lt_top),
      (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by linarith : 0<1+r),
      (volume:Measure (DVec n)).addHaar_ball_of_pos _ (by linarith : 0<1-r),finrank_euclideanSpace_fin]
  have hAfinite : volume A≠⊤ := ne_of_lt ((measure_mono (show A⊆Metric.ball 0 (1+r) from diff_subset)).trans_lt measure_ball_lt_top)
  have H := ENNReal.toReal_mono hAfinite (measure_mono hUA)
  rw [hU,hA,ENNReal.toReal_sub_of_le (by
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith : 1-r≤1+r) _)) _) 
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hCt)] at H
  simp only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (pow_nonneg hr.le _),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0≤1+r) _),
    ENNReal.toReal_ofReal (pow_nonneg (by linarith : 0≤1-r) _)] at H
  have H' : (V.card:ℝ)*r^n≤(1+r)^n-(1-r)^n := by
    apply (mul_le_mul_right hCr).mp
    nlinarith only [H]
  have hpow := pow_difference_bound (by linarith : 0≤1-r) (by linarith : 1-r≤1+r) (by linarith : 1+r≤2) n
  have H'' : (V.card:ℝ)*r^n≤(n:ℝ)*2^n*δ := H'.trans (by simpa [r] using hpow)
  have Hδ : (V.card:ℝ)*δ^n≤(n:ℝ)*4^n*δ := by
    have HH := mul_le_mul_of_nonneg_right H'' (show 0≤(2:ℝ)^n by positivity)
    unfold r at HH
    rw [div_pow,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0))] at HH
    calc _ ≤ (n:ℝ)*2^n*δ*2^n := HH
         _ = _ := by rw [show (4:ℝ)=2*2 by norm_num,mul_pow]; ring
  have hp : δ^n=δ^(n-1)*δ := by conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ]
  rw [hp,← mul_assoc] at Hδ
  exact (mul_le_mul_right hδ).mp Hδ

/-- Exact finite Euclidean sphere net at the correct cardinality power,
derived by shell packing, not a supplied covering theorem. -/
theorem exists_sphere_net {n : ℕ} (hn : 1≤n) {δ : ℝ} (hδ : 0<δ) (hδ1 : δ≤1) :
    ∃ V : Finset (DVec n), sphereSeparated δ V ∧
      (V.card:ℝ)*δ^(n-1)≤(n:ℝ)*4^n ∧ ∀ x : DVec n,‖x‖=1→∃ v∈V,dist x v<δ := by
  let P := fun k : ℕ=>∃ V : Finset (DVec n),sphereSeparated δ V ∧ V.card=k
  let B := Nat.ceil ((n:ℝ)*4^n/δ^(n-1))
  have hP0 : P 0 := ⟨∅,by simp [sphereSeparated],rfl⟩
  have hPB : ∀ k,P k→k≤B := by
    intro k hk
    obtain ⟨V,hV,rfl⟩ := hk
    have H := sphereSeparated_card_mul hn hδ hδ1 hV
    have HH := (le_div_iff₀ (pow_pos hδ _)).2 H
    have Hceil : (V.card:ℝ)≤(B:ℝ) := HH.trans (Nat.le_ceil _)
    exact_mod_cast Hceil 
  let k := Nat.findGreatest P B
  obtain ⟨V,hV,hcard⟩ := Nat.findGreatest_spec (Nat.zero_le B) hP0
  refine ⟨V,hV,sphereSeparated_card_mul hn hδ hδ1 hV,?_⟩
  intro x hx
  classical
  by_contra! hf
  have hxV : x∉V := by
    intro H
    exact (not_le_of_gt hδ) (by simpa using hf x H)
  have hNew : sphereSeparated δ (insert x V) := by
    constructor
    · intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact hV.1 y hy
    · intro y hy w hw hne
      rcases mem_insert.mp hy with hxy|hyV
      · subst y
        rcases mem_insert.mp hw with hwx|hwV
        · subst w; contradiction
        · exact hf w hwV
      · rcases mem_insert.mp hw with hwx|hwV
        · subst w; rw [dist_comm]; exact hf y hyV
        · exact hV.2 y hyV w hwV hne
  have hNewP : P (k+1) := ⟨insert x V,hNew,by rw [card_insert_of_notMem hxV,hcard]⟩
  exact (Nat.findGreatest_is_greatest (Nat.lt_succ_self k) (hPB _ hNewP)) hNewP

end
end R411
