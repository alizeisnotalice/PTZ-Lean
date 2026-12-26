import R427.ActualRings
import R427.RadialRows

/-! Actual analytic two-monomial sharpness for the paper's radial row theorem.
Extracts the unavoidable Taylor coefficient through a genuine contour
integral; the scalar exponent computation is not substituted for analytic
solution quantification. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators
noncomputable section

def radialSharpAlpha (N : ℕ) : ℝ := (N-1:ℕ)/(N:ℝ)
def radialSharpF1 (δ : ℝ) (_ : ℂ) : ℂ := (δ:ℂ)/(Real.sqrt (1+δ^2):ℂ)
def radialSharpF2 (δ : ℝ) (N : ℕ) (z : ℂ) : ℂ := z^N/(Real.sqrt (1+δ^2):ℂ)
def radialSharpTau (δ q : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ((δ^(q-radialSharpAlpha N)/(1+δ^2)^(q/2):ℝ):ℂ)*z^(N-1)

lemma exists_sharp_alpha {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    ∃ N : ℕ, 1 ≤ N ∧ 0 ≤ radialSharpAlpha N ∧ radialSharpAlpha N ≤ q ∧
      q-1 < radialSharpAlpha N := by
  by_cases hq : q < 1
  · exact ⟨1,le_rfl,by norm_num [radialSharpAlpha],by simpa [radialSharpAlpha] using hq0.le,
      by simpa [radialSharpAlpha] using sub_neg.mpr hq⟩
  · obtain ⟨N,hN⟩ := exists_nat_gt (1/(2-q))
    have hN0 : 0 < (N:ℝ) := lt_trans (div_pos (by norm_num) (by linarith)) hN
    have hN1 : 1 ≤ N := by exact_mod_cast (show (0:ℝ)<N from hN0)
    have hα : radialSharpAlpha N = 1-1/(N:ℝ) := by
      unfold radialSharpAlpha
      rw [Nat.cast_sub hN1]
      field_simp <;> ring
    refine ⟨N,hN1,?_,?_,?_⟩
    · unfold radialSharpAlpha; positivity
    · rw [hα]; have := div_nonneg (by norm_num : (0:ℝ)≤1) hN0.le; linarith
    · rw [hα]
      have hh := (div_lt_iff₀ (by linarith : 0<2-q)).mp hN
      have h' := (div_lt_iff₀ hN0).mpr (show (1:ℝ)<(2-q)*(N:ℝ) by linarith)
      linarith

lemma radialSharpRow_sq (δ : ℝ) (N : ℕ) (z : ℂ) :
    rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z^2=
      (δ^2+‖z‖^(2*N))/(1+δ^2) := by
  rw [rowNorm_sq]
  unfold radialSharpF1 radialSharpF2
  rw [norm_div,norm_div,Complex.norm_real,Complex.norm_real,norm_pow]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [div_pow,div_pow, sq_abs,Real.sq_sqrt (by positivity : 0 ≤ 1+δ^2)]
  rw [show 2*N=N*2 by omega,pow_mul]
  ring

lemma radialSharp_row_le_one {δ : ℝ} (N : ℕ) {z : ℂ} (hz : z ∈ unitDisk) :
    rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z ≤ 1 := by
  have hh := radialSharpRow_sq δ N z
  have hn : ‖z‖≤1 := ((mem_unitDisk_iff z).mp hz).le
  have hp : ‖z‖^(2*N) ≤ 1 := pow_le_one₀ (norm_nonneg _) hn
  have hs : rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z^2 ≤ 1 := by
    rw [hh]; exact (div_le_one (by positivity)).mpr (by linarith)
  nlinarith [rowNorm_nonneg (radialSharpF1 δ) (radialSharpF2 δ N) z]

lemma radialSharp_tau_gate {δ q : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1 ≤ N)
    (hα : radialSharpAlpha N ≤ q) (z : ℂ) :
    ‖radialSharpTau δ q N z‖ ≤ rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z ^ q := by
  let r := ‖z‖
  let α := radialSharpAlpha N
  let x := r^N/δ
  have hr0 := norm_nonneg z
  have hα0 : 0 ≤ α := by dsimp [α,radialSharpAlpha]; positivity
  have hx0 : 0 ≤ x := div_nonneg (pow_nonneg hr0 _) hδ.le
  have hn0 : (N:ℝ)≠0 := by exact_mod_cast (by omega : N≠0)
  have hnα : (N:ℝ)*α = (N-1:ℕ) := by
    dsimp [α,radialSharpAlpha]; field_simp
  have hpow : r^(N-1)=(r^N)^α := by
    rw [← Real.rpow_natCast r N,← Real.rpow_mul hr0,hnα,Real.rpow_natCast]
  have hnorm : rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z =
      Real.sqrt ((δ^2+r^(2*N))/(1+δ^2)) := by
    rw [← radialSharpRow_sq,Real.sqrt_sq (rowNorm_nonneg _ _ _)]
  have hbase : (δ^2+r^(2*N))/(1+δ^2) = (δ^2*(1+x^2))/(1+δ^2) := by
    dsimp [x]
    rw [pow_mul,show (r^2)^N=(r^N)^2 by rw [← pow_mul,← pow_mul,mul_comm 2 N]]
    field_simp <;> ring
  have hD : 0 < (1+δ^2:ℝ) := by positivity
  have hcoef : 0 ≤ δ^(q-α)/(1+δ^2)^(q/2) := by positivity
  unfold radialSharpTau
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hcoef,norm_pow]
  change δ^(q-α)/(1+δ^2)^(q/2)*r^(N-1) ≤ _
  rw [hpow,show r^N=δ*x by dsimp [x]; field_simp,Real.mul_rpow hδ.le hx0]
  rw [hnorm,hbase,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),show (1/2:ℝ)*q=q/2 by ring,
    Real.div_rpow (by positivity) hD.le,Real.mul_rpow (sq_nonneg δ) (by positivity),
    ← Real.rpow_natCast δ 2,← Real.rpow_mul hδ.le,show ((2:ℕ):ℝ)*(q/2)=q by norm_num; ring]
  simp only [Real.rpow_natCast]
  have h := rpow_le_one_add_sq_rpow hx0 hα0 hα
  have hs : δ^(q-α)*δ^α=δ^q := by rw [← Real.rpow_add hδ]; congr 1; ring
  calc
    _ = δ^q*x^α/(1+δ^2)^(q/2) := by rw [← hs]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hδ.le _))
      (Real.rpow_nonneg hD.le _)

lemma radialSharpF1_diff (δ : ℝ) : Differentiable ℂ (radialSharpF1 δ) := differentiable_const _
lemma radialSharpF2_diff (δ : ℝ) (N : ℕ) : Differentiable ℂ (radialSharpF2 δ N) :=
  (differentiable_id.pow N).div_const _
lemma radialSharpTau_diff (δ q : ℝ) (N : ℕ) : Differentiable ℂ (radialSharpTau δ q N) :=
  (differentiable_const _).mul (differentiable_id.pow _)

/-- Actual radial weak-power witnesses: all complex z, true Euclidean row,
and analytic scalar data. -/
theorem radial_sharp_data {δ q : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1≤N)
    (hα : radialSharpAlpha N ≤ q) :
      IsHInfinity (radialSharpF1 δ) ∧ IsHInfinity (radialSharpF2 δ N) ∧
      IsHInfinity (radialSharpTau δ q N) ∧
      (∀ z ∈ unitDisk,rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z≤1) ∧
      (∀ z w, ‖z‖=‖w‖ → rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z =
        rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) w) ∧
      (∀ z ∈ unitDisk, ‖radialSharpTau δ q N z‖≤rowNorm (radialSharpF1 δ) (radialSharpF2 δ N) z^q) := by
  refine ⟨⟨(radialSharpF1_diff δ).differentiableOn,1,fun z hz =>
    (rowNorm_ge_first _ _ _).trans (radialSharp_row_le_one N hz)⟩,
    ⟨(radialSharpF2_diff δ N).differentiableOn,1,fun z hz =>
      (rowNorm_ge_second _ _ _).trans (radialSharp_row_le_one N hz)⟩,
    ⟨(radialSharpTau_diff δ q N).differentiableOn,‖((δ^(q-radialSharpAlpha N)/(1+δ^2)^(q/2):ℝ):ℂ)‖,?_⟩,
    fun z hz => radialSharp_row_le_one N hz,?_,fun z _ => radialSharp_tau_gate hδ hN hα z⟩
  · intro z hz
    unfold radialSharpTau
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ((mem_unitDisk_iff z).mp hz).le)
  · intro z w h
    have hz := radialSharpRow_sq δ N z
    have hw := radialSharpRow_sq δ N w
    rw [h] at hz
    nlinarith [rowNorm_nonneg (radialSharpF1 δ) (radialSharpF2 δ N) z,
      rowNorm_nonneg (radialSharpF1 δ) (radialSharpF2 δ N) w]

lemma normalizedCircle_sub {r : ℝ} {f g : ℂ → ℂ}
    (hr : 0 ≤ r) (hf : ContinuousOn f (sphere 0 r))
    (hg : ContinuousOn g (sphere 0 r)) :
    normalizedCircle r (fun z => f z-g z)=normalizedCircle r f-normalizedCircle r g := by
  unfold normalizedCircle
  rw [circleIntegral.integral_sub (hf.circleIntegrable hr) (hg.circleIntegrable hr), smul_sub]

lemma normalizedCircle_congr {r : ℝ} {f g : ℂ → ℂ}
    (hr : 0 ≤ r) (h : EqOn f g (sphere 0 r)) :
    normalizedCircle r f=normalizedCircle r g := by
  unfold normalizedCircle; rw [circleIntegral.integral_congr hr h]

lemma radialSharp_coefficient_lower {δ q : ℝ} {N : ℕ} (hδ : 0 < δ) (hN : 1≤N)
    {g1 g2 : ℂ → ℂ} (hg2 : DifferentiableOn ℂ g2 unitDisk)
    (hsol : ∀ z ∈ unitDisk, radialSharpF1 δ z*g1 z+radialSharpF2 δ N z*g2 z =
      radialSharpTau δ q N z) {M : ℝ} (hM : ∀ z ∈ unitDisk, ‖g1 z‖≤M) :
    ((1+δ^2)^((1-q)/2)*δ^(q-radialSharpAlpha N-1)) * (1/2:ℝ)^(N-1) ≤ M := by
  let c := (1+δ^2)^((1-q)/2)*δ^(q-radialSharpAlpha N-1)
  let r := (1/2:ℝ)
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hC : 0 < c := by dsimp [c]; positivity
  have hD : 0 < 1+δ^2 := by positivity
  have hden : (Real.sqrt (1+δ^2):ℂ) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hD)
  have hd : (δ:ℂ)≠0 := by exact_mod_cast ne_of_gt hδ
  have hc_eq : c = Real.sqrt (1+δ^2) * (δ^(q-radialSharpAlpha N)/(1+δ^2)^(q/2))/δ := by
    unfold c
    rw [Real.rpow_sub hδ,Real.rpow_one,Real.sqrt_eq_rpow,show (1-q)/2=(1/2:ℝ)-q/2 by ring,Real.rpow_sub hD]
    ring
  have hS : sphere (0:ℂ) r ⊆ unitDisk := fun z hz => (mem_unitDisk_iff z).mpr (by
    have h : ‖z‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    rw [h]; exact hr1)
  have hnz : ∀ z ∈ sphere (0:ℂ) r,z≠0 := fun z hz => norm_pos_iff.mp (by
    have h : ‖z‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    rw [h]; exact hr0)
  have heq : EqOn (fun z => g1 z/z^N) (fun z => (c:ℂ)/z-g2 z/(δ:ℂ)) (sphere 0 r) := by
    intro z hz
    have hz' := hnz z hz
    have h := hsol z (hS hz)
    unfold radialSharpF1 radialSharpF2 radialSharpTau at h
    have hcoef : (c:ℂ) = (Real.sqrt (1+δ^2):ℂ) *
        ((δ^(q-radialSharpAlpha N)/(1+δ^2)^(q/2):ℝ):ℂ)/(δ:ℂ) := by exact_mod_cast hc_eq
    change g1 z/z^N=(c:ℂ)/z-g2 z/(δ:ℂ)
    have hzN : z^N ≠ 0 := pow_ne_zero _ hz'
    have hzN1 : z^N=z^(N-1)*z := by rw [← pow_succ,show N-1+1=N by omega]
    let C := ((δ^(q-radialSharpAlpha N)/(1+δ^2)^(q/2):ℝ):ℂ)
    have hmul : (δ:ℂ)*g1 z+z^N*g2 z = (Real.sqrt (1+δ^2):ℂ)*C*z^(N-1) := by
      calc
        _ = (Real.sqrt (1+δ^2):ℂ)*((δ:ℂ)/(Real.sqrt (1+δ^2):ℂ)*g1 z +
          z^N/(Real.sqrt (1+δ^2):ℂ)*g2 z) := by field_simp [hden]
        _ = _ := by rw [h]; dsimp [C]; ring
    calc
      _ = ((δ:ℂ)*g1 z+z^N*g2 z)/((δ:ℂ)*z^N)-g2 z/(δ:ℂ) := by field_simp [hd,hzN] <;> ring
      _ = _ := by
        rw [hmul,hcoef]
        change (Real.sqrt (1+δ^2):ℂ)*C*z^(N-1)/((δ:ℂ)*z^N)-g2 z/(δ:ℂ) =
          ((Real.sqrt (1+δ^2):ℂ)*C/(δ:ℂ))/z-g2 z/(δ:ℂ)
        congr 1
        field_simp [hd,hz',hzN]
        rw [hzN1]
        ring
  have hcont : ContinuousOn (fun z : ℂ => (c:ℂ)/z) (sphere 0 r) :=
    continuousOn_const.div continuousOn_id hnz
  have hga : DifferentiableOn ℂ (fun z => g2 z/(δ:ℂ)) unitDisk := hg2.div_const _
  have hga0 : normalizedCircle r (fun z => g2 z/(δ:ℂ))=0 := by
    apply normalizedCircle_eq_zero_disk hr0.le
    · exact hga.continuousOn.mono (fun z hz => (mem_unitDisk_iff z).mpr (lt_of_le_of_lt
        (by simpa [Metric.mem_closedBall,dist_zero_right] using hz) hr1))
    · intro z hz
      exact hga.differentiableAt (isOpen_unitDisk.mem_nhds ((mem_unitDisk_iff z).mpr (lt_of_le_of_lt
        (by simpa [Metric.mem_closedBall,dist_zero_right] using hz) hr1)))
  have hI := normalizedCircle_congr hr0.le heq
  rw [normalizedCircle_sub hr0.le hcont (hga.continuousOn.mono hS),
    normalizedCircle_const_div r hr0 (c:ℂ),hga0,sub_zero] at hI
  have hnorm : ‖normalizedCircle r (fun z => g1 z/z^N)‖ ≤ r*(M/r^N) := by
    unfold normalizedCircle
    apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr0.le
    intro z hz
    have hnr : ‖z‖=r := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    rw [norm_div,norm_pow,hnr]
    exact div_le_div_of_nonneg_right (hM z (hS hz)) (pow_nonneg hr0.le _)
  rw [hI,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC] at hnorm
  change c*r^(N-1) ≤ M
  have hrN : 0 < r^N := pow_pos hr0 _
  rw [← mul_div_assoc] at hnorm
  have hh := (le_div_iff₀ hrN).mp hnorm
  rw [show r^N=r^(N-1)*r by rw [← pow_succ,show N-1+1=N by omega]] at hh
  nlinarith [mul_pos hr0 (pow_pos hr0 (N-1))]

/-- The "least positive power" lower half of the radial theorem: for every
0<q<2, arbitrary candidate uniform bound is defeated by actual two-generator
analytic radial data and every bounded analytic solution. -/
theorem paper_radial_power_sharpness (q : ℝ) (hq0 : 0 < q) (hq2 : q < 2) (M : ℝ) :
    ∃ f1 f2 tau : ℂ → ℂ,
      IsHInfinity f1 ∧ IsHInfinity f2 ∧ IsHInfinity tau ∧
      (∀ z ∈ unitDisk, rowNorm f1 f2 z ≤ 1) ∧
      (∀ z w, ‖z‖=‖w‖ → rowNorm f1 f2 z=rowNorm f1 f2 w) ∧
      (∀ z ∈ unitDisk, ‖tau z‖≤rowNorm f1 f2 z^q) ∧
      ¬ ∃ g1 g2 : ℂ → ℂ, IsHInfinity g1 ∧ IsHInfinity g2 ∧
        (∀ z ∈ unitDisk, f1 z*g1 z+f2 z*g2 z=tau z) ∧
        (∀ z ∈ unitDisk,rowNorm g1 g2 z≤M) := by
  obtain ⟨N,hN,hα0,hα,hαgt⟩ := exists_sharp_alpha hq0 hq2
  let r := (1/2:ℝ)^(N-1)
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨δ,hδ,hδ1,hlarge⟩ := power_sharpness_unbounded hq0 hq2 hαgt ((max M 0+1)/r)
  obtain ⟨h1,h2,ht,hnorm,hrad,hgate⟩ := radial_sharp_data hδ hN hα
  refine ⟨radialSharpF1 δ,radialSharpF2 δ N,radialSharpTau δ q N,h1,h2,ht,hnorm,hrad,hgate,?_⟩
  rintro ⟨g1,g2,hg1,hg2,hsol,hM⟩
  have hl := radialSharp_coefficient_lower hδ hN hg2.1 hsol
    (fun z hz => (rowNorm_ge_first g1 g2 z).trans (hM z hz))
  have hh := (div_le_iff₀ hr).mp hlarge
  linarith [le_max_left M 0]

end
end R427
