import GridSqrt.Transfer
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.Topology.Bases
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Optional classical finite-dimensional weak-(1,1) existence receiver.
We prove a crude constant 4^n using the actual sup-metric closed cubes;
this does not change the paper's asymptotic lower bound. Source draft,
awaiting the pinned compiler; no verified status is asserted. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Metric Filter Real
open scoped ENNReal Topology Function

theorem cube_eq_closedBall {n : ℕ} (x : Point n) {b : ℝ} (hb : 0≤b) :
    cube b x=Metric.closedBall x (b/2) := by
  rw [closedBall_pi x (by positivity : 0≤b/2)]
  simp only [cube,Real.closedBall_eq_Icc]

theorem maximal_nonstrict_witness {n : ℕ} {f : Point n→ℝ} {lam : ℝ}
    (x : Point n) (hx : ENNReal.ofReal lam<maximal f x) :
    ∃ b : ℝ,0<b ∧ ENNReal.ofReal lam<functionAverage f b x := by
  unfold maximal at hx
  obtain ⟨b,hb⟩ := lt_iSup_iff.mp hx
  obtain ⟨hpos,hb'⟩ := lt_iSup_iff.mp hb
  exact ⟨b,hpos,hb'⟩

theorem functionAverage_mass_bound {n : ℕ} {f : Point n→ℝ} {lam b : ℝ}
    (hl : 0<lam) (hb : 0<b) (x : Point n)
    (h : ENNReal.ofReal lam<functionAverage f b x) :
    lam*b^n < ∫ y in cube b x, |f y| ∂volume := by
  unfold functionAverage at h
  exact (lt_div_iff₀ (pow_pos hb _)).mp
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).mp h)

theorem weakAdmissible_four_pow {n : ℕ} (hn : 0<n) :
    weakAdmissible n (ENNReal.ofReal ((4:ℝ)^n)) := by
  intro f hf lam hl
  let I : ℝ := ∫ x, |f x| ∂volume
  have hI : 0≤I := integral_nonneg fun x=>abs_nonneg _
  let A := {z : Point n × ℝ | 0<z.2 ∧
    ENNReal.ofReal lam<functionAverage f z.2 z.1}
  have hmass (z : Point n × ℝ) (hz : z∈A) :
      lam*z.2^n < ∫ y in cube z.2 z.1,|f y| ∂volume :=
    functionAverage_mass_bound hl hz.1 z.1 hz.2
  have hside (z : Point n × ℝ) (hz : z∈A) : z.2≤max 1 (I/lam) := by
    by_cases hh : z.2≤1
    · exact hh.trans (le_max_left _ _)
    · have hp : z.2≤z.2^n := le_self_pow₀ (le_of_lt (lt_of_not_ge hh)) hn.ne'
      have hglob : (∫ y in cube z.2 z.1, |f y| ∂volume)≤I :=
        setIntegral_le_integral hf.abs (ae_of_all _ (fun x=>abs_nonneg _))
      have hmul := (mul_le_mul_of_nonneg_left hp hl.le).trans_lt ((hmass z hz).trans_le hglob)
      exact ((lt_div_iff₀ hl).mpr (by simpa [mul_comm] using hmul)).le.trans (le_max_right _ _)
  let r (z : Point n × ℝ) : ℝ := z.2/2
  have hr (z : Point n × ℝ) (hz : z∈A) : r z≤max 1 (I/lam) := by
    unfold r
    exact (by linarith [hz.1] : z.2/2≤z.2).trans (hside z hz)
  obtain ⟨U,hUA,hdis,hcov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      A Prod.fst r (max 1 (I/lam)) hr 4 (by norm_num)
  have hcount : U.Countable := hdis.countable_of_nonempty_interior fun z hz=>by
    have hpos : 0<r z := by unfold r; exact half_pos (hUA hz).1
    exact ⟨z.1,ball_subset_interior_closedBall (mem_ball_self hpos)⟩
  letI : Countable U := hcount.to_subtype
  let small (z : U) : Set (Point n) := cube z.val.2 z.val.1
  let large (z : U) : Set (Point n) := cube (4*z.val.2) z.val.1
  have hsmall (z : U) : small z=Metric.closedBall z.val.1 (r z.val) :=
    cube_eq_closedBall _ (hUA z.property).1.le
  have hlarge (z : U) : large z=Metric.closedBall z.val.1 (4*r z.val) := by
    unfold large
    rw [cube_eq_closedBall _ (mul_nonneg (by norm_num) (hUA z.property).1.le : 0≤4*z.val.2)]
    congr 1
    unfold r
    ring
  have hdis' : Pairwise (Disjoint on small) := by
    intro z w hzw
    change Disjoint (small z) (small w)
    simp only [hsmall]
    exact hdis z.property w.property (fun hh=>hzw (Subtype.ext hh))
  have hcover : {x | ENNReal.ofReal lam<maximal f x}⊆⋃ z : U,large z := by
    intro x hx
    obtain ⟨b,hbp,hba⟩ := maximal_nonstrict_witness x hx
    have hb : (x,b)∈A := ⟨hbp,hba⟩
    obtain ⟨z,hz,hcovz⟩ := hcov (x,b) hb
    refine mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    rw [hlarge]
    exact hcovz (Metric.mem_closedBall_self (by unfold r;exact div_nonneg hbp.le (by norm_num)))
  have hcost (z : U) : ENNReal.ofReal lam*volume (large z) ≤
      ENNReal.ofReal ((4:ℝ)^n)*
        (∫⁻ y in small z, ENNReal.ofReal (|f y|) ∂volume) := by
    have hz : 0<z.val.2 := (hUA z.property).1
    have hmass' := (hmass z.val (hUA z.property)).le
    have hen := ENNReal.ofReal_le_ofReal hmass'
    rw [ENNReal.ofReal_mul hl.le,ofReal_integral_eq_lintegral_ofReal
      hf.abs.restrict (ae_of_all _ fun _=>abs_nonneg _)] at hen
    have hv : volume (large z)=
        ENNReal.ofReal ((4:ℝ)^n)*ENNReal.ofReal (z.val.2^n) := by
      unfold large
      rw [cube_volume _ (mul_pos (by norm_num) hz),mul_pow,
        ENNReal.ofReal_mul (by positivity)]
    rw [hv]
    calc
      _ = ENNReal.ofReal ((4:ℝ)^n)*
          (ENNReal.ofReal lam*ENNReal.ofReal (z.val.2^n)) := by ac_rfl
      _ ≤ _ := mul_le_mul_right hen _
  calc
    ENNReal.ofReal lam*volume {x | ENNReal.ofReal lam<maximal f x}
        ≤ ENNReal.ofReal lam*(∑' z : U, volume (large z)) :=
        mul_le_mul_right ((measure_mono hcover).trans (measure_iUnion_le large)) _
    _ = ∑' z : U,ENNReal.ofReal lam*volume (large z) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' z : U,ENNReal.ofReal ((4:ℝ)^n)*
        (∫⁻ y in small z,ENNReal.ofReal (|f y|) ∂volume) := tsum_le_tsum hcost
    _ = ENNReal.ofReal ((4:ℝ)^n)*
        (∫⁻ y in ⋃ z : U,small z,ENNReal.ofReal (|f y|) ∂volume) := by
        rw [ENNReal.tsum_mul_left,lintegral_iUnion (fun z=>cube_measurable _ _) hdis']
    _ ≤ ENNReal.ofReal ((4:ℝ)^n)*(∫⁻ y,ENNReal.ofReal (|f y|) ∂volume) :=
        mul_le_mul_right (lintegral_mono' Measure.restrict_le_self le_rfl) _
    _ = ENNReal.ofReal ((4:ℝ)^n)*ENNReal.ofReal I := by
        rw [←ofReal_integral_eq_lintegral_ofReal hf.abs (ae_of_all _ fun _=>abs_nonneg _)]

end GridSqrt
