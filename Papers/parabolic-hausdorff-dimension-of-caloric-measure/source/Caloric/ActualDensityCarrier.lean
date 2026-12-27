import Caloric.ActualDimensions
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-! Genuine upper-density exceptional set and positive compact carrier,
the geometric first step of public Lemma 1. No assumed Frostman measure
or hidden geometric model. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set MeasureTheory Filter Metric Real Function

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X]

section Density
variable (μ : Measure X) [IsFiniteMeasure μ]

/-- With rational radii the good sets are transparently Borel. Below
their constraint is extended to every real radius. -/
def boundedDensity (s : ℝ) (N : ℕ) : Set X :=
  {x | ∀ q : ℚ,0<(q:ℝ)→(q:ℝ)<1/((N:ℝ)+1)→
    μ (ball x (q:ℝ))≤((N:ℝ≥0∞)+1)*ENNReal.ofReal ((q:ℝ)^s)}

def infiniteDensity (s : ℝ) : Set X :=
  (⋃ N : ℕ,boundedDensity μ s N)ᶜ

theorem measure_ball_measurable (r : ℝ) :
    Measurable (fun x : X=>μ (ball x r)) := by
  let A : Set (X×X) := {p | dist p.2 p.1<r}
  have hA : MeasurableSet A := measurableSet_lt
    (continuous_snd.dist continuous_fst).measurable measurable_const
  have he (x : X) : (Prod.mk x) ⁻¹' A=ball x r := by
    ext y; rfl
  simpa only [he] using measurable_measure_prodMk_left (ν:=μ) hA

theorem boundedDensity_measurable (s : ℝ) (N : ℕ) :
    MeasurableSet (boundedDensity μ s N) := by
  let A (q : ℚ) := {x : X | 0<(q:ℝ)→(q:ℝ)<1/((N:ℝ)+1)→
    μ (ball x (q:ℝ))≤((N:ℝ≥0∞)+1)*ENNReal.ofReal ((q:ℝ)^s)}
  have hA (q : ℚ) : MeasurableSet (A q) := by
    by_cases hg : 0<(q:ℝ) ∧ (q:ℝ)<1/((N:ℝ)+1)
    · have he : A q={x : X | μ (ball x (q:ℝ))≤
          ((N:ℝ≥0∞)+1)*ENNReal.ofReal ((q:ℝ)^s)} := by
        ext x
        change (_ → _ → _) ↔ _
        exact ⟨fun h=>h hg.1 hg.2,fun h _ _=>h⟩
      rw [he]
      exact measurableSet_le (measure_ball_measurable μ _) measurable_const
    · have he : A q=univ := by
        ext x
        simp only [A,mem_setOf_eq,mem_univ,true_iff]
        constructor
        · intro _;trivial
        · intro _ h₁ h₂
          exact (hg ⟨h₁,h₂⟩).elim
      rw [he];exact MeasurableSet.univ
  have he : boundedDensity μ s N=⋂ q,A q := by ext x; simp [boundedDensity,A]
  rw [he]
  exact MeasurableSet.iInter hA

theorem infiniteDensity_measurable (s : ℝ) : MeasurableSet (infiniteDensity μ s) :=
  (MeasurableSet.iUnion (boundedDensity_measurable μ s)).compl

theorem infiniteDensity_witness {s : ℝ} {x : X} (hx : x∈infiniteDensity μ s)
    (N : ℕ) :
    ∃ r : ℝ,0<r ∧ r<1/((N:ℝ)+1) ∧
      ((N:ℝ≥0∞)+1)*ENNReal.ofReal (r^s)<μ (ball x r) := by
  have hn : x∉boundedDensity μ s N := by
    exact fun h=>hx (mem_iUnion.mpr ⟨N,h⟩)
  change ¬(∀ q : ℚ,0<(q:ℝ)→(q:ℝ)<1/((N:ℝ)+1)→_) at hn
  push_neg at hn
  obtain ⟨q,hq,hq',hgt⟩ := hn
  exact ⟨q,hq,hq',hgt⟩

/-- Enlarged open balls selected via the actual Vitali disjoint
covering theorem. Every ball is witnessed by a large μ-mass. -/
theorem exists_badDensity_cover (s : ℝ) (N : ℕ) :
    ∃ U : Set (X×ℝ),U.Countable ∧
      (∀ z∈U,0<z.2 ∧ z.2<1/((N:ℝ)+1) ∧
        ((N:ℝ≥0∞)+1)*ENNReal.ofReal (z.2^s)<μ (ball z.1 z.2)) ∧
      U.PairwiseDisjoint (fun z=>ball z.1 z.2) ∧
      infiniteDensity μ s⊆⋃ z : U,ball z.val.1 (5*z.val.2) := by
  let A : Set (X×ℝ) := {z | z.1∈infiniteDensity μ s ∧
    0<z.2 ∧ z.2<1/((N:ℝ)+1) ∧
      ((N:ℝ≥0∞)+1)*ENNReal.ofReal (z.2^s)<μ (ball z.1 z.2)}
  obtain ⟨U,hUA,hdis,hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball
    A Prod.fst Prod.snd (1/((N:ℝ)+1)) (fun _ hz=>hz.2.2.1.le) 5 (by norm_num)
  have hcount : U.Countable := hdis.countable_of_nonempty_interior
    (fun z hz=>⟨z.1,by rw [isOpen_ball.interior_eq]; exact mem_ball_self (hUA hz).2.1⟩)
  refine ⟨U,hcount,(fun z hz=>(hUA hz).2),hdis,?_⟩
  intro x hx
  obtain ⟨r,hr,hr',hm⟩ := infiniteDensity_witness μ hx N
  obtain ⟨z,hz,hsub⟩ := hcov (x,r) ⟨hx,hr,hr',hm⟩
  exact mem_iUnion.mpr ⟨⟨z,hz⟩,hsub (mem_ball_self hr)⟩

theorem enlarged_ball_ediam_le {x : X} {r : ℝ} (hr : 0≤r) :
    ediam (ball x (5*r))≤ENNReal.ofReal (10*r) := by
  rw [←Metric.eball_ofReal]
  exact (Metric.ediam_eball_le (x:=x)).trans_eq (by
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal 2 by norm_num,←ENNReal.ofReal_mul (by norm_num)]
    congr 1;ring)

/-- Real metric Vitali estimate with exact Hausdorff measure, using
arbitrarily thin enlargements and increasing mass threshold. -/
theorem infiniteDensity_hausdorff_zero {s : ℝ} (hs : 0<s) :
    μH[s] (infiniteDensity μ s)=0 := by
  choose U hCount hmass hdis hcover using exists_badDensity_cover μ s
  letI (N : ℕ) : Countable (U N) := (hCount N).to_subtype
  let B (N : ℕ) (z : U N) := ball z.val.1 (5*z.val.2)
  let δ (N : ℕ) : ℝ≥0∞ := ENNReal.ofReal (10/((N:ℝ)+1))
  let c : ℝ≥0∞ := ENNReal.ofReal ((10:ℝ)^s)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hh : Tendsto (fun N : ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa [δ,div_eq_mul_inv,Function.comp_def] using ENNReal.tendsto_ofReal (hh.const_mul (10:ℝ))
  have hsmall : ∀ N (z : U N),ediam (B N z)≤δ N := by
    intro N z
    have hh := hmass N z.val z.property
    exact (enlarged_ball_ediam_le hh.1.le).trans
      (ENNReal.ofReal_le_ofReal (by
        calc
          10*z.val.2 ≤ 10*(1/((N:ℝ)+1)) := mul_le_mul_of_nonneg_left hh.2.1.le (by norm_num)
          _ = 10/((N:ℝ)+1) := by ring))
  have hhaus := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (ι:=fun N=>U N) s (infiniteDensity μ s)
    δ hδ B (Eventually.of_forall hsmall) (Eventually.of_forall hcover)
  have hbound (N : ℕ) :
      (∑' z : U N,ediam (B N z)^s)≤(c*((N:ℝ≥0∞)+1)⁻¹)*μ univ := by
    have hN0 : (N:ℝ≥0∞)+1≠0 := by positivity
    have hNtop : (N:ℝ≥0∞)+1≠∞ := by finiteness
    have hterm (z : U N) : ediam (B N z)^s≤
        (c*((N:ℝ≥0∞)+1)⁻¹)*μ (ball z.val.1 z.val.2) := by
      have hm := hmass N z.val z.property
      calc
        _ ≤ (ENNReal.ofReal (10*z.val.2))^s :=
          ENNReal.rpow_le_rpow (enlarged_ball_ediam_le hm.1.le) hs.le
        _ = c*ENNReal.ofReal (z.val.2^s) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤10) hm.1.le) hs.le,
            Real.mul_rpow (by norm_num) hm.1.le,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) s)]
        _ = (c*((N:ℝ≥0∞)+1)⁻¹)*(((N:ℝ≥0∞)+1)*ENNReal.ofReal (z.val.2^s)) := by
          rw [mul_assoc,←mul_assoc ((N:ℝ≥0∞)+1)⁻¹,
            ENNReal.inv_mul_cancel hN0 hNtop,one_mul]
        _ ≤ _ := mul_le_mul_right hm.2.2.le _
    have hd : Pairwise (Disjoint on (fun z : U N=>ball z.val.1 z.val.2)) := by
      intro z w hzw
      exact hdis N z.property w.property (fun he=>hzw (Subtype.ext he))
    have hsum : (∑' z : U N,μ (ball z.val.1 z.val.2))≤μ univ := by
      rw [←measure_iUnion hd (fun _=>measurableSet_ball)]
      exact measure_mono (subset_univ _)
    refine (ENNReal.tsum_le_tsum hterm).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hsum _
  have hT : Tendsto (fun N : ℕ=>(c*((N:ℝ≥0∞)+1)⁻¹)*μ univ) atTop (𝓝 0) := by
    have hi : Tendsto (fun N : ℕ=>((N:ℝ≥0∞)+1)⁻¹) atTop (𝓝 0) := by
      have hR : Tendsto (fun N : ℕ=>((N:ℝ)+1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
      have hEq (N : ℕ) : ENNReal.ofReal (((N:ℝ)+1)⁻¹)=((N:ℝ≥0∞)+1)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_add (by positivity) (by norm_num)]
        simp
      simpa only [hEq,ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hR
    have hc : c≠∞ := ENNReal.ofReal_ne_top
    have hμ : μ univ≠∞ := measure_ne_top _ _
    simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hi (Or.inr hc)) (Or.inr hμ)
  have hlim : Filter.liminf (fun N=>∑' z : U N,ediam (B N z)^s) atTop≤0 := by
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall hbound)
  exact le_antisymm (hhaus.trans hlim) zero_le

theorem infiniteDensity_dim_le {s : ℝ≥0} (hs : 0<s) :
    dimH (infiniteDensity μ (s:ℝ))≤(s:ℝ≥0∞) := by
  apply dimH_le_of_hausdorffMeasure_ne_top
  rw [infiniteDensity_hausdorff_zero μ (by exact_mod_cast hs)]
  exact ENNReal.zero_ne_top


/-- The rational-radius Borel description gives the original true
ball growth at every positive real radius below the cutoff. -/
theorem boundedDensity_real {s : ℝ} (hs : 0<s) {N : ℕ} {x : X}
    (hx : x∈boundedDensity μ s N) {r : ℝ} (hr : 0<r)
    (hrN : r<1/((N:ℝ)+1)) :
    μ (ball x r)≤((N:ℝ≥0∞)+1)*ENNReal.ofReal (r^s) := by
  let R : ℝ := 1/((N:ℝ)+1)
  have hex (k : ℕ) : ∃ q : ℚ,r<(q:ℝ) ∧ (q:ℝ)<min R (r+1/((k:ℝ)+1)) := by
    apply exists_rat_btwn
    exact lt_min hrN (lt_add_of_pos_right r (by positivity))
  choose q hq hq' using hex
  have hInv : Tendsto (fun k : ℕ=>((k:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hTop : Tendsto (fun k : ℕ=>r+1/((k:ℝ)+1)) atTop (𝓝 r) := by
    simpa [one_div] using (tendsto_const_nhds (x:=r)).add hInv
  have hqT : Tendsto (fun k=>(q k:ℝ)) atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hTop (fun k=>(hq k).le)
      (fun k=>((hq' k).trans_le (min_le_right _ _)).le)
  have hpT : Tendsto (fun k=>ENNReal.ofReal ((q k:ℝ)^s)) atTop (𝓝 (ENNReal.ofReal (r^s))) :=
    ENNReal.tendsto_ofReal ((Real.continuous_rpow_const hs.le).continuousAt.tendsto.comp hqT)
  have hT := ENNReal.Tendsto.const_mul hpT (Or.inr (by finiteness : (N:ℝ≥0∞)+1≠∞))
  apply ge_of_tendsto hT
  exact Eventually.of_forall fun k=>
    (measure_mono (ball_subset_ball (hq k).le)).trans
      (hx (q k) (hr.trans (hq k)) ((hq' k).trans_le (min_le_left _ _)))

/-- Actual upper dimension larger than s forces a positive compact
carrier inside the prescribed Borel V, with a genuine uniform ball
bound for the original measure. This is the geometric part of Lemma1. -/
theorem positive_compact_density_carrier
    [Measure.InnerRegularCompactLTTop μ]
    {V : Set X} (hV : MeasurableSet V) {s : ℝ≥0} (hs : 0<s)
    (hd : (s:ℝ≥0∞)<upperMeasureDim (μ.restrict V)) :
    ∃ (F : Set X) (N : ℕ),F⊆V ∧ IsCompact F ∧ 0<μ F ∧
      ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < 1/((N:ℝ)+1) →
        μ (ball x r)≤((N:ℝ≥0∞)+1)*ENNReal.ofReal (r^(s:ℝ)) := by
  have hdim := infiniteDensity_dim_le μ hs
  have hpos : μ ((⋃ N : ℕ,boundedDensity μ (s:ℝ) N)∩V)≠0 := by
    intro hz
    have hfull : (μ.restrict V) (infiniteDensity μ (s:ℝ))ᶜ=0 := by
      rw [infiniteDensity,compl_compl,Measure.restrict_apply
        (MeasurableSet.iUnion (boundedDensity_measurable μ _))]
      exact hz
    have hh := upperMeasureDim_le_carrier (μ.restrict V)
      (infiniteDensity_measurable μ _) hfull
    exact (not_le_of_gt hd) (hh.trans hdim)
  have hex : ∃ N : ℕ,μ (boundedDensity μ (s:ℝ) N∩V)≠0 := by
    by_contra! hn
    apply hpos
    rw [iUnion_inter]
    exact measure_iUnion_null hn
  obtain ⟨N,hN⟩ := hex
  let A := boundedDensity μ (s:ℝ) N∩V
  have hA : MeasurableSet A := (boundedDensity_measurable μ _ _).inter hV
  obtain ⟨F,hF,hcompact,hμF⟩ :=
    hA.exists_lt_isCompact_of_ne_top (measure_ne_top μ A) (zero_lt_iff.mpr hN)
  refine ⟨F,N,hF.trans inter_subset_right,hcompact,hμF,?_⟩
  intro x hx r hr hrN
  exact boundedDensity_real μ (show 0<(s:ℝ) by exact_mod_cast hs)
    (hF hx).1 hr hrN

end Density
end Caloric.Actual
