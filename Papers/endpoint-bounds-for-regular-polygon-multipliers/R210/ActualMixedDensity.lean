import R210.ActualLpCompletionTools
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology FourierTransform SchwartzMap
noncomputable section
local instance : Fact ((1:ℝ≥0∞)≤4):=⟨by norm_num⟩
set_option maxHeartbeats 2400000

theorem actualSchwartz_dense_four {n : ℕ} :
    DenseRange (fun f : 𝓢(R493.DVec n, ℂ) => f.toLp 4 volume) := by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨g,hgcs,hgdist,hgcont,hgmem⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (4:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  obtain ⟨R,hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : R493.DVec n)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport g ⊆ Metric.closedBall (0 : R493.DVec n) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : ContDiffBump (0 : R493.DVec n) := ⟨R',R'+1,hR',by linarith⟩
  let K := Metric.closedBall (0 : R493.DVec n) (R'+1)
  let C : ℝ≥0∞ := (volume K) ^ (1/4:ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((isCompact_closedBall (0 : R493.DVec n) (R'+1)).measure_ne_top)
  let η := ε/(4*(1+C.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h,hhsmooth,hhnear⟩ := (hgcs.uniformContinuous_of_continuous hgcont).exists_contDiff_dist_le hη
  let h' : R493.DInput n := fun x => φ x • h x
  have hh'smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h' := φ.contDiff.smul hhsmooth
  have hh'cs : HasCompactSupport h' := φ.hasCompactSupport.smul_right
  let S := R493.actualSchwartzOfCompact h' hh'smooth hh'cs
  have hS : (⇑S : R493.DInput n) = h' := rfl
  have hbound : ∀ x, ‖h' x-g x‖ ≤ ‖K.indicator (fun _ => η) x‖ := by
    intro x
    have hfix : φ x • g x = g x := by
      by_cases hx : x ∈ Metric.closedBall (0:R493.DVec n) R'
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · have hz : g x = 0 := Function.notMem_support.mp (fun hh => hx (hRsub (subset_tsupport _ hh)))
        simp [hz]
    have hhform : h' x-g x = φ x • (h x-g x) := by
      rw [smul_sub,hfix]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos hη,hhform,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
      have hdiff : ‖h x-g x‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hhnear x).le
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hdiff)
    · have hx' : R'+1 ≤ dist x 0 := by
        exact le_of_lt (lt_of_not_ge (fun h => hx h))
      have hφ : φ x = 0 := φ.zero_of_le_dist hx'
      rw [Set.indicator_of_notMem hx,hhform,hφ,zero_smul,norm_zero,norm_zero]
  have hclose : eLpNorm (h' - g) 4 volume ≤ ENNReal.ofReal (ε/4) := by
    calc eLpNorm (h'-g) 4 volume ≤ eLpNorm (K.indicator (fun _ => η)) 4 volume :=
        eLpNorm_mono hbound
      _ = ENNReal.ofReal η * C := by
        rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num)]
        simp [C,K,← ofReal_norm,Real.norm_eq_abs,abs_of_pos hη]
      _ ≤ ENNReal.ofReal (ε/4) := by
        rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hη.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [η]
        have hden : 0 < 4*(1+C.toReal) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hgLp : edist X (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [← Lp.toLp_coeFn X (Lp.memLp X), Lp.edist_toLp_toLp]
    exact hgdist
  have hSLp : edist (S.toLp 4 volume) (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [SchwartzMap.toLp, Lp.edist_toLp_toLp,hS]
    exact hclose
  refine ⟨S,?_⟩
  have hlt : edist X (S.toLp 4 volume) < ENNReal.ofReal ε := calc
    edist X (S.toLp 4 volume) ≤ edist X (hgmem.toLp g) + edist (hgmem.toLp g) (S.toLp 4 volume) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4) := add_le_add hgLp (by simpa [edist_comm] using hSLp)
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt



/-- Both L² and L⁴ approximation, measured on the whole physical plane,
by actual Schwartz functions. The compact cutoff is essential because
L⁴ convergence alone need not imply L² convergence on an infinite measure. -/
theorem actual_mixed_Schwartz_approx_compact {f:Plane→ℂ} (hf4:MemLp f 4 volume)
    (R:ℝ) (hR:0<R) (hs:∀ x,x∉closedBall (0:Plane) R→f x=0)
    (ε:ℝ) (hε:0<ε):
    ∃ S:𝓢(Plane,ℂ),eLpNorm (⇑S-f) 2 volume<ENNReal.ofReal ε∧eLpNorm (⇑S-f) 4 volume<ENNReal.ofReal ε:=by
  let φ:ContDiffBump (0:Plane):=⟨R,R+1,hR,by linarith⟩
  let K:=closedBall (0:Plane) (R+1)
  let V:ℝ≥0∞:=(volume K)^(1/4:ℝ)
  have hV:V≠⊤:=ENNReal.rpow_ne_top_of_nonneg (by norm_num) (isCompact_closedBall _ _).measure_ne_top
  let η:=ε/(1+V.toReal)
  have hη:0<η:=by unfold η;positivity
  let F4:=hf4.toLp f
  obtain ⟨S,hS⟩:=(Metric.denseRange_iff.mp (actualSchwartz_dense_four (n:=2))) F4 η hη
  have hS':eLpNorm (⇑S-f) 4 volume<ENNReal.ofReal η:=by
    have H:edist F4 (S.toLp 4 volume)<ENNReal.ofReal η:=by rwa [edist_dist,ENNReal.ofReal_lt_ofReal_iff hη]
    rw [SchwartzMap.toLp,Lp.edist_toLp_toLp] at H
    rwa [←eLpNorm_neg,neg_sub] at H
  let g:Plane→ℂ:=fun x=>φ x • S x
  have hgSmooth:ContDiff ℝ (↑(⊤:ℕ∞)) g:=φ.contDiff.smul S.smooth'
  have hgCS:HasCompactSupport g:=φ.hasCompactSupport.smul_right
  let A:=R493.actualSchwartzOfCompact g hgSmooth hgCS
  have hA:∀ x,‖A x-f x‖≤‖S x-f x‖:=by
    intro x
    have H:φ x•f x=f x:=by
      by_cases hx:x∈closedBall (0:Plane) R
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · simp [hs x hx]
    change ‖φ x•S x-f x‖≤_
    rw [show φ x•S x-f x=φ x•(S x-f x) by rw [smul_sub,H],norm_smul,Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
    exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans_eq (by rw [one_mul])
  have hA4: eLpNorm (⇑A-f) 4 volume<ENNReal.ofReal η:=(eLpNorm_mono hA).trans_lt hS'
  have hfK:K.indicator (⇑A-f)=(⇑A-f):=by
    funext x
    by_cases hx:x∈K
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      have Hφ:φ x=0:=φ.zero_of_le_dist (by exact le_of_not_gt (fun hh=>hx (mem_closedBall.mpr hh.le)))
      have Hf:=hs x (fun h=>hx (closedBall_subset_closedBall (by linarith) h))
      change 0=φ x•S x-f x
      simp [Hφ,Hf]
  have hF4:eLpNorm (⇑A-f) 4 volume=eLpNorm (⇑A-f) 4 (volume.restrict K):=by
    rw [←eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall,hfK]
  have hF2:eLpNorm (⇑A-f) 2 volume=eLpNorm (⇑A-f) 2 (volume.restrict K):=by
    rw [←eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall,hfK]
  have hD:eLpNorm (⇑A-f) 2 volume≤eLpNorm (⇑A-f) 4 volume*V:=by
    rw [hF4,hF2]
    have H:=eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=volume.restrict K) (show (2:ℝ≥0∞)≤4 by norm_num)
      ((A.continuous.measurable.aestronglyMeasurable.sub hf4.aestronglyMeasurable).mono_measure Measure.restrict_le_self)
    norm_num [Measure.restrict_apply_univ] at H
    exact H
  have hηε:η≤ε:=div_le_self hε.le (by linarith [ENNReal.toReal_nonneg (a:=V)])
  have hηV:ENNReal.ofReal η*V<ENNReal.ofReal ε:=by
    rw [←ENNReal.ofReal_toReal hV,←ENNReal.ofReal_mul hη.le,ENNReal.ofReal_lt_ofReal_iff hε]
    unfold η
    have hDen:0<1+V.toReal:=by positivity
    rw [div_mul_eq_mul_div,div_lt_iff₀ hDen]
    nlinarith
  exact ⟨A,(hD.trans (mul_le_mul_right' hA4.le V)).trans_lt hηV,hA4.trans_le (ENNReal.ofReal_le_ofReal hηε)⟩

theorem actual_mixed_Schwartz_approx {f:Plane→ℂ} (hf2:MemLp f 2 volume) (hf4:MemLp f 4 volume)
    (ε:ℝ) (hε:0<ε):
    ∃ S:𝓢(Plane,ℂ),eLpNorm (⇑S-f) 2 volume<ENNReal.ofReal ε∧eLpNorm (⇑S-f) 4 volume<ENNReal.ofReal ε:=by
  have hε2:0<ε/3:=by positivity
  have H2:=spatialTrunc_eLpNorm_tendsto (p:=2) (by norm_num) (show MemLp f (ENNReal.ofReal 2) volume from by simpa using hf2)
  have H4:=spatialTrunc_eLpNorm_tendsto (p:=4) (by norm_num) (show MemLp f (ENNReal.ofReal 4) volume from by simpa using hf4)
  norm_num at H2 H4
  have he2:∀ᶠ n in atTop,eLpNorm (spatialTrunc f n-f) 2 volume<ENNReal.ofReal (ε/3):=
    H2.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε2))
  have he4:∀ᶠ n in atTop,eLpNorm (spatialTrunc f n-f) 4 volume<ENNReal.ofReal (ε/3):=
    H4.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε2))
  obtain ⟨n,hh⟩:=((he2.and he4).and (eventually_ge_atTop (1:ℕ))).exists
  have hn2:=hh.1.1
  have hn4:=hh.1.2
  have hn:=hh.2
  let g:=spatialTrunc f n
  have hg2:=spatialTrunc_mem hf2 n
  have hg4:=spatialTrunc_mem hf4 n
  obtain ⟨S,hS2,hS4⟩:=actual_mixed_Schwartz_approx_compact hg4 n (by exact_mod_cast (by omega:0<n))
    (fun x hx=>indicator_of_notMem hx _) (ε/3) hε2
  refine ⟨S,?_⟩
  have he:⇑S-f=(⇑S-g)+(g-f):=by ext x;simp
  constructor
  · rw [he]
    have H:=eLpNorm_add_le (p:=2) (S.continuous.measurable.aestronglyMeasurable.sub hg2.aestronglyMeasurable)
      (hg2.aestronglyMeasurable.sub hf2.aestronglyMeasurable) (by norm_num)
    exact H.trans_lt ((add_le_add hS2.le hn2.le).trans_lt (by rw [←ENNReal.ofReal_add hε2.le hε2.le,ENNReal.ofReal_lt_ofReal_iff hε];linarith))
  · rw [he]
    have H:=eLpNorm_add_le (p:=4) (S.continuous.measurable.aestronglyMeasurable.sub hg4.aestronglyMeasurable)
      (hg4.aestronglyMeasurable.sub hf4.aestronglyMeasurable) (by norm_num)
    exact H.trans_lt ((add_le_add hS4.le hn4.le).trans_lt (by rw [←ENNReal.ofReal_add hε2.le hε2.le,ENNReal.ofReal_lt_ofReal_iff hε];linarith))

end
end R210.Actual
