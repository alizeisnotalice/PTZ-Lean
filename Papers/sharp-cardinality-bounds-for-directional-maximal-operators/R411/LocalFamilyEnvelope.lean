import R411.ChartHilbertReceiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

def levelRealSquareEnvelope {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualRealL2 n) (x : DVec n) : ℝ := Real.sqrt (∑ i : I,‖g i x‖^2)

lemma levelRealSquareEnvelope_nonneg {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) (x : DVec n) :
    0≤levelRealSquareEnvelope g x := Real.sqrt_nonneg _

lemma levelRealSquareEnvelope_memLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) :
    MemLp (levelRealSquareEnvelope g) 2 volume := by
  have hM : Measurable (levelRealSquareEnvelope g) :=
    Real.continuous_sqrt.measurable.comp (Finset.univ.measurable_sum (fun i _=>(Lp.stronglyMeasurable (g i)).measurable.norm.pow_const 2))
  rw [memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable]
  have H : (fun x=>‖levelRealSquareEnvelope g x‖^2)=fun x=>∑ i : I,‖g i x‖^2 := by
    funext x
    rw [Real.norm_eq_abs,sq_abs,levelRealSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  rw [H]
  exact integrable_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))

def levelRealSquareEnvelopeLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) : ActualRealL2 n :=
  (levelRealSquareEnvelope_memLp g).toLp (levelRealSquareEnvelope g)

lemma levelRealSquareEnvelopeLp_ae {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) :
    (levelRealSquareEnvelopeLp g : DVec n→ℝ)=ᵐ[volume]levelRealSquareEnvelope g :=
  (levelRealSquareEnvelope_memLp g).coeFn_toLp

lemma levelRealSquareEnvelopeLp_norm_sq {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualRealL2 n) :
    ‖levelRealSquareEnvelopeLp g‖^2=∑ i : I,‖g i‖^2 := by
  rw [actualRealL2_norm_sq_integral]
  calc
    _ = ∫ x : DVec n,∑ i : I,‖g i x‖^2 := by
      apply integral_congr_ae
      filter_upwards [levelRealSquareEnvelopeLp_ae g] with x hx
      rw [hx,Real.norm_eq_abs,sq_abs,levelRealSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    _ = _ := by
      rw [integral_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))]
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualRealL2_norm_sq_integral (g i)).symm

lemma levelRealSquareEnvelope_majorizes {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualRealL2 n) (i : I) (x : DVec n) : ‖g i x‖≤levelRealSquareEnvelope g x := by
  unfold levelRealSquareEnvelope
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun j=>‖g j x‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i))

/-- All loc families on all edges are controlled by actual L² real
majorants. The label/parameter set is countable, so one AE event suffices
for the entire family. The common parameter is kept in the exact path sum. -/
theorem actual_local_family_level_bound {n : ℕ} {Q : Type*} [Countable Q]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ)
    (T : Q→ActualL2 n) (loc : Q→ℕ→ActualL2 n)
    (g : ∀ j,I j→ActualRealL2 n) (pick : Q→∀ j,I j)
    (hpath : ∀ q,T q=∑ j∈Finset.range D,loc q j)
    (hdom : ∀ q j,∀ᵐ x : DVec n ∂volume,‖loc q j x‖≤g j (pick q j) x)
    (B : ℕ→ℝ) (hB : ∀ j,0≤B j)
    (hE : ∀ j<D, (∑ i : I j,‖g j i‖^2)≤(B j)^2) :
    (∫⁻ x : DVec n,(⨆ q : Q,‖T q x‖ₑ)^2)≤ENNReal.ofReal ((∑ j∈Finset.range D,B j)^2) := by
  let F (j : ℕ) := levelRealSquareEnvelopeLp (g j)
  let A : ActualRealL2 n := ∑ j∈Finset.range D,F j
  have h1 (j : ℕ) (hj : j<D) : ‖F j‖≤B j := by
    have H := hE j hj
    rw [← levelRealSquareEnvelopeLp_norm_sq] at H
    have H' := hB j
    nlinarith [norm_nonneg (F j)]
  have h2 : ‖A‖≤∑ j∈Finset.range D,B j :=
    (norm_sum_le (Finset.range D) F).trans (Finset.sum_le_sum (fun j hj=>h1 j (Finset.mem_range.mp hj)))
  have ha : ∀ᵐ x : DVec n ∂volume, A x=∑ j∈Finset.range D,levelRealSquareEnvelope (g j) x := by
    filter_upwards [Lp_finset_sum_apply_ae (Finset.range D) F,ae_all_iff.mpr (fun j=>levelRealSquareEnvelopeLp_ae (g j))] with x hx hy
    change A x=∑ j∈Finset.range D,F j x at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j hj
    exact hy j
  have hT : ∀ᵐ x : DVec n ∂volume, ∀ q, T q x=∑ j∈Finset.range D,loc q j x := by
    apply ae_all_iff.mpr
    intro q
    rw [hpath q]
    exact Lp_finset_sum_apply_ae (Finset.range D) (loc q)
  have hM : ∀ᵐ x : DVec n ∂volume, ∀ q j,‖loc q j x‖≤g j (pick q j) x :=
    ae_all_iff.mpr (fun q=>ae_all_iff.mpr (hdom q))
  have hpoint : ∀ᵐ x : DVec n ∂volume, (⨆ q : Q,‖T q x‖ₑ)≤‖A x‖ₑ := by
    filter_upwards [ha,hT,hM] with x hx ht hm
    apply iSup_le
    intro q
    have H : ‖T q x‖≤‖A x‖ := by
      rw [ht q,hx,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun j _=>levelRealSquareEnvelope_nonneg (g j) x))]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>(hm q j).trans
        ((le_abs_self _).trans (levelRealSquareEnvelope_majorizes (g j) (pick q j) x))))
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal H
  have hA : (∫⁻ x : DVec n,‖A x‖ₑ^2)=ENNReal.ofReal (‖A‖^2) := by
    rw [Lp.norm_def,← ENNReal.toReal_pow,ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top A))]
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num [ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
    norm_num
  calc
    _ ≤ ∫⁻ x : DVec n,‖A x‖ₑ^2 := lintegral_mono_ae (hpoint.mono (fun x hx=>by gcongr))
    _ = _ := hA
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by gcongr)

end
end R411
