import R411.ActualLevelReceiver
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

abbrev ActualRealL2 (n : ℕ) := Lp ℝ 2 (volume:Measure (DVec n))

lemma Lp_finset_sum_apply_ae {n : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    (S : Finset ι) (g : ι→Lp E 2 (volume:Measure (DVec n))) :
    (⇑(∑ i ∈ S,g i) : DVec n→E)=ᵐ[volume] fun x=>∑ i ∈ S,g i x := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 volume
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (g i) (∑ j∈S,g j),ih] with x h1 h2
    rw [h1,Pi.add_apply,h2,Finset.sum_insert hi]

lemma actualRealL2_norm_sq_integral {n : ℕ} (u : ActualRealL2 n) :
    ‖u‖^2=∫ x,‖u x‖^2 := by
  have H := real_inner_self_eq_norm_sq u
  rw [L2.inner_def] at H
  simp_rw [real_inner_self_eq_norm_sq] at H
  exact H.symm

def levelSquareEnvelope {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualL2 n) (x : DVec n) : ℝ := Real.sqrt (∑ i : I,‖g i x‖^2)

lemma levelSquareEnvelope_nonneg {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) (x : DVec n) :
    0≤levelSquareEnvelope g x := Real.sqrt_nonneg _

lemma levelSquareEnvelope_memLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) :
    MemLp (levelSquareEnvelope g) 2 volume := by
  have hM : Measurable (levelSquareEnvelope g) :=
    Real.continuous_sqrt.measurable.comp (Finset.univ.measurable_sum (fun i _=>(Lp.stronglyMeasurable (g i)).measurable.norm.pow_const 2))
  rw [memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable]
  have H : (fun x=>‖levelSquareEnvelope g x‖^2)=fun x=>∑ i : I,‖g i x‖^2 := by
    funext x
    rw [Real.norm_eq_abs,sq_abs,levelSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  rw [H]
  exact integrable_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))

def levelSquareEnvelopeLp {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) : ActualRealL2 n :=
  (levelSquareEnvelope_memLp g).toLp (levelSquareEnvelope g)

lemma levelSquareEnvelopeLp_ae {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) :
    (levelSquareEnvelopeLp g : DVec n→ℝ)=ᵐ[volume]levelSquareEnvelope g :=
  (levelSquareEnvelope_memLp g).coeFn_toLp

lemma levelSquareEnvelopeLp_norm_sq {n : ℕ} {I : Type*} [Fintype I] (g : I→ActualL2 n) :
    ‖levelSquareEnvelopeLp g‖^2=∑ i : I,‖g i‖^2 := by
  rw [actualRealL2_norm_sq_integral]
  calc
    _ = ∫ x : DVec n,∑ i : I,‖g i x‖^2 := by
      apply integral_congr_ae
      filter_upwards [levelSquareEnvelopeLp_ae g] with x hx
      rw [hx,Real.norm_eq_abs,sq_abs,levelSquareEnvelope,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    _ = _ := by
      rw [integral_finset_sum _ (fun i _=>(memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i)))]
      apply Finset.sum_congr rfl
      intro i hi
      exact (actualL2_norm_sq_integral (g i)).symm

lemma levelSquareEnvelope_majorizes {n : ℕ} {I : Type*} [Fintype I]
    (g : I→ActualL2 n) (i : I) (x : DVec n) : ‖g i x‖≤levelSquareEnvelope g x := by
  unfold levelSquareEnvelope
  exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (f:=fun j=>‖g j x‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i))

/-- A genuine L² maximal-family envelope: majorize every actual path by
the sum of per-level square envelopes, integrate using the L² triangle
inequality, not pointwise scalar norm assumptions. -/
theorem actual_level_max_bound {n : ℕ} {V : Type*} [Fintype V]
    {I : ℕ→Type*} [∀ j,Fintype (I j)] (D : ℕ)
    (T : V→ActualL2 n) (g : ∀ j,I j→ActualL2 n)
    (pick : V→∀ j,I j)
    (hpath : ∀ v,T v=∑ j∈Finset.range D,g j (pick v j))
    (B : ℕ→ℝ) (hB : ∀ j,0≤B j)
    (hE : ∀ j<D, (∑ i : I j,‖g j i‖^2)≤(B j)^2) :
    (∫⁻ x : DVec n,(⨆ v : V,‖T v x‖ₑ)^2)≤ENNReal.ofReal ((∑ j∈Finset.range D,B j)^2) := by
  let F (j : ℕ) := levelSquareEnvelopeLp (g j)
  let A : ActualRealL2 n := ∑ j∈Finset.range D,F j
  have h1 (j : ℕ) (hj : j<D) : ‖F j‖≤B j := by
    have H := hE j hj
    rw [← levelSquareEnvelopeLp_norm_sq] at H
    have H' := hB j
    nlinarith [norm_nonneg (F j)]
  have h2 : ‖A‖≤∑ j∈Finset.range D,B j :=
    (norm_sum_le (Finset.range D) F).trans (Finset.sum_le_sum (fun j hj=>h1 j (Finset.mem_range.mp hj)))
  have ha : ∀ᵐ x : DVec n ∂volume, A x=∑ j∈Finset.range D,levelSquareEnvelope (g j) x := by
    filter_upwards [Lp_finset_sum_apply_ae (Finset.range D) F,ae_all_iff.mpr (fun j=>levelSquareEnvelopeLp_ae (g j))] with x hx hy
    change A x=∑ j∈Finset.range D,F j x at hx
    rw [hx]
    apply Finset.sum_congr rfl
    intro j hj
    exact hy j
  have hT : ∀ᵐ x : DVec n ∂volume, ∀ v, T v x=∑ j∈Finset.range D,g j (pick v j) x := by
    apply ae_all_iff.mpr
    intro v
    rw [hpath v]
    exact Lp_finset_sum_apply_ae (Finset.range D) (fun j=>g j (pick v j))
  have hpoint : ∀ᵐ x : DVec n ∂volume, (⨆ v : V,‖T v x‖ₑ)≤‖A x‖ₑ := by
    filter_upwards [ha,hT] with x hx ht
    apply iSup_le
    intro v
    have H : ‖T v x‖≤‖A x‖ := by
      rw [ht v,hx,Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun j _=>levelSquareEnvelope_nonneg (g j) x))]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _=>levelSquareEnvelope_majorizes (g j) (pick v j) x))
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
