import R136.BVFiniteSmoothedNet
import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 250000

lemma l1_dist_integral {d:ℕ} {μ:Measure (BVSpace d)} {f g:BVSpace d→ℝ}
    (hf:Integrable f μ) (hg:Integrable g μ):
    dist (hf.toL1 f) (hg.toL1 g)=∫ x,‖f x-g x‖ ∂μ :=by
  apply (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (integral_nonneg fun _=>norm_nonneg _)).mp
  rw [←edist_dist,Integrable.edist_toL1_toL1]
  change (∫⁻ x,edist (f x) (g x) ∂μ)=ENNReal.ofReal (∫ x,‖(f-g) x‖ ∂μ)
  rw [ofReal_integral_norm_eq_lintegral_enorm (hf.sub hg)]
  simp only [edist_eq_enorm_sub,Pi.sub_apply]

/-- Genuine local BV compactness on strictly inner balls. The gradients are
actual global certificates, but the uniform variation/L¹ bounds are local.
The limit is an actual integrable function on the inner ball. -/
theorem bv_local_compactness {d:ℕ} (us:ℕ→BVSpace d→ℝ)
    (hu:∀ j,LocallyIntegrable (us j) volume) (G:∀ j,PolarGradient univ (us j))
    (c:BVSpace d) {r s R M N:ℝ} (hrs:r< s) (hsR:s ≤ R) (hM:0 ≤ M) (hN:0 ≤ N)
    (hL1:∀ j,(∫ y in ball c s,‖us j y‖) ≤ M)
    (hVar:∀ j,(G j).mass (ball c R) ≤ ENNReal.ofReal N):
    ∃ (u:BVSpace d→ℝ) (ι:ℕ→ℕ), StrictMono ι ∧ IntegrableOn u (ball c r) volume ∧
      Tendsto (fun j=>∫ x in ball c r,‖us (ι j) x-u x‖) atTop (𝓝 0) :=by
  let μ:=volume.restrict (ball c r)
  let hI:∀ j,Integrable (us j) μ:=fun j=>localIntegrable_ball (hu j) c r
  let F:ℕ→(BVSpace d→₁[μ]ℝ):=fun j=>(hI j).toL1 (us j)
  have hTot:TotallyBounded (range F):=by
    apply Metric.totallyBounded_iff.mpr
    intro ε hε
    let V:ℝ:=(volume (ball c r)).toReal
    have hV:0 ≤ V:=ENNReal.toReal_nonneg
    have hVt:volume (ball c r)≠⊤:=measure_ball_lt_top.ne
    let η:=ε/(4*(V+1))
    have hη:0<η:=by dsimp [η];positivity
    have hε4:0< ε/4:=by positivity
    have hδ:0< min (s-r) (ε/(4*(N+1))):=lt_min (by linarith) (by positivity)
    obtain ⟨n,hn⟩:=((shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)).exists
    have hn1:r+(shrinkingBump d n).rOut< s:=by linarith [show (shrinkingBump d n).rOut< s-r from hn.trans_le (min_le_left _ _)]
    have hn2:(shrinkingBump d n).rOut*N< ε/4:=by
      have H: (shrinkingBump d n).rOut< ε/(4*(N+1)):=hn.trans_le (min_le_right _ _)
      have H':(shrinkingBump d n).rOut*(4*(N+1))< ε:=(lt_div_iff₀ (by positivity:0<4*(N+1))).mp H
      nlinarith [(shrinkingBump d n).rOut_pos]
    have hApprox(j:ℕ):(∫ x in ball c r,‖mollification (us j) n x-us j x‖)< ε/4:=by
      have hI':Integrable (fun x=>mollification (us j) n x-us j x) μ:=
        (localIntegrable_ball (mollification_contDiff (hu j) n).continuous.locallyIntegrable c r).sub (hI j)
      apply (ENNReal.ofReal_lt_ofReal_iff hε4).mp
      rw [ofReal_integral_norm_eq_lintegral_enorm hI']
      simp only [←ofReal_norm_eq_enorm,Real.norm_eq_abs]
      refine (bv_mollification_local_error (hu j) (G j) n c (hn1.trans_le hsR)).trans_lt ?_
      exact ((mul_le_mul_left' (hVar j) _).trans_eq (by rw [←ENNReal.ofReal_mul (shrinkingBump d n).rOut_pos.le])).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff hε4).mpr hn2)
    obtain ⟨J,hJ,hJnet⟩:=molllification_finite_net us hu c n hn1 hM hL1 hη
    refine ⟨F '' J,hJ.image F,?_⟩
    rintro _ ⟨j,rfl⟩
    obtain ⟨k,hk,hjk⟩:=hJnet j
    refine mem_iUnion₂.mpr ⟨F k,⟨k,hk,rfl⟩,?_⟩
    rw [mem_ball]
    change dist ((hI j).toL1 (us j)) ((hI k).toL1 (us k))< ε
    rw [l1_dist_integral]
    have hjI:Integrable (mollification (us j) n) μ:=
      localIntegrable_ball (mollification_contDiff (hu j) n).continuous.locallyIntegrable c r
    have hkI:Integrable (mollification (us k) n) μ:=
      localIntegrable_ball (mollification_contDiff (hu k) n).continuous.locallyIntegrable c r
    have hmid: (∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ)  ≤  η*V:=by
      have H:∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ  ≤  ∫ _x,η ∂μ:=by
        letI:IsFiniteMeasure μ:=⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r))⟩
        apply integral_mono_ae (hjI.sub hkI).norm (integrable_const _)
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=c) (ε:=r))] with x hx
        exact hjk x (ball_subset_closedBall hx)
      simpa [integral_const,μ,V,Measure.real_def,mul_comm] using H
    have hjError:Integrable (fun x=>‖us j x-mollification (us j) n x‖) μ:=(hI j).sub hjI |>.norm
    have hkError:Integrable (fun x=>‖mollification (us k) n x-us k x‖) μ:=hkI.sub (hI k) |>.norm
    have hintegral:(∫ x,‖us j x-us k x‖ ∂μ)  ≤ 
        (∫ x,‖us j x-mollification (us j) n x‖ ∂μ)+(∫ x,‖mollification (us j) n x-mollification (us k) n x‖ ∂μ)+
        (∫ x,‖mollification (us k) n x-us k x‖ ∂μ) :=by
      have hmidI:Integrable (fun x=>‖mollification (us j) n x-mollification (us k) n x‖) μ:=(hjI.sub hkI).norm
      rw [←integral_add hjError hmidI]
      change (∫ x,‖us j x-us k x‖ ∂μ) ≤ (∫ x,((fun x=>‖us j x-mollification (us j) n x‖)+(fun x=>‖mollification (us j) n x-mollification (us k) n x‖)) x ∂μ)+(∫ x,‖mollification (us k) n x-us k x‖ ∂μ)
      rw [←integral_add (hjError.add hmidI) hkError]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) ((hjError.add (hjI.sub hkI).norm).add hkError)
      apply Eventually.of_forall
      intro x
      change ‖us j x-us k x‖ ≤ ‖us j x-mollification (us j) n x‖+‖mollification (us j) n x-mollification (us k) n x‖+‖mollification (us k) n x-us k x‖
      exact (norm_sub_le_norm_sub_add_norm_sub _ (mollification (us k) n x) _).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ (mollification (us j) n x) _) _)
    have h1:(∫ x,‖us j x-mollification (us j) n x‖ ∂μ)< ε/4:=by simpa [μ,norm_sub_rev] using hApprox j
    have h2:(∫ x,‖mollification (us k) n x-us k x‖ ∂μ)< ε/4:=hApprox k
    have hmid':η*V< ε/4:=by
      dsimp [η]
      rw [div_mul_eq_mul_div]
      apply (div_lt_iff₀ (by positivity:0<4*(V+1))).mpr
      nlinarith
    linarith
  have hCompact:IsCompact (closure (range F)):=isCompact_iff_totallyBounded_isComplete.mpr ⟨hTot.closure,isClosed_closure.isComplete⟩
  obtain ⟨f,hf,ι,hι,hconv⟩:=hCompact.tendsto_subseq (fun j=>subset_closure (mem_range_self j))
  let u:BVSpace d→ℝ:=f
  have hu':Integrable u μ:=L1.integrable_coeFn f
  refine ⟨u,ι,hι,hu',?_⟩
  have H:Tendsto (fun j=>dist (F (ι j)) f) atTop (𝓝 0):=by simpa using hconv.dist (tendsto_const_nhds (x:=f))
  have eq(j:ℕ):dist (F (ι j)) f=(∫ x in ball c r,‖us (ι j) x-u x‖):=by
    change dist ((hI (ι j)).toL1 (us (ι j))) f=_
    rw [←Integrable.toL1_coeFn f hu',l1_dist_integral]
  simp_rw [eq] at H
  exact H

end
end R136
