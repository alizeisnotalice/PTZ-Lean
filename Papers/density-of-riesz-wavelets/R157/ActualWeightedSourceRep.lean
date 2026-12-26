import R157.ActualMainAndWeighted
import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {d:ℕ}
lemma locally_integrable_weight_density (w:X (d+1)→ℝ)(hw:∀x,0≤w x)
    (hL:LocallyIntegrable w volume):
    ∀K:Set (X (d+1)),IsCompact K→(volume.withDensity (fun x=>ENNReal.ofReal (w x))) K<⊤:=by
  intro K hK
  rw [withDensity_apply _ hK.measurableSet]
  have H:HasFiniteIntegral w (volume.restrict K):=(hL.integrableOn_isCompact hK).hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at H
  have hEq:(fun x=>ENNReal.ofReal ‖w x‖)=fun x=>ENNReal.ofReal (w x):=by
    funext x;rw [Real.norm_of_nonneg (hw x)]
  rw [hEq] at H
  exact H

lemma source_weighted_integral_memLp {f:X (d+1)→ℂ}(hf:Measurable f)
    (w:X (d+1)→ℝ)(hw:Measurable w)(hwn:∀x,0≤w x){p:ℝ}(hp:0<p)
    (hI:Integrable (fun x=>w x*‖f x‖^p) volume):
    MemLp f (ENNReal.ofReal p) (volume.withDensity (fun x=>ENNReal.ofReal (w x))) :=by
  let μ:=volume.withDensity (fun x=>ENNReal.ofReal (w x))
  have hp0:(ENNReal.ofReal p)≠0:=(ENNReal.ofReal_pos.mpr hp).ne'
  rw [←integrable_norm_rpow_iff hf.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  apply (integrable_withDensity_iff_integrable_smul' (ENNReal.continuous_ofReal.measurable.comp hw)
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).2
  have hEq:(fun x=>((ENNReal.ofReal (w x)).toReal:ℝ)•(‖f x‖^p))=
      (fun x=>w x*‖f x‖^p):=by
    funext x;rw [ENNReal.toReal_ofReal (hwn x),smul_eq_mul]
  change Integrable (fun x=>(ENNReal.ofReal (w x)).toReal•(‖f x‖^p)) volume
  rw [hEq]
  exact hI

/-- The literal usual nonnegative locally-integrable real weights and
finite weighted integral hypothesis of Theorem 4.2. The conclusion uses
the exact Lᵖ seminorm (which is the standard weighted norm). -/
theorem actual_source_weighted_real_weights {ι:Type*}[Countable ι]
    (A M:Aut (d+1))(hA:Expansive A)(f:X (d+1)→ℂ)(hf:Measurable f)
    (p:ι→ℝ)(w:ι→X (d+1)→ℝ)(hp:∀i,1≤p i)
    (hw:∀i,Measurable (w i))(hwn:∀i x,0≤w i x)
    (hW:∀i,LocallyIntegrable (w i) volume)
    (hI:∀i,Integrable (fun x=>w i x*‖f x‖^(p i)) volume):
    ∃g:ℕ→FreqL2 (d+1),
      (∀n,SourceLatticeRieszWavelet A M (g n)∧CompactFourierAnnulus (actualFourier _ (g n)))∧
      (∀i,Tendsto (fun n=>eLpNorm (fun x=>actualFourier _ (g n) x-f x) (ENNReal.ofReal (p i))
        (volume.withDensity (fun x=>ENNReal.ofReal (w i x)))) atTop (𝓝 0))∧
      (ConjugateSymmetric f→∀n,realLp (g n)):=by
  exact actual_source_weighted_countable A M hA f hf p (fun i x=>ENNReal.ofReal (w i x)) hp
    (fun i=>locally_integrable_weight_density (w i) (hwn i) (hW i))
    (fun i=>source_weighted_integral_memLp hf (w i) (hw i) (hwn i) (zero_lt_one.trans_le (hp i)) (hI i))
end
end R157
