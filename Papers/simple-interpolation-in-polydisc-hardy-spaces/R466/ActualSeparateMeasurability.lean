import R466.ActualHarmonicPolydisc
namespace R466
open MeasureTheory Set Metric Filter TopologicalSpace
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Separate continuity on a finite product of a separable metric space. -/
def SeparateContinuous {X E:Type*} [TopologicalSpace X] [TopologicalSpace E] {d:ℕ}
    (f:(Fin d→X)→E):Prop:=∀ z j,Continuous (fun t:X=>f (Function.update z j t))

def nearDenseIndex (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] (n:ℕ) (x:X):ℕ:=
  Nat.find ((denseRange_denseSeq X).exists_dist_lt x (show 0<(1:ℝ)/(n+1) by positivity))

theorem nearDenseIndex_dist (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] (n:ℕ) (x:X):
    dist x (denseSeq X (nearDenseIndex X n x))<1/((n:ℝ)+1):=
  Nat.find_spec ((denseRange_denseSeq X).exists_dist_lt x (show 0<(1:ℝ)/(n+1) by positivity))

theorem nearDenseIndex_measurable (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] (n:ℕ):Measurable (nearDenseIndex X n):=by
  apply measurable_to_countable
  intro x
  let m:=nearDenseIndex X n x
  have he:(nearDenseIndex X n) ⁻¹' {nearDenseIndex X n x}=
      {y:X|dist y (denseSeq X m)<1/((n:ℝ)+1)}∩
        ⋂ k:Fin m,{y:X|¬dist y (denseSeq X k.val)<1/((n:ℝ)+1)}:=by
    ext y
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_setOf_eq,mem_iInter]
    change nearDenseIndex X n y=m ↔ _
    unfold nearDenseIndex
    rw [Nat.find_eq_iff]
    exact and_congr_right (fun _=>⟨fun h k=>h k.val k.isLt,fun h k hk=>h ⟨k,hk⟩⟩)
  rw [he]
  exact (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.inter
    (MeasurableSet.iInter (fun k=>(isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet.compl))

theorem nearDenseIndex_tendsto (X:Type*) [MetricSpace X] [SeparableSpace X] [Nonempty X] (x:X):
    Tendsto (fun n:ℕ=>denseSeq X (nearDenseIndex X n x)) atTop (nhds x):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _=>dist_nonneg) (fun n=>?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact (nearDenseIndex_dist X n x).le

/-- True measurable limit of countably-valued first-coordinate approximations,
inductively. This avoids relying on an imported separate-continuity theorem. -/
theorem separateContinuous_measurable {X E:Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {d:ℕ} (f:(Fin d→X)→E) (hf:SeparateContinuous f):Measurable f:=by
  induction d with
  | zero=>
    obtain ⟨a⟩:=‹Nonempty X›
    convert (measurable_const (a:=f (fun _=>a))) using 1
    funext z
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih=>
    have hTail:Measurable (fun w:Fin (n+1)→X=>Fin.tail w):=measurable_pi_iff.mpr (fun j=>measurable_pi_apply j.succ)
    have hSlice:∀ a:X,Measurable (fun y:Fin n→X=>f (Fin.cons a y)):=by
      intro a
      apply ih
      intro z j
      have H:=hf (Fin.cons a z) j.succ
      simpa only [Fin.cons_update] using H
    let g:ℕ→(Fin (n+1)→X)→E:=fun m w=>f (Fin.cons (denseSeq X (nearDenseIndex X m (w 0))) (Fin.tail w))
    have hg:∀ m,Measurable (g m):=by
      intro m A hA
      have hq:Measurable (fun w:Fin (n+1)→X=>nearDenseIndex X m (w 0)):=
        (nearDenseIndex_measurable X m).comp (measurable_pi_apply 0)
      have he:(g m) ⁻¹' A=⋃ k:ℕ,({w|nearDenseIndex X m (w 0)=k}∩
          {w|f (Fin.cons (denseSeq X k) (Fin.tail w))∈A}):=by
        ext w
        simp only [g,mem_preimage,mem_iUnion,mem_inter_iff,mem_setOf_eq]
        exact ⟨fun H=>⟨_,rfl,H⟩,fun ⟨k,hk,H⟩=>by rwa [hk]⟩
      rw [he]
      exact MeasurableSet.iUnion (fun k=>(hq (measurableSet_singleton k)).inter (((hSlice _).comp hTail) hA))
    apply measurable_of_tendsto_metrizable hg
    apply tendsto_pi_nhds.mpr
    intro w
    have Hhead:Continuous (fun a:X=>f (Fin.cons a (Fin.tail w))) :=by
      have HH:=hf w 0
      have he:∀ a:X,Function.update w 0 a=Fin.cons a (Fin.tail w):=by
        intro a
        funext j
        cases j using Fin.cases <;> simp [Function.update_of_ne,Fin.succ_ne_zero,Fin.tail]
      simpa only [he] using HH
    have H:=Hhead.continuousAt.tendsto.comp (nearDenseIndex_tendsto X (w 0))
    simpa only [Function.comp_apply,Fin.cons_self_tail,g] using H

/-- Separate harmonicity with the coordinatewise usual local mean-value
definition, requiring continuity only on each coordinate disk. -/
def SeparateDiskHarmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ):Prop:=
  ∀ z∈polydisc d 1,∀ j,
    ContinuousOn (fun w=>f (Function.update z j w)) (ball 0 1)∧
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).re)∧
    DiskMeanValue 1 (fun w=>(f (Function.update z j w)).im)

theorem separate_harmonic_radial_measurable {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (R:HardyRadius):Measurable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)):=by
  apply separateContinuous_measurable
  intro ξ j
  have H:∀ a:Torus1,radialPoint R.val (Function.update ξ j a)=
      Function.update (radialPoint R.val ξ) j ((↑R.val:ℂ)*circlePoint a):=by
    intro a
    funext k
    by_cases hk:k=j
    · subst k
      simp [radialPoint]
    · simp [radialPoint,Function.update_of_ne hk]
  simp only [H]
  exact (hf (radialPoint R.val ξ) (radialPoint_mem _ R.2.1.le R.2.2 _) j).1.comp_continuous
    (continuous_const.mul circlePoint_continuous) (fun a=>by
      rw [mem_ball,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos R.2.1]
      exact R.2.2)
end
end R466
