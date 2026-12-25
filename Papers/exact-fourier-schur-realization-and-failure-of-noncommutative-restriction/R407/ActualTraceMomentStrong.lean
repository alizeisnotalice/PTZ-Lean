import R407.ActualStrongCFC
import R407.ActualFiniteAverageApprox
namespace R407
open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

def actualTraceMoment (p:ℝ)(T:OrbitOp (Γ:=Γ) D):ℝ≥0∞ :=
  localizedTraceWeight D hD (cfc (fun t:ℝ=>t^(p/2)) (star T*T))

/-- Actual trace power is lower semicontinuous under bounded strong-star
convergence, all p>0 and including infinite values. -/
theorem actualTraceMoment_le_iSup_strongStar {J:Type*}(l:Filter J)[l.NeBot]
    (A:J→OrbitOp (Γ:=Γ) D)(A0:OrbitOp (Γ:=Γ) D)
    {C p:ℝ}(hC:0≤C)(hp:0<p)(hA:∀ᶠ j in l,‖A j‖≤C)(hA0:‖A0‖≤C)
    (ha:∀v,Tendsto (fun j=>A j v) l (𝓝 (A0 v)))
    (hs:∀v,Tendsto (fun j=>star (A j) v) l (𝓝 (star A0 v))):
    actualTraceMoment D hD p A0≤⨆j,actualTraceMoment D hD p (A j) := by
  let B(j:J):=star (A j)*A j
  let B0:=star A0*A0
  have hstar:∀ᶠ j in l,‖star (A j)‖≤C:=hA.mono (fun j hj=>by rw [show ‖star (A j)‖=‖A j‖ from ContinuousLinearMap.adjoint.norm_map _];exact hj)
  have hb:∀v,Tendsto (fun j=>B j v) l (𝓝 (B0 v)):=actual_strong_mul l _ _ _ _ hC hstar hs ha
  have hB:∀ᶠ j in l,‖B j‖≤C^2:=hA.mono (fun j hj=>by
    unfold B
    calc
      _≤‖star (A j)‖*‖A j‖:=norm_mul_le _ _
      _≤C^2:=by rw [show ‖star (A j)‖=‖A j‖ from ContinuousLinearMap.adjoint.norm_map _,pow_two];exact mul_le_mul hj hj (norm_nonneg _) hC)
  have hB0:‖B0‖≤C^2:=by
    unfold B0
    calc
      _≤‖star A0‖*‖A0‖:=norm_mul_le _ _
      _≤C^2:=by rw [show ‖star A0‖=‖A0‖ from ContinuousLinearMap.adjoint.norm_map _,pow_two];exact mul_le_mul hA0 hA0 (norm_nonneg _) hC
  exact localizedTraceWeight_le_iSup_strong l D hD _ _
    (actual_strong_real_cfc l B B0 (C^2) (sq_nonneg _) hB hB0
      (fun j=>IsSelfAdjoint.star_mul_self _) (IsSelfAdjoint.star_mul_self _) hb
      (fun t:ℝ=>t^(p/2)) (Real.continuous_rpow_const (by positivity)))

lemma orbitFiniteP_norm_le (n:ℕ):‖orbitFiniteP (Γ:=Γ) D hD n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact actual_projection_norm _ (orbitFiniteP_proj (Γ:=Γ) D hD n).1 (orbitFiniteP_proj (Γ:=Γ) D hD n).2 v

lemma finiteCorner_strong (T:OrbitOp (Γ:=Γ) D)(v:orbitHilbert (Γ:=Γ) D):
    Tendsto (fun n:ℕ=>(orbitFiniteP (Γ:=Γ) D hD n*T*orbitFiniteP (Γ:=Γ) D hD n) v) atTop (𝓝 (T v)) := by
  let P(n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  have hP:∀ᶠ n in atTop,‖P n‖≤(1:ℝ):=Eventually.of_forall (orbitFiniteP_norm_le D hD)
  have hp:∀w,Tendsto (fun n=>P n w) atTop (𝓝 ((1:OrbitOp (Γ:=Γ) D) w)):=by
    intro w
    simpa only [ContinuousLinearMap.one_apply] using orbitFiniteP_strong D hD w
  have hnormT:∀ᶠ n:ℕ in atTop,‖T‖≤‖T‖:=Eventually.of_forall (fun _=>le_rfl)
  have ht:∀w,Tendsto (fun n:ℕ=>(T*P n) w) atTop (𝓝 ((T*1) w)):=
    actual_strong_mul atTop (fun _=>T) P T 1 (norm_nonneg T) hnormT (fun _=>tendsto_const_nhds) hp
  have hh:=actual_strong_mul atTop P (fun n=>T*P n) 1 (T*1) zero_le_one hP hp ht v
  simpa only [←mul_assoc,one_mul,mul_one,P] using hh

lemma finiteCorner_strong_star (T:OrbitOp (Γ:=Γ) D)(v:orbitHilbert (Γ:=Γ) D):
    Tendsto (fun n:ℕ=>star (orbitFiniteP (Γ:=Γ) D hD n*T*orbitFiniteP (Γ:=Γ) D hD n) v) atTop (𝓝 (star T v)) := by
  simpa only [StarMul.star_mul,(fun n=> (orbitFiniteP_proj (Γ:=Γ) D hD n).2.star_eq),←mul_assoc]
    using finiteCorner_strong D hD (star T) v

lemma finiteCorner_norm_le (T:OrbitOp (Γ:=Γ) D)(n:ℕ):
    ‖orbitFiniteP (Γ:=Γ) D hD n*T*orbitFiniteP (Γ:=Γ) D hD n‖≤‖T‖ := by
  calc
    _≤‖orbitFiniteP (Γ:=Γ) D hD n*T‖*‖orbitFiniteP (Γ:=Γ) D hD n‖:=norm_mul_le _ _
    _≤(‖orbitFiniteP (Γ:=Γ) D hD n‖*‖T‖)*‖orbitFiniteP (Γ:=Γ) D hD n‖:=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _≤(1*‖T‖)*1:=mul_le_mul (mul_le_mul_of_nonneg_right (orbitFiniteP_norm_le D hD n) (norm_nonneg _))
      (orbitFiniteP_norm_le D hD n) (norm_nonneg _) (by positivity)
    _=_:=by simp

/-- A sequence of actual finite simple averaging fields converging
boundedly in the strong-star topology to a genuine arbitrary VN
operator. Every term is simultaneously trace-p controlled, all p≥1. -/
theorem actual_strongStar_average_sequence (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))):
    ∃ A:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,‖A n‖≤‖T‖+1) ∧
      (∀v,Tendsto (fun n=>A n v) atTop (𝓝 (T v))) ∧
      (∀v,Tendsto (fun n=>star (A n) v) atTop (𝓝 (star T v))) ∧
      (∀n,∃q:SimpleFunc D (orbitExhaustionLabels (Γ:=Γ) n × orbitExhaustionLabels (Γ:=Γ) n→ℂ),
        A n=simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈orbitExhaustionLabels (Γ:=Γ) n))
          (simpleCornerCell D (orbitExhaustionSet D n) q)
          (simpleCornerCell_measurable D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) q)
          (averagingMatrixField D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
            (orbitExhaustionSet_finite D n) (Function.Embedding.subtype (fun x=>x∈orbitExhaustionLabels (Γ:=Γ) n)) T q)) ∧
      ∀n p,1≤p→actualTraceMoment D hD p (A n)≤actualTraceMoment D hD p T := by
  let P(n:ℕ):=orbitFiniteP (Γ:=Γ) D hD n
  let F(n:ℕ):=orbitExhaustionLabels (Γ:=Γ) n
  let E(n:ℕ):=orbitExhaustionSet D n
  let hm(n:ℕ):=orbitExhaustionSet_measurable D hD n
  let hf(n:ℕ):=orbitExhaustionSet_finite D n
  let δ(n:ℕ):ℝ:=1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hq(n:ℕ):=actual_finiteCorner_average_approx D hD (E n) (hm n) (hf n) T hT (F n) (hδ n)
  choose q hq using hq
  let A(n:ℕ):OrbitOp (Γ:=Γ) D:=
    simpleBlockOp D hD (Function.Embedding.subtype (fun x=>x∈F n)) (simpleCornerCell D (E n) (q n))
      (simpleCornerCell_measurable D hD (E n) (hm n) (q n))
      (averagingMatrixField D hD (E n) (hm n) (hf n) (Function.Embedding.subtype (fun x=>x∈F n)) T (q n))
  have hdiff(n:ℕ):‖P n*T*P n-A n‖≤δ n:=(hq n).1
  have hnorm(n:ℕ):‖A n‖≤‖T‖+1:=by
    have he:A n=(P n*T*P n)-(P n*T*P n-A n):=by abel
    nth_rw 1 [he]
    apply (norm_sub_le _ _).trans
    have hd:δ n≤1:=by unfold δ;exact (div_le_iff₀ (by positivity)).mpr (by norm_num)
    exact add_le_add (finiteCorner_norm_le D hD T n) ((hdiff n).trans hd)
  have hδlim:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hconv (v:orbitHilbert (Γ:=Γ) D):
      Tendsto (fun n=>(A n-P n*T*P n) v) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_ ) (by simpa only [zero_mul] using hδlim.mul_const ‖v‖)
    have h:=((A n-P n*T*P n).le_opNorm v)
    rw [norm_sub_rev] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hdiff n) (norm_nonneg v))
  have hstarconv (v:orbitHilbert (Γ:=Γ) D):
      Tendsto (fun n=>(star (A n)-star (P n*T*P n)) v) atTop (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_ ) (by simpa only [zero_mul] using hδlim.mul_const ‖v‖)
    have h:=((star (A n)-star (P n*T*P n)).le_opNorm v)
    rw [←star_sub,norm_star,norm_sub_rev] at h
    simpa only [star_sub] using h.trans (mul_le_mul_of_nonneg_right (hdiff n) (norm_nonneg v))
  refine ⟨A,hnorm,fun v=>?_ ,fun v=>?_ ,fun n=>⟨q n,rfl⟩,fun n p hp=>(hq n).2 p hp⟩
  · have hh:=(hconv v).add (finiteCorner_strong D hD T v)
    simp only [ContinuousLinearMap.sub_apply,sub_add_cancel,zero_add,P] at hh
    exact hh
  · have hh:=(hstarconv v).add (finiteCorner_strong_star D hD T v)
    simp only [ContinuousLinearMap.sub_apply,sub_add_cancel,zero_add,P] at hh
    exact hh

theorem actualTraceMoment_average_sup (T:OrbitOp (Γ:=Γ) D)
    (hT:T∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD))) {p:ℝ}(hp:1≤p):
    ∃ A:ℕ→OrbitOp (Γ:=Γ) D,
      (∀n,‖A n‖≤‖T‖+1)∧(∀v,Tendsto (fun n=>A n v) atTop (𝓝 (T v)))∧
      (∀v,Tendsto (fun n=>star (A n) v) atTop (𝓝 (star T v)))∧
      actualTraceMoment D hD p T=⨆n,actualTraceMoment D hD p (A n) := by
  obtain ⟨A,hA,ha,hs,hAQ,hpA⟩:=actual_strongStar_average_sequence D hD T hT
  refine ⟨A,hA,ha,hs,le_antisymm ?_ (iSup_le (fun n=>hpA n p hp))⟩
  exact actualTraceMoment_le_iSup_strongStar D hD atTop A T
    (by positivity:0≤‖T‖+1) (zero_lt_one.trans_le hp) (Eventually.of_forall hA)
    (by linarith) ha hs
end
end R407
