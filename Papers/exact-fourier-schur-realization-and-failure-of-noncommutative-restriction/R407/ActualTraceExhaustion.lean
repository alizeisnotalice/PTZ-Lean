import R407.ActualTraceNormal
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {Γ:Type*} [Group Γ] [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
variable {d:ℕ} (D:Set (RealMat d)) (hD:MeasurableSet D)
variable [TopologicalSpace Γ] [DiscreteTopology Γ] [BorelSpace Γ]

def finitePsymbol (E:Set (RealMat d)) (F:Finset Γ) (p:D×Γ) : ℂ :=
  if p.1.val∈E ∧ p.2∈F then 1 else 0

lemma finitePsymbol_measurable (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) :
    Measurable (finitePsymbol D E F) := by
  unfold finitePsymbol
  apply Measurable.ite _ measurable_const measurable_const
  exact (measurable_subtype_coe hE).prod F.finite_toSet.measurableSet

def finiteOrbitProjection (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) : OrbitOp (Γ:=Γ) D :=
  orbitDiagonal D (finitePsymbol D E F) (finitePsymbol_measurable D E hE F)
    (C:=1) (fun p=>by unfold finitePsymbol; split <;> simp)

lemma finiteOrbitProjection_ae (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ)
    (f:orbitHilbert (Γ:=Γ) D) :
    (finiteOrbitProjection D E hE F f:(D×Γ)×Γ→ℂ)=ᵐ[orbitProductMeasure (Γ:=Γ) D]
      fun p=>if p.1.1.val∈E∧p.1.2∈F then f p else 0 := by
  filter_upwards [orbitDiagonal_ae D (finitePsymbol D E F) (finitePsymbol_measurable D E hE F)
    (C:=1) (fun p=>by unfold finitePsymbol;split <;> simp) f] with p hp
  change finiteOrbitProjection D E hE F f p=_
  change finiteOrbitProjection D E hE F f p=finitePsymbol D E F p.1*f p at hp
  rw [hp]
  unfold finitePsymbol
  split <;> simp

lemma finiteOrbitProjection_mem (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) :
    finiteOrbitProjection D E hE F∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) := by
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  exact tensor_commutes_diagonal D hD B hB (finitePsymbol D E F)
    (finitePsymbol_measurable D E hE F) (by norm_num:0≤(1:ℝ))
    (fun p=>by unfold finitePsymbol;split <;> simp)

lemma finiteOrbitProjection_proj (E:Set (RealMat d)) (hE:MeasurableSet E) (F:Finset Γ) :
    (finiteOrbitProjection D E hE F)^2=finiteOrbitProjection D E hE F ∧
      IsSelfAdjoint (finiteOrbitProjection D E hE F) := by
  let P:=finiteOrbitProjection D E hE F
  constructor
  · rw [pow_two]
    ext f
    filter_upwards [finiteOrbitProjection_ae D E hE F (P f),finiteOrbitProjection_ae D E hE F f] with p hp1 hp2
    change P (P f) p=P f p
    rw [hp1,hp2]
    by_cases h:p.1.1.val∈E∧p.1.2∈F <;> simp [h]
  · change ContinuousLinearMap.adjoint P=P
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [finiteOrbitProjection_ae D E hE F g,finiteOrbitProjection_ae D E hE F f] with p hg hf
    change ⟪P g p,f p⟫_ℂ=⟪g p,P f p⟫_ℂ
    rw [show P g p=if p.1.1.val∈E∧p.1.2∈F then g p else 0 from hg,
        show P f p=if p.1.1.val∈E∧p.1.2∈F then f p else 0 from hf]
    by_cases h:p.1.1.val∈E∧p.1.2∈F <;> simp [h]

lemma finiteOrbitProjection_local_inner (E S:Set (RealMat d)) (hE:MeasurableSet E)
    (hS:MeasurableSet S) (hSf:volume S<∞) (F:Finset Γ) (t:Γ) :
    ENNReal.ofReal (Complex.re ⟪orbitLocalBasis D hD S hS hSf t,
      finiteOrbitProjection D E hE F (orbitLocalBasis D hD S hS hSf t)⟫_ℂ) =
      if t∈F then volume (D∩(E∩S)) else 0 := by
  let f:=orbitLocalBasis D hD S hS hSf t
  by_cases ht:t∈F
  · rw [if_pos ht]
    have he:finiteOrbitProjection D E hE F f=orbitCornerProj D hD E hE t f := by
      apply Lp.ext
      filter_upwards [finiteOrbitProjection_ae D E hE F f,orbitCornerProj_ae D hD E hE t f,
        orbitLocalBasis_ae D hD S hS hSf t] with p hP hQ hf
      change finiteOrbitProjection D E hE F f p=orbitCornerProj D hD E hE t f p
      rw [hP,hQ]
      by_cases hpt:p.1.2=t
      · simp [hpt,ht]
      · have hf0:f p=0:=by rw [hf];simp [localizedBasisSet,hpt]
        simp [hf0]
    change ENNReal.ofReal (Complex.re ⟪f,finiteOrbitProjection D E hE F f⟫_ℂ)=_
    rw [he]
    simpa only [if_pos rfl] using corner_localized_inner D hD E S hE hS hSf t t
  · rw [if_neg ht]
    have he:finiteOrbitProjection D E hE F f=0 := by
      apply Lp.ext
      filter_upwards [finiteOrbitProjection_ae D E hE F f,orbitLocalBasis_ae D hD S hS hSf t,
        Lp.coeFn_zero ℂ 2 (orbitProductMeasure (Γ:=Γ) D)] with p hP hf hz
      change finiteOrbitProjection D E hE F f p=(0:orbitHilbert (Γ:=Γ) D) p
      rw [hP,hz]
      by_cases hpt:p.1.2=t
      · simp [hpt,ht]
      · have hf0:f p=0:=by rw [hf];simp [localizedBasisSet,hpt]
        simp [hf0]
    change ENNReal.ofReal (Complex.re ⟪f,finiteOrbitProjection D E hE F f⟫_ℂ)=_
    simp [he]

theorem finiteOrbitProjection_trace (E:Set (RealMat d)) (hE:MeasurableSet E)
    (hED:E⊆D) (hEf:volume E<∞) (F:Finset Γ) :
    localizedTraceWeight D hD (finiteOrbitProjection D E hE F)=(F.card:ℝ≥0∞)*volume E := by
  rw [localizedTraceWeight_eq]
  apply le_antisymm
  · apply iSup_le
    intro S
    apply iSup_le
    intro G
    unfold localTraceSum
    simp_rw [finiteOrbitProjection_local_inner D hD E S.val hE S.property.1 S.property.2 F]
    rw [←Finset.sum_filter]
    apply le_trans (Finset.sum_le_sum_of_subset (show G.filter (·∈F)⊆F from fun t ht=>(Finset.mem_filter.mp ht).2))
    rw [Finset.sum_const,nsmul_eq_mul]
    gcongr
    exact fun _ h=>h.2.1
  · let S:localizedE d:=⟨E,hE,hEf⟩
    apply le_trans _ (le_iSup_of_le S (le_iSup (localTraceSum D hD (finiteOrbitProjection D E hE F) S) F))
    unfold localTraceSum
    dsimp only [S]
    simp_rw [finiteOrbitProjection_local_inner D hD E E hE hE hEf F]
    rw [show D∩(E∩E)=E by rw [inter_self,inter_eq_right.mpr hED]]
    rw [Finset.sum_ite_of_true (fun i hi=>hi),Finset.sum_const,nsmul_eq_mul]

local instance : Encodable Γ := Encodable.ofCountable Γ

def orbitExhaustionLabels (n:ℕ) : Finset Γ :=
  (Finset.range n).filterMap (Encodable.decode₂ Γ) (by intro a b x ha hb; exact (Encodable.mem_decode₂.mp ha).symm.trans (Encodable.mem_decode₂.mp hb))

lemma eventually_mem_orbitExhaustionLabels (t:Γ) : ∀ᶠ n in atTop,t∈orbitExhaustionLabels n := by
  filter_upwards [eventually_gt_atTop (Encodable.encode t)] with n hn
  exact (Finset.mem_filterMap (Encodable.decode₂ Γ)).mpr ⟨Encodable.encode t,Finset.mem_range.mpr hn,Encodable.encodek₂ t⟩

def orbitExhaustionSet (n:ℕ) : Set (RealMat d) := D ∩ spanningSets volume n
include hD in
lemma orbitExhaustionSet_measurable (n:ℕ) : MeasurableSet (orbitExhaustionSet D n) :=
  hD.inter (measurableSet_spanningSets volume n)
lemma orbitExhaustionSet_finite (n:ℕ) : volume (orbitExhaustionSet D n)<∞ :=
  (measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top volume n)
def orbitFiniteP (n:ℕ) : OrbitOp (Γ:=Γ) D :=
  finiteOrbitProjection D (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels n)

lemma orbitFiniteP_mem (n:ℕ) :
    orbitFiniteP (Γ:=Γ) D hD n∈Set.centralizer (Set.centralizer (tensorUnitSet (Γ:=Γ) D hD)) :=
  finiteOrbitProjection_mem D hD _ _ _
lemma orbitFiniteP_proj (n:ℕ) : (orbitFiniteP (Γ:=Γ) D hD n)^2=orbitFiniteP (Γ:=Γ) D hD n ∧ IsSelfAdjoint (orbitFiniteP (Γ:=Γ) D hD n) :=
  finiteOrbitProjection_proj D _ _ _
lemma orbitFiniteP_trace_finite (n:ℕ) : localizedTraceWeight D hD (orbitFiniteP (Γ:=Γ) D hD n)<∞ := by
  unfold orbitFiniteP
  rw [finiteOrbitProjection_trace D hD (orbitExhaustionSet D n) _ (show orbitExhaustionSet D n⊆D from inter_subset_left) (orbitExhaustionSet_finite D n)]
  exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (orbitExhaustionSet_finite D n)

lemma orbitFiniteP_strong (f:orbitHilbert (Γ:=Γ) D) :
    Tendsto (fun n:ℕ=>orbitFiniteP (Γ:=Γ) D hD n f) atTop (𝓝 f) := by
  let μ:=orbitProductMeasure (Γ:=Γ) D
  let e:ℕ→((D×Γ)×Γ)→ℝ≥0∞:=fun n p=>‖(orbitFiniteP (Γ:=Γ) D hD n f-f) p‖ₑ^2
  let b:((D×Γ)×Γ)→ℝ≥0∞:=fun p=>‖f p‖ₑ^2
  have hpoint (n:ℕ) : e n=ᵐ[μ] fun p=>if p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels n then 0 else b p := by
    filter_upwards [finiteOrbitProjection_ae D _ (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels n) f,
      Lp.coeFn_sub (orbitFiniteP (Γ:=Γ) D hD n f) f] with p hP hsub
    unfold e
    rw [hsub]
    change ‖orbitFiniteP (Γ:=Γ) D hD n f p-f p‖ₑ^2=_
    change orbitFiniteP (Γ:=Γ) D hD n f p=(if p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels n then f p else 0) at hP
    rw [hP]
    by_cases h:p.1.1.val∈orbitExhaustionSet D n∧p.1.2∈orbitExhaustionLabels n <;> simp [h,b]
  have hBound (n:ℕ) : ∀ᵐ p ∂μ,e n p≤b p := by
    filter_upwards [hpoint n] with p hp
    rw [hp]
    split <;> simp
  have hLim : ∀ᵐ p ∂μ,Tendsto (fun n=>e n p) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hpoint] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_spanningSets volume p.1.1.val,eventually_mem_orbitExhaustionLabels p.1.2] with n hn hm
    rw [hp]
    exact (if_pos ⟨⟨p.1.1.property,hn⟩,hm⟩).symm
  have hFin:∫⁻p,b p ∂μ≠∞:=by
    rw [←actualLp2_energy f]
    exact ENNReal.ofReal_ne_top
  have hDCT:=tendsto_lintegral_of_dominated_convergence' b
    (fun n=>((Lp.stronglyMeasurable (orbitFiniteP (Γ:=Γ) D hD n f-f)).measurable.enorm.pow_const 2).aemeasurable)
    hBound hFin hLim
  have he : Tendsto (fun n:ℕ=>ENNReal.ofReal (‖orbitFiniteP (Γ:=Γ) D hD n f-f‖^2)) atTop (𝓝 0) := by
    simp only [lintegral_zero] at hDCT
    exact hDCT.congr (fun n=>(actualLp2_energy (orbitFiniteP (Γ:=Γ) D hD n f-f)).symm)
  have h2:=ENNReal.continuousAt_toReal (x:=0) (by simp) |>.tendsto.comp he
  simp only [Function.comp_def,ENNReal.toReal_zero,ENNReal.toReal_ofReal (sq_nonneg _)] at h2
  have hnorm:=Real.continuous_sqrt.continuousAt.tendsto.comp h2
  simp only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] at hnorm
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm
end
end R407
