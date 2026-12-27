import Caloric.PackingExitMass
import Caloric.PackingAmbientUpper
import Caloric.PackingAsymptoticDimensions

/-! Actual countably stabilized packing dimension of every
positive exit set. The premeasure calculation uses a genuine
restricted physical law on one fixed compact copy, then takes
arbitrary (possibly non-Borel) cover members, as the definition
requires. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Filter Real Metric MeasureTheory Finset
set_option maxHeartbeats 1800000

theorem packingOuter_mono_actual {X:Type*}[MetricSpace X](s:ℝ≥0)
    {E F:Set X}(h:E⊆F):packingOuter s E≤packingOuter s F:=by
  unfold packingOuter
  apply le_iInf
  intro A
  apply le_iInf
  intro hF
  exact iInf_le_of_le A (iInf_le _ (h.trans hF))

def packSparseRadius (n k j:ℕ):ℝ≥0 :=
  ⟨(packStageRadius k:ℝ)*packV n j/2,div_nonneg (mul_nonneg (packStageRadius k).2 (packV_pos n j).le) (by norm_num)⟩

def packSparseMass (n k j:ℕ):ℝ≥0∞ :=
  ENNReal.ofReal (packSparseMassC n k*(packR n (j+1))^n)

theorem packSparseRadius_pos (n k j:ℕ):0<packSparseRadius n k j:=by
  change 0<(packStageRadius k:ℝ)*packV n j/2
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  have hV:=packV_pos n j
  positivity

theorem packSparseRadius_tendsto (n k:ℕ):
    Tendsto (packSparseRadius n k) atTop (𝓝 0):=by
  rw [←NNReal.tendsto_coe]
  change Tendsto (fun j=>(packStageRadius k:ℝ)*packV n j/2) atTop (𝓝 (0:ℝ))
  simpa using ((packV_tendsto_zero n).const_mul (packStageRadius k:ℝ)).div_const 2

theorem packSparseMass_finite_pos (n k j:ℕ):
    packSparseMass n k j≠0∧packSparseMass n k j≠∞:=by
  refine ⟨?_,ENNReal.ofReal_ne_top⟩
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (packSparseMassC_pos n k)
    (pow_pos (packR_pos _ _) _)))

theorem packSparseRadius_ball_bound {n:ℕ}(hn:0<n)(k:ℕ)(b:PackLatticeIndex n)
    (j:ℕ)(x:SpaceTime n)(hx:x∈packStageCopy k b):
    ((packRepeatedLaw n).restrict (packStageCopy k b))
      (ball x (2*(packSparseRadius n k j:ℝ)))≤packSparseMass n k j:=by
  rw [show 2*(packSparseRadius n k j:ℝ)=(packStageRadius k:ℝ)*packV n j by
    change 2*((packStageRadius k:ℝ)*packV n j/2)=_;ring]
  exact packCopy_sparse_exit_mass hn k b j hx

theorem packSparse_weight_real (n k j:ℕ)(s:ℝ≥0):
    ((↑(2*(packSparseRadius n k j/3)):ℝ≥0∞)^(s:ℝ))=
      ENNReal.ofReal (((packStageRadius k:ℝ)/3)^(s:ℝ)*(packV n j)^(s:ℝ)):=by
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  let a:ℝ≥0:=2*(packSparseRadius n k j/3)
  have hPow:=ENNReal.ofReal_rpow_of_nonneg (x:=(a:ℝ)) (p:=(s:ℝ)) a.2 s.2
  change (↑a:ℝ≥0∞)^(s:ℝ)=_
  rw [←(ENNReal.ofReal_coe_nnreal (p:=a)),hPow]
  congr 1
  have he:((2*(packSparseRadius n k j/3):ℝ≥0):ℝ)=
      ((packStageRadius k:ℝ)/3)*packV n j:=by
    push_cast
    change 2*((packStageRadius k:ℝ)*packV n j/2/3)=_
    ring
  change ((2*(packSparseRadius n k j/3):ℝ≥0):ℝ)^(s:ℝ)=_
  rw [he,Real.mul_rpow (by positivity) (packV_pos n j).le]

theorem packSparseRate {n:ℕ}(hn:0<n)(k:ℕ){s:ℝ≥0}
    (hs:(s:ℝ)<((n+2:ℕ):ℝ)){m:ℝ≥0∞}(hm:0<m)(hmf:m≠∞)(K:ℝ≥0):
    ∀ᶠ j in atTop,(K:ℝ≥0∞)*packSparseMass n k j≤
      m*((↑(2*(packSparseRadius n k j/3)):ℝ≥0∞)^(s:ℝ)):=by
  let G:ℝ:=m.toReal*((packStageRadius k:ℝ)/3)^(s:ℝ)
  have hmR:0<m.toReal:=ENNReal.toReal_pos hm.ne' hmf
  have hR:0<(packStageRadius k:ℝ):=packStageRadius_pos k
  have hG:0<G:=by unfold G;positivity
  have hRatio:=packSparse_ratio_tendsto hn s.2 (by push_cast at hs;exact hs)
  have he:=hRatio.eventually_ge_atTop ((K:ℝ)*packSparseMassC n k/G)
  filter_upwards [he] with j hj
  have hP:0<(packR n (j+1))^n:=pow_pos (packR_pos _ _) _
  have hj' : (K:ℝ)*packSparseMassC n k/G*(packR n (j+1))^n≤
      (packV n j)^(s:ℝ):=(le_div_iff₀ hP).mp hj
  have hj'' : (K:ℝ)*(packSparseMassC n k*(packR n (j+1))^n)≤
      G*(packV n j)^(s:ℝ):=by
    have hAux:=mul_le_mul_of_nonneg_left hj' hG.le
    calc
      _=G*((K:ℝ)*packSparseMassC n k/G*(packR n (j+1))^n):=by
        field_simp [hG.ne'] <;> ring
      _≤_:=hAux
  have hMulK : ENNReal.ofReal ((K:ℝ)*(packSparseMassC n k*(packR n (j+1))^n)) =
      ENNReal.ofReal (K:ℝ)*ENNReal.ofReal (packSparseMassC n k*(packR n (j+1))^n):=
    ENNReal.ofReal_mul K.2
  have hMulM : ENNReal.ofReal (m.toReal*(((packStageRadius k:ℝ)/3)^(s:ℝ)*(packV n j)^(s:ℝ)))=
      ENNReal.ofReal m.toReal*ENNReal.ofReal (((packStageRadius k:ℝ)/3)^(s:ℝ)*(packV n j)^(s:ℝ)):=
    ENNReal.ofReal_mul ENNReal.toReal_nonneg
  rw [packSparseMass,packSparse_weight_real,←(ENNReal.ofReal_coe_nnreal (p:=K)),
    ←ENNReal.ofReal_toReal hmf,←hMulK,←hMulM]
  apply ENNReal.ofReal_le_ofReal
  unfold G at hj''
  convert hj'' using 1 <;> ring

theorem packCopy_positive_premeasure {n:ℕ}(hn:0<n)(k:ℕ)(b:PackLatticeIndex n)
    {F:Set (SpaceTime n)}(hF:F⊆packStageCopy k b)(hPos:0<packRepeatedLaw n F)
    {s:ℝ≥0}(hs:(s:ℝ)<((n+2:ℕ):ℝ)):
    packingPremeasure s F=∞:=by
  let μ:= (packRepeatedLaw n).restrict (packStageCopy k b)
  letI:IsFiniteMeasure (packRepeatedLaw n):=by
    refine ⟨?_⟩
    rw [packRepeatedLaw_probability]
    norm_num
  letI:IsFiniteMeasure μ:=by unfold μ;infer_instance
  have hM:μ F=packRepeatedLaw n F:=by
    exact (Measure.restrict_apply' (packStageCopy_compact k b).measurableSet).trans
      (congrArg (packRepeatedLaw n) (inter_eq_left.mpr hF))
  have hm:0<μ F:=by rwa [hM]
  have hmf:μ F≠∞:=measure_ne_top _ _
  exact packingPremeasure_top_of_sparse_mass μ hF (packStageCopy_compact k b).totallyBounded hm
    (packSparseRadius n k) (packSparseMass n k) (packSparseRadius_pos n k)
    (packSparseMass_finite_pos n k) (fun j x hx=>packSparseRadius_ball_bound hn k b j x hx)
    (packSparseRadius_tendsto n k) (packSparseRate hn k hs hm hmf)

theorem packPositive_inter_copy {n:ℕ}(hn:0<n){E:Set (SpaceTime n)}
    (hE:0<packRepeatedLaw n E):
    ∃k:ℕ,∃b:PackLatticeIndex n,0<packRepeatedLaw n (E∩packStageCopy k b):=by
  let μ:=packRepeatedLaw n
  have hAE:∀ᵐx∂μ,x∈packRepeatedCarrier n:=ae_iff.mpr (packRepeatedLaw_supported hn)
  have hEq:μ E=μ (E∩packRepeatedCarrier n):=by
    apply measure_congr
    filter_upwards [hAE] with x hx
    simp [hx]
  have hPos:0<μ (E∩packRepeatedCarrier n):=by rwa [←hEq]
  have hUnion:E∩packRepeatedCarrier n=⋃ k:ℕ,⋃ b:PackLatticeIndex n,E∩packStageCopy k b:=by
    unfold packRepeatedCarrier
    simp_rw [packStageSet_iUnion,inter_iUnion]
  rw [hUnion] at hPos
  by_contra! hnPos
  have h0 (k:ℕ):μ (⋃b:PackLatticeIndex n,E∩packStageCopy k b)=0:=by
    apply measure_iUnion_null
    intro b
    exact nonpos_iff_eq_zero.mp (hnPos k b)
  exact hPos.ne' (measure_iUnion_null h0)

theorem packRepeatedLaw_positive_packing {n:ℕ}(hn:0<n)
    {E:Set (SpaceTime n)}(hE:0<packRepeatedLaw n E):
    packingDimension E=((n+2:ℕ):ℝ≥0∞):=by
  apply le_antisymm (actual_para_ambient_packing_dim_le hn E)
  apply packingDimension_ge_of_outer_top (d:=((n+2:ℕ):ℝ≥0))
  intro s hs
  have hsR:(s:ℝ)<((n+2:ℕ):ℝ):=by exact_mod_cast hs
  obtain ⟨k,b,hP⟩:=packPositive_inter_copy hn hE
  let F:=E∩packStageCopy k b
  have hTop:packingOuter s F=∞:=by
    apply packingOuter_eq_top_of_positive_members (packRepeatedLaw n) hP
    intro G hG hGpos
    exact packCopy_positive_premeasure hn k b (hG.trans inter_subset_right) hGpos hsR
  apply top_unique
  rw [←hTop]
  exact packingOuter_mono_actual s (inter_subset_left:F⊆E)

theorem packRepeatedLaw_dim {n:ℕ}(hn:0<n):
    upperMeasureDim (packRepeatedLaw n)=(n:ℝ≥0∞):=by
  let μ:=packRepeatedLaw n
  have hUp:= (upperMeasureDim_le_carrier μ (packRepeatedCarrier_measurable n)
    (packRepeatedLaw_supported hn)).trans (packRepeatedCarrier_dimH hn)
  have hNon:μ≠0:=by
    intro h
    have hm:=packRepeatedLaw_probability n
    change μ univ=1 at hm
    simp [h] at hm
  have hAC:μ≪μH[(n:ℝ)]:=
    actual_caloric_AC_Hn hn (packRepeatedDomain_open n) (packRepeatedDomain_compl_nonempty n)
      (packRepeatedDomain_origin n)
  have hLow:(n:ℝ≥0∞)≤lowerMeasureDim μ:=by
    apply (le_lowerMeasureDim_iff μ _).2
    intro E hE hPos
    by_contra! hd
    have hC:((n:ℝ≥0):ℝ≥0∞)=(n:ℝ≥0∞):=by simp
    have hd':dimH E<((n:ℝ≥0):ℝ≥0∞):=hC.symm ▸ hd
    have hz:μH[((n:ℝ≥0):ℝ)] E=0:=hausdorffMeasure_of_dimH_lt hd'
    change μH[(n:ℝ)] E=0 at hz
    exact hPos.ne' (hAC hz)
  exact le_antisymm hUp (hLow.trans (lowerDim_le_upperDim hNon))

end Caloric.Actual
