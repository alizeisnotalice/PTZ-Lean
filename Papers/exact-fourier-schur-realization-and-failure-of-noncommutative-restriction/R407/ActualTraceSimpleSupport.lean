import R407.ActualTraceCornerDensity
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

lemma localizedMatrixUnit_mul_finiteProjection (E S:Set (RealMat d))(hE:MeasurableSet E)(hS:MeasurableSet S)
    (hSE:S⊆E)(F:Finset Γ)(t s:Γ)(hs:s∈F):
    localizedMatrixUnit D hD S hS t s*finiteOrbitProjection D E hE F=localizedMatrixUnit D hD S hS t s := by
  let P:=finiteOrbitProjection D E hE F
  let U:=localizedMatrixUnit D hD S hS t s
  ext f
  have ha:∀ᵐ x∂orbitProductMeasure (Γ:=Γ) D,x.1.2=t→
      P f ((x.1.1,s),x.2)=if x.1.1.val∈E∧s∈F then f ((x.1.1,s),x.2) else 0:=by
    have h:=(orbitShiftMap_preserving D hD (t*s⁻¹)).quasiMeasurePreserving.ae
      (finiteOrbitProjection_ae D E hE F f)
    filter_upwards [h] with x hx hxt
    have he:(t*s⁻¹)⁻¹*t=s:=by group
    simpa only [orbitShiftMap,hxt,he] using hx
  filter_upwards [localizedMatrixUnit_ae D hD S hS t s (P f),localizedMatrixUnit_ae D hD S hS t s f,ha] with x h1 h2 h3
  change U (P f) x=U f x
  rw [h1,h2]
  by_cases hx:x.1.1.val∈S∧x.1.2=t
  · simp only [if_pos hx,h3 hx.2,if_pos (show x.1.1.val∈E∧s∈F from ⟨hSE hx.1,hs⟩)]
  · simp only [if_neg hx]

lemma finiteBlock_mul_finiteProjection (E S:Set (RealMat d))(hE:MeasurableSet E)(hS:MeasurableSet S)
    (hSE:S⊆E)(F:Finset Γ){I:Type*}[Fintype I](ι:I↪Γ)(hι:∀i,ι i∈F)(A:Matrix I I ℂ):
    finiteBlockOp D hD S hS ι A*finiteOrbitProjection D E hE F=finiteBlockOp D hD S hS ι A := by
  unfold finiteBlockOp
  simp only [Finset.sum_mul,smul_mul_assoc,localizedMatrixUnit_mul_finiteProjection D hD E S hE hS hSE F _ _ (hι _)]

lemma simpleBlock_mul_finiteProjection (E:Set (RealMat d))(hE:MeasurableSet E)(F:Finset Γ)
    {I K:Type*}[Fintype I][Fintype K](ι:I↪Γ)(hι:∀i,ι i∈F)(S:K→Set (RealMat d))
    (hm:∀k,MeasurableSet (S k))(hSE:∀k,S k⊆E)(A:K→Matrix I I ℂ):
    simpleBlockOp D hD ι S hm A*finiteOrbitProjection D E hE F=simpleBlockOp D hD ι S hm A := by
  unfold simpleBlockOp
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _=>finiteBlock_mul_finiteProjection D hD E (S k) hE (hm k) (hSE k) F ι hι (A k))

lemma simpleBlock_mem_actual {I K:Type*}[Fintype I][Fintype K](ι:I↪Γ)(S:K→Set (RealMat d))
    (hm:∀k,MeasurableSet (S k))(A:K→Matrix I I ℂ):
    simpleBlockOp D hD ι S hm A∈TrueOrbitVNSet D hD := by
  unfold simpleBlockOp
  apply Set.mem_centralizer_iff.mpr
  intro B hB
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _=>Set.mem_centralizer_iff.mp (finiteBlockOp_mem D hD (S k) (hm k) ι (A k)) B hB)

lemma actualTracePNorm_le_opnorm_carrier (Y Q:OrbitOp (Γ:=Γ) D)(hQ:0≤Q)(hQf:localizedTraceWeight D hD Q≠∞)
    (hYQ:Y*Q=Y){p:ℝ}(hp:0<p):
    actualTracePNorm D hD p Y≤‖Y‖*(localizedTraceWeight D hD Q).toReal^(1/p) := by
  have h:=ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQf) (supportedMoment_bound D hD Y Q hQ hYQ hp)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at h
  unfold actualTracePNorm
  apply (Real.rpow_le_rpow ENNReal.toReal_nonneg h (by positivity:0≤1/p)).trans_eq
  rw [Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) ENNReal.toReal_nonneg,
    ←Real.rpow_mul (norm_nonneg _),show p*(1/p)=1 by field_simp,Real.rpow_one]

end
end R407
