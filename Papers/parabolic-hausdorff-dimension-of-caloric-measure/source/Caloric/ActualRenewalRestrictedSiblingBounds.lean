import Caloric.ActualRenewalRestrictedSiblingJoint
import Caloric.ActualRestrictedListLemmaSeven
import Caloric.ActualRenewalPhysicalL7Bounds

/-! True physical isolated-open L7 row and column from the exact
same restricted sibling joint. The physical Jacobian cancels on
both references. Old-clock and parent multiplicities do not enter
the constants. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

def renewalIsolatedPhysicalRow {n k:ℕ}(B:ℕ)(d:ℝ≥0)
    (v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):ℝ≥0∞:=
  restrictedJointRowMajorant (E:=Bool) (n:=0) B
    ((renewalRestrictedSiblingOld0,v.1 (Fin.last n)),v.2.1/(d:ℝ),v.2.2 (Fin.last k))

theorem renewalIsolatedPhysicalRow_measurable {n k:ℕ}(B:ℕ)(d:ℝ≥0):
    Measurable (renewalIsolatedPhysicalRow (n:=n) (k:=k) B d):=
  (restrictedJointRowMajorant_measurable B).comp
    ((measurable_const.prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).prodMk
      ((measurable_snd.fst.div_const _).prodMk ((measurable_pi_apply (Fin.last k)).comp measurable_snd.snd)))

theorem renewalIsolatedPhysicalRow_finite {n k:ℕ}(B:ℕ)(d:ℝ≥0)
    (v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):
    renewalIsolatedPhysicalRow B d v≠⊤:=restrictedJointRowMajorant_finite B _

theorem renewalIsolatedPhysicalRow_align {n k:ℕ}(B:ℕ){d:ℝ≥0}(hd:0<d)
    (z:RenewalSiblingFamily n k)(v:RestrictedListOutput 0 Bool):
    renewalIsolatedPhysicalRow B d (renewalRestrictedSiblingOut d z v)=restrictedJointRowMajorant B v:=by
  have hOld:v.1.1=renewalRestrictedSiblingOld0:=Subsingleton.elim _ _
  have hBit:(actualCantorChild z.2 v.2.2) (Fin.last k)=v.2.2:=
    congrArg Prod.snd ((actualBinaryWordSplit k).apply_symm_apply (z.2,v.2.2))
  have hdR:0<(d:ℝ):=hd
  change restrictedJointRowMajorant B
    ((renewalRestrictedSiblingOld0,renewalInsertClock (Fin.last n) z.1 v.1.2 (Fin.last n)),
      (d:ℝ)*v.2.1/(d:ℝ),actualCantorChild z.2 v.2.2 (Fin.last k))=_
  rw [renewalInsertClock_same,hBit,show (d:ℝ)*v.2.1/(d:ℝ)=v.2.1 by field_simp [hdR.ne'],←hOld]

theorem renewalIsolatedPhysicalRow_eq_full {n k B:ℕ}(a:ℝ≥0)
    (v:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))):
    renewalIsolatedPhysicalRow B (renewalYoungestLength B a n) v=
      renewalPhysicalL7Row (B:=B) (m:=n) (n:=n) le_rfl a v:=by
  have hCore(l:ℕ)(hl:l=0)(old:ClockOld l)(w:RenewalPhase)(t:ℝ)
      (e:Fin (k+1)→Bool)(b:Bool):
      listJointRowMajorant B (((old,w),t,e):ListOutput l (k+1))=
        restrictedJointRowMajorant B (((renewalRestrictedSiblingOld0,w),t,b):RestrictedListOutput 0 Bool):=by
    subst l
    rw [show old=renewalRestrictedSiblingOld0 from Subsingleton.elim _ _]
    rfl
  unfold renewalIsolatedPhysicalRow renewalPhysicalL7Row
  exact (hCore (n-n) (Nat.sub_self n)
    (renewalActiveOlderTail (le_rfl:n≤n) (renewalTailClocks n v.1)) (v.1 (Fin.last n))
    (v.2.1/(renewalYoungestLength B a n:ℝ)) v.2.2 (v.2.2 (Fin.last k))).symm

theorem renewalIsolatedPhysical_row {n k K₀:ℕ}(hK₀:16≤K₀){d:ℝ≥0}(hd:0<d)
    {ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase):
    (renewalComparisonIsolatedOpenJoint d ρ K hC x₀ w₀).fst≤
      ((renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (Fin (k+1)→Bool)))).withDensity
        (renewalIsolatedPhysicalRow (2*K₀) d):=by
  let B:=2*K₀
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  let S(z:RenewalSiblingFamily n k):=
    actualRestrictedListJointTransport (renewalRestrictedSibling hρ (by linarith:ρ<1) z.2) B
      (renewalRestrictedSiblingLocation ρ z.2)
  have hRow(z:RenewalSiblingFamily n k):(S z).fst≤(restrictedListOutputReference 0 Bool).withDensity
      (restrictedJointRowMajorant B):=
    actual_restricted_list_joint_row (renewalRestrictedSibling hρ (by linarith) z.2) hK₀
      (by omega:0<k+1) hρ hSmall hSepρ _ (renewalRestrictedSiblingLocation_support hρ (by linarith) z.2)
  have hY(z:RenewalSiblingFamily n k):Measurable (renewalRestrictedSiblingOut d z):=
    (renewalRestrictedSiblingOut_measurable d).comp (measurable_const.prodMk measurable_id)
  exact actual_fiber_joint_row (renewalSiblingFamilyMeasure n k) _ (restrictedListOutputReference 0 Bool)
    _ S (d:ℝ≥0∞) (renewalRestrictedSiblingOut d) (renewalRestrictedSiblingIn d) hY
    (renewalIsolatedPhysicalRow B d) (fun _=>restrictedJointRowMajorant B)
    (renewalIsolatedPhysicalRow_measurable B d) (renewalIsolatedPhysicalRow_align B hd)
    (fun _=>restrictedJointRowMajorant_measurable B)
    (fun H hH=>renewalIsolatedOpenJoint_normalized_integral (by omega:0<B) hd hρ hρ3 K hC x₀ w₀ H hH)
    (fun H hH=>renewalRestrictedSibling_out_reference hd H hH) hRow

theorem renewalIsolatedPhysical_column {n k K₀:ℕ}(hK₀:16≤K₀){d:ℝ≥0}(hd:0<d)
    {ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (h:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hh:Measurable h):
    (∫⁻v,(renewalIsolatedPhysicalRow (2*K₀) d v.1)^(1/2:ℝ)*h v.2
      ∂renewalComparisonIsolatedOpenJoint d ρ K hC x₀ w₀)≤
      ENNReal.ofReal ((2:ℝ)^90)*
        ∫⁻v,h v∂(renewalOldParameterLaw n).prod (Measure.count:Measure (Fin (k+1)→Bool)):=by
  let B:=2*K₀
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  let S(z:RenewalSiblingFamily n k):=
    actualRestrictedListJointTransport (renewalRestrictedSibling hρ (by linarith:ρ<1) z.2) B
      (renewalRestrictedSiblingLocation ρ z.2)
  have hCol(z:RenewalSiblingFamily n k)(f:RestrictedListInput 0 Bool→ℝ≥0∞)(hf:Measurable f):
      (∫⁻v,(restrictedJointRowMajorant B v.1)^(3/2-1:ℝ)*f v.2∂S z)≤
      ENNReal.ofReal ((2:ℝ)^90)*∫⁻v,f v∂restrictedListInputReference 0 Bool:=by
    rw [show (3/2-1:ℝ)=1/2 by norm_num]
    have he:=actual_restricted_list_joint_column (renewalRestrictedSibling hρ (by linarith:ρ<1) z.2)
      hK₀ (by omega:0<k+1) hρ hSmall hSepρ _ (renewalRestrictedSiblingLocation_support hρ (by linarith) z.2) f hf
    have hScale:√(normalizedListScale B 1:ℝ)=1:=by change √((B:ℝ)^(1-1:ℕ))=1;norm_num
    change (∫⁻v,(restrictedJointRowMajorant B v.1)^(1/2:ℝ)*f v.2∂S z)≤
      ENNReal.ofReal ((2:ℝ)^90*(√(normalizedListScale B 1:ℝ))^3)*∫⁻v,f v∂restrictedListInputReference 0 Bool at he
    rw [hScale,one_pow,mul_one] at he
    exact he
  have hX(z:RenewalSiblingFamily n k):Measurable (renewalRestrictedSiblingIn d z):=
    (renewalRestrictedSiblingIn_measurable d).comp (measurable_const.prodMk measurable_id)
  have hM:Measurable (fun v:RenewalSiblingFamily n k×RestrictedListInput 0 Bool=>
      h (renewalRestrictedSiblingIn d v.1 v.2)):=hh.comp (renewalRestrictedSiblingIn_measurable d)
  have he:=actual_fiber_joint_column (renewalSiblingFamilyMeasure n k) _ (restrictedListInputReference 0 Bool)
    _ S (d:ℝ≥0∞) (renewalRestrictedSiblingOut d) (renewalRestrictedSiblingIn d) hX
    (renewalIsolatedPhysicalRow B d) (fun _=>restrictedJointRowMajorant B)
    (renewalIsolatedPhysicalRow_measurable B d) (renewalIsolatedPhysicalRow_align B hd)
    (fun H hH=>renewalIsolatedOpenJoint_normalized_integral (by omega:0<B) hd hρ hρ3 K hC x₀ w₀ H hH)
    (fun H hH=>renewalRestrictedSibling_in_reference hd H hH)
    (p:=3/2) (ENNReal.ofReal ((2:ℝ)^90)) hCol h hh hM.lintegral_prod_right'
  rwa [show (3/2-1:ℝ)=1/2 by norm_num] at he

end Caloric.Actual
