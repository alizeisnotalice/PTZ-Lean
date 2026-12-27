import Caloric.ActualRestrictedListJointWeights
import Caloric.ActualListJointColumn

/-! Literal selected-contact weighted column, exact independent newest phase residual. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

variable {E:Type*}[Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]

theorem actual_restricted_list_joint_column {K n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(hK:16≤K)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2)
    (f:RestrictedListInput n E→ℝ≥0∞)(hf:Measurable f):
    let L:=√(normalizedListScale (2*K) (n+1):ℝ)
    (∫⁻z,(restrictedJointRowMajorant (2*K) z.1)^(1/2:ℝ)*f z.2∂actualRestrictedListJointTransport G (2*K) κ)≤
      ENNReal.ofReal (2^90*L^3)*(∫⁻i,f i∂restrictedListInputReference n E) := by
  dsimp
  let B:=2*K
  let L:=√(normalizedListScale B (n+1):ℝ)
  let A:=restrictedJointRowMajorant (n:=n) (E:=E) B
  have hB:1≤B:=by unfold B;omega
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hC:IsCompact (G.carrier):=G.carrier_compact
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale B (n+1):ℝ) from normalizedListScale_ge_one hB)
  let C₀:ℝ≥0∞:=ENNReal.ofReal (2^90*L^3)
  have hA:Measurable A:=restrictedJointRowMajorant_measurable B
  let H(z:RestrictedListOutput n E×RestrictedListInput n E):ℝ≥0∞:=(A z.1)^(1/2:ℝ)*f z.2
  have hH:Measurable H:=((hA.comp measurable_fst).pow_const _).mul (hf.comp measurable_snd)
  change (∫⁻z,H z∂actualRestrictedListJointTransport G B κ)≤C₀*(∫⁻i,f i∂restrictedListInputReference n E)
  rw [actualRestrictedListJointTransport_integral G B hρ hρ3 κ hH,←lintegral_const_mul _ hf]
  apply lintegral_mono
  intro i
  let s:=i.2.1
  let e:=i.2.2
  have hInner(w:RenewalPhase):
      (∫⁻x,∫⁻p,
        if (((i,w),x),p)∈restrictedSampleLive G B then H (restrictedSampleOutput G B (((i,w),x),p),i) else 0∂wienerMeasure 1∂κ i)≤
      {w|renewalActualOpenAt s w}.indicator
        (fun w=>C₀*(ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ)))*f i) w := by
    by_cases hw:renewalActualOpenAt s w
    · let W:=listPhaseAssembly (i.1,w)
      let len:=normalizedListLength B (n+1)
      let u:=normalizedListOnset B (n+1) W
      let C:=G.carrier
      let Ω:=actualListDomain C len (normalizedListOnset B (n+1)) W
      let g:=actualClosedAgeWeight len u (9/32)
      have hNew:W (listNewest (N:=n+1) (by omega))=w:=listPhaseAssembly_newest _
      have hs:s∈normalizedNewestOpen (B:=B) (N:=n+1) (by omega) W:=by
        apply (normalizedList_newest_open (B:=B) (by omega) (by omega) W s).mpr
        rwa [hNew]
      rw [indicator_of_mem (show w∈{v:RenewalPhase|renewalActualOpenAt s v} from hw)]
      have hAE:∀ᵐx∂κ i,
          (∫⁻p,
            if (((i,w),x),p)∈restrictedSampleLive G B then H (restrictedSampleOutput G B (((i,w),x),p),i) else 0∂wienerMeasure 1)≤
          C₀*ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ))*f i := by
        filter_upwards [hSupp i] with x hx
        have hxC:x∈C:=G.group_subset_carrier e hx
        have hCol:=actual_restricted_normalized_full_column G hK (N:=n+1) (by omega) hk hρ hSmall hSepρ W s x hxC hs
        rw [hNew] at hCol
        have he(p:SpatialPath 1):
            (if (((i,w),x),p)∈restrictedSampleLive G B then H (restrictedSampleOutput G B (((i,w),x),p),i) else 0)=
            ENNReal.ofReal (2^30*L)*fullGroupHitTest Ω C s x g p*f i := by
          let τ:=exitTime .forward Ω (x,timeMake s) p
          have hτ:restrictedSampleExit G B (((i,w),x),p)=τ:=rfl
          have hX:restrictedSampleContact G B (((i,w),x),p)=exitPoint .forward Ω (x,timeMake s) p:=rfl
          have hLive:(((i,w),x),p)∈restrictedSampleLive G B↔τ≠⊤ := by
            unfold restrictedSampleLive;change (renewalActualOpenAt s w∧restrictedSampleExit G B (((i,w),x),p)≠⊤)↔_
            rw [hτ];simp [hw]
          by_cases hfin:τ≠⊤
          · rw [if_pos (hLive.mpr hfin)]
            have hXC:(exitPoint .forward Ω (x,timeMake s) p).1∈C:=
              ((actualListContactPoint_closed hC.isClosed len (normalizedListOnset B (n+1)) W
                ((x,timeMake s),p) hfin).1)
            unfold H A
            rw [restrictedJointRowMajorant_half]
            have hAge:restrictedJointAge B (9/32) (restrictedSampleOutput G B (((i,w),x),p))=g (s+τ.toReal):=
              normalized_joint_age_eq_fixed B hB _ _ _
            rw [hAge]
            unfold fullGroupHitTest
            dsimp only
            rw [if_pos ⟨hfin,hXC⟩]
          · rw [if_neg (fun h=>hfin (hLive.mp h))]
            unfold fullGroupHitTest
            dsimp only
            rw [if_neg (fun h=>hfin h.1),mul_zero,zero_mul]
        simp_rw [he]
        have hG:Measurable (fullGroupHitTest Ω C s x g):=
          fullGroupHitTest_fixed_measurable (actualListDomain_open hC.isClosed len (normalizedListOnset B (n+1)) W)
            hC.isClosed.measurableSet s x (actualClosedAgeWeight_measurable len u (9/32))
        have hQ:Measurable (fun p:SpatialPath 1=>ENNReal.ofReal (2^30*L)*fullGroupHitTest Ω C s x g p):=
          measurable_const.mul hG
        rw [lintegral_mul_const (f i) hQ,lintegral_const_mul _ hG]
        apply (mul_le_mul' (mul_le_mul' le_rfl hCol) le_rfl).trans_eq
        let R:ℝ:=1+(renewalResidualOpen s w)^(-1/2:ℝ)
        change ENNReal.ofReal (2^30*L)*ENNReal.ofReal (2^60*L^2*R)*f i=
          ENNReal.ofReal (2^90*L^3)*ENNReal.ofReal R*f i
        rw [←ENNReal.ofReal_mul (show 0≤(2:ℝ)^30*L by positivity),
          ←ENNReal.ofReal_mul (show 0≤(2:ℝ)^90*L^3 by positivity)]
        rw [show 2^30*L*(2^60*L^2*R)=2^90*L^3*R by ring]
      apply (lintegral_mono_ae hAE).trans_eq
      rw [lintegral_const,measure_univ,mul_one]
    · rw [indicator_of_notMem (show w∉{v:RenewalPhase|renewalActualOpenAt s v} from hw)]
      have he(x:Spatial 1)(p:SpatialPath 1):(((i,w),x),p)∉restrictedSampleLive G B:=fun h=>hw h.1
      simp_rw [if_neg (he _ _),lintegral_zero]
      exact le_rfl
  apply (lintegral_mono hInner).trans
  have hEq(w:RenewalPhase):{w|renewalActualOpenAt s w}.indicator
      (fun w=>C₀*ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ))*f i) w=
        C₀*({w|renewalActualOpenAt s w}.indicator
          (fun w=>ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ))) w)*f i := by
    by_cases hw:renewalActualOpenAt s w
    · rw [indicator_of_mem (show w∈{v:RenewalPhase|renewalActualOpenAt s v} from hw),indicator_of_mem (show w∈{v:RenewalPhase|renewalActualOpenAt s v} from hw)]
    · rw [indicator_of_notMem (show w∉{v:RenewalPhase|renewalActualOpenAt s v} from hw),indicator_of_notMem (show w∉{v:RenewalPhase|renewalActualOpenAt s v} from hw),mul_zero,zero_mul]
  simp_rw [hEq]
  have hM:Measurable (({w|renewalActualOpenAt s w}:Set RenewalPhase).indicator
      (fun w=>ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ)))) :=
    by
      have hR:Measurable (fun r:ℝ=>r^(-1/2:ℝ)):=by fun_prop
      exact (ENNReal.measurable_ofReal.comp (measurable_const.add (hR.comp (renewalResidualOpen_measurable s)))).indicator (renewalOpenAt_measurable s)
  let U:RenewalPhase→ℝ≥0∞:=({w|renewalActualOpenAt s w}).indicator
      (fun w=>ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ)))
  have hU:Measurable U:=hM
  have hCU:Measurable (fun w=>C₀*U w):=measurable_const.mul hU
  change (∫⁻w,C₀*U w*f i∂renewalClockMeasure)≤C₀*f i
  rw [lintegral_mul_const (f i) hCU,lintegral_const_mul C₀ hU]
  exact mul_le_mul' ((mul_le_mul' (le_rfl (a:=C₀)) (actual_renewal_residual_column_average s)).trans_eq (mul_one _)) le_rfl

end Caloric.Actual
