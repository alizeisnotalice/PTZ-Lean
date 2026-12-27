import Caloric.ActualRenewalProjectedLiveTailL7
import Caloric.ActualListLemmaSeven

/-! Pull the actual analytic normalized L7 row/column estimates
back to the physical aggregate live tail and all positive
projected correction subkernels. Crucially input newest phase
is omitted but the full output clock remains. Source-only,
until actual primary L7 is checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1300000

def renewalPhysicalOutNormalized {n m k:ℕ}(hm:m≤n)(d:ℝ≥0)
    (v:RenewalFamily (n+1)×(ℝ×CantorLabel k)):ListOutput (n-m) k:=
  ((renewalActiveOlderTail hm (renewalTailClocks m v.1),v.1 (Fin.last n)),
    v.2.1/(d:ℝ),v.2.2)

theorem renewalPhysicalOutNormalized_measurable {n m k:ℕ}(hm:m≤n)(d:ℝ≥0):
    Measurable (renewalPhysicalOutNormalized (n:=n) (m:=m) (k:=k) hm d):=by
  have hG:Measurable (fun w:RenewalFamily (n+1)=>renewalActiveOlderTail hm (renewalTailClocks m w)):=by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_apply (⟨j.val,by have:=j.isLt;omega⟩:Fin (n+1-m))).comp
      (renewalTailClocks_measurable m)
  exact ((hG.comp measurable_fst).prodMk ((measurable_pi_apply (Fin.last n)).comp measurable_fst)).prodMk
    ((measurable_snd.fst.div_const _).prodMk measurable_snd.snd)

theorem renewalPhysicalOutNormalized_cancel {n m k:ℕ}(hm:m≤n){d:ℝ≥0}(hd:0<d)
    (p:RenewalFamily m)(v:ListOutput (n-m) k):
    renewalPhysicalOutNormalized hm d (renewalNormalizedOutMap hm d p v)=v:=by
  have hdR:0<(d:ℝ):=hd
  let g:=v.1.1
  let w:=v.1.2
  have hT:=renewalTailClocks_join hm (p,renewalExtendActiveTail hm g w)
  have hOld:renewalActiveOlderTail hm (renewalTailClocks m (renewalNormalizedFullClock hm p g w))=g:=by
    change renewalActiveOlderTail hm (renewalTailClocks m (renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w)))=g
    rw [hT]
    funext j
    simp [renewalActiveOlderTail,renewalExtendActiveTail,j.isLt]
  have hNew:renewalNormalizedFullClock hm p g w (Fin.last n)=w:=by
    let j:Fin (n+1-m):=⟨n-m,by omega⟩
    have hj:renewalTailClockIndex j=Fin.last n:=by apply Fin.ext;change m+(n-m)=n;omega
    rw [←hj]
    change renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w) (renewalTailClockIndex j)=w
    rw [renewalPrefixTailJoin_tail]
    simp [renewalExtendActiveTail,j]
  change ((renewalActiveOlderTail hm (renewalTailClocks m
      (renewalNormalizedFullClock hm p g w)),renewalNormalizedFullClock hm p g w (Fin.last n)),
      ((d:ℝ)*v.2.1/(d:ℝ)),v.2.2)=v
  rw [hOld,hNew,show ((d:ℝ)*v.2.1)/(d:ℝ)=v.2.1 by field_simp [hdR.ne']]

def renewalPhysicalL7Row {n m B k:ℕ}(hm:m≤n)(a:ℝ≥0)
    (v:RenewalFamily (n+1)×(ℝ×CantorLabel k)):ℝ≥0∞:=
  listJointRowMajorant B (renewalPhysicalOutNormalized hm (renewalYoungestLength B a n) v)

theorem renewalPhysicalL7Row_measurable {n m B k:ℕ}(hm:m≤n)(a:ℝ≥0):
    Measurable (renewalPhysicalL7Row (n:=n) (m:=m) (B:=B) (k:=k) hm a):=
  (listJointRowMajorant_measurable B).comp
    (renewalPhysicalOutNormalized_measurable hm (renewalYoungestLength B a n))

theorem renewalPhysicalL7Row_finite {n m B k:ℕ}(hm:m≤n)(a:ℝ≥0)
    (v:RenewalFamily (n+1)×(ℝ×CantorLabel k)):
    renewalPhysicalL7Row (B:=B) hm a v≠⊤:=
  listJointRowMajorant_finite B _

theorem renewalPhysicalL7Row_align {n m B k:ℕ}(hm:m≤n)(hB:0<B){a:ℝ≥0}(ha:0<a)
    (p:RenewalFamily m)(v:ListOutput (n-m) k):
    renewalPhysicalL7Row (B:=B) hm a (renewalNormalizedOutMap hm (renewalYoungestLength B a n) p v)=
      listJointRowMajorant B v:=by
  unfold renewalPhysicalL7Row
  rw [renewalPhysicalOutNormalized_cancel hm (renewalYoungestLength_pos hB ha n)]

/-- The physical retained-tail transport's row bound, now on the
literal all-clocks output reference, without a prefix multiplicity
factor or any assumed output density. -/
theorem renewalPhysicalProjectedL7_row {n m K₀ k:ℕ}(hm:m≤n)(hK₀:16≤K₀)(hk:0<k)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength (2*K₀) a n) C=actualRescaledCantor ρ k)
    (x₀:CantorLabel k→ℝ)(w₀:RenewalPhase)
    (hSupp:∀p:RenewalFamily m,∀v:ListInput (n-m) k,
      ∀ᵐx∂renewalNormalizedLabelInput hm (renewalYoungestLength (2*K₀) a n) K C x₀ p w₀ v,
        x∈actualSpatialGroup ρ v.2.2):
    (renewalProjectedAggregateLiveTail (B:=2*K₀) a ρ K C x₀ m).fst≤
      ((renewalEnvironment (n+1)).prod ((volume:Measure ℝ).prod (Measure.count:Measure (CantorLabel k)))).withDensity
        (renewalPhysicalL7Row (B:=2*K₀) hm a):=by
  let B:=2*K₀
  let d:=renewalYoungestLength B a n
  let R:=renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ m
  let S(p:RenewalFamily m):=actualListJointTransport B ρ (renewalNormalizedLabelInput hm d K C x₀ p w₀)
  let A:=renewalPhysicalL7Row (B:=B) (k:=k) hm a
  let A'(_p:RenewalFamily m):ListOutput (n-m) k→ℝ≥0∞:=listJointRowMajorant B
  have hB:0<B:=by unfold B;omega
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hY(p:RenewalFamily m):Measurable (renewalNormalizedOutMap (I:=CantorLabel k) hm d p):=
    (renewalNormalizedOutMap_measurable hm d).comp (measurable_const.prodMk measurable_id)
  have hRow(p:RenewalFamily m):(S p).fst≤
      (listOutputReference (n-m) k).withDensity (A' p):=by
    letI:IsMarkovKernel (renewalNormalizedLabelInput hm d K C x₀ p w₀):=
      renewalNormalizedLabelInput_markov hm d K hC.measurableSet x₀ p w₀
    exact actual_list_joint_row hK₀ hk hρ hSmall hSepρ _ (hSupp p)
  exact actual_fiber_joint_row (renewalEnvironment m) _ (listOutputReference (n-m) k)
    R S (d:ℝ≥0∞) (renewalNormalizedOutMap hm d) (renewalNormalizedOldMap hm d)
    hY A A' (renewalPhysicalL7Row_measurable hm a)
    (renewalPhysicalL7Row_align hm hB ha) (fun _=>listJointRowMajorant_measurable B)
    (fun H hH=>renewalProjectedAggregateLiveTail_normalized_integral hm hB ha hρ hρ3 K hK hC hCarrier x₀ w₀ H hH)
    (fun H hH=>renewalNormalizedOut_reference_integral hm (renewalYoungestLength_pos hB ha n) H hH)
    hRow

/-- Physical retained-tail column bound, on the actual old-only
input record. The constant is exactly the normalized primary
column coefficient, with common Jacobian cancelled. -/
theorem renewalPhysicalProjectedL7_column {n m K₀ k:ℕ}(hm:m≤n)(hK₀:16≤K₀)(hk:0<k)
    {a:ℝ≥0}(ha:0<a){ρ:ℝ}(hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (K:CantorLabel k→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    (hK:∀i,renewalNewestIndependent (fun v=>K i v))
    {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCarrier:renewalNormalizedCarrier (renewalYoungestLength (2*K₀) a n) C=actualRescaledCantor ρ k)
    (x₀:CantorLabel k→ℝ)(w₀:RenewalPhase)
    (hSupp:∀p:RenewalFamily m,∀v:ListInput (n-m) k,
      ∀ᵐx∂renewalNormalizedLabelInput hm (renewalYoungestLength (2*K₀) a n) K C x₀ p w₀ v,
        x∈actualSpatialGroup ρ v.2.2)
    (h:RenewalOldInput n×CantorLabel k→ℝ≥0∞)(hh:Measurable h):
    let L:=√(normalizedListScale (2*K₀) (n-m+1):ℝ)
    (∫⁻z,(renewalPhysicalL7Row (B:=2*K₀) hm a z.1)^(1/2:ℝ)*h z.2
      ∂renewalProjectedAggregateLiveTail (B:=2*K₀) a ρ K C x₀ m)≤
      ENNReal.ofReal (2^90*L^3)*
        ∫⁻x,h x∂(renewalOldParameterLaw n).prod (Measure.count:Measure (CantorLabel k)):=by
  intro L
  let B:=2*K₀
  let d:=renewalYoungestLength B a n
  let R:=renewalProjectedAggregateLiveTail (B:=B) a ρ K C x₀ m
  let S(p:RenewalFamily m):=actualListJointTransport B ρ (renewalNormalizedLabelInput hm d K C x₀ p w₀)
  let A:=renewalPhysicalL7Row (B:=B) (k:=k) hm a
  let A'(_p:RenewalFamily m):ListOutput (n-m) k→ℝ≥0∞:=listJointRowMajorant B
  have hB:0<B:=by unfold B;omega
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hX(p:RenewalFamily m):Measurable (renewalNormalizedOldMap (I:=CantorLabel k) hm d p):=
    (renewalNormalizedOldMap_measurable hm d).comp (measurable_const.prodMk measurable_id)
  have hCol(p:RenewalFamily m)(f:ListInput (n-m) k→ℝ≥0∞)(hf:Measurable f):
      (∫⁻z,(A' p z.1)^(3/2-1:ℝ)*f z.2∂S p)≤ENNReal.ofReal (2^90*L^3)*
        ∫⁻i,f i∂listInputReference (n-m) k:=by
    letI:IsMarkovKernel (renewalNormalizedLabelInput hm d K C x₀ p w₀):=
      renewalNormalizedLabelInput_markov hm d K hC.measurableSet x₀ p w₀
    rw [show (3/2-1:ℝ)=1/2 by norm_num]
    exact actual_list_joint_column hK₀ hk hρ hSmall hSepρ _ (hSupp p) f hf
  have hM:Measurable (fun v:RenewalFamily m×ListInput (n-m) k=>h (renewalNormalizedOldMap hm d v.1 v.2)):=
    hh.comp (renewalNormalizedOldMap_measurable hm d)
  have hColPhys:=actual_fiber_joint_column (renewalEnvironment m) _ (listInputReference (n-m) k)
    R S (d:ℝ≥0∞) (renewalNormalizedOutMap hm d) (renewalNormalizedOldMap hm d) hX
    A A' (renewalPhysicalL7Row_measurable hm a) (renewalPhysicalL7Row_align hm hB ha)
    (fun H hH=>renewalProjectedAggregateLiveTail_normalized_integral hm hB ha hρ hρ3 K hK hC hCarrier x₀ w₀ H hH)
    (fun H hH=>renewalNormalizedOld_reference_integral hm (renewalYoungestLength_pos hB ha n) H hH)
    (p:=3/2) (ENNReal.ofReal (2^90*L^3)) hCol h hh hM.lintegral_prod_right'
  rw [show (3/2-1:ℝ)=1/2 by norm_num] at hColPhys
  exact hColPhys

end Caloric.Actual
