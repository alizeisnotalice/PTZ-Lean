import Caloric.ActualRenewalOldInputJoint

/-! Exact physical/normalized input and output references for the
L7 row-column transfer, including discarded prefix probability
and true oldest/active clock product. The two references acquire
the same Lebesgue time Jacobian d. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

theorem actual_time_denormalize_integral {d:ℝ≥0}(hd:0<d)
    (F:ℝ→ℝ≥0∞)(hF:Measurable F):
    (∫⁻t,F t∂volume)=(d:ℝ≥0∞)*∫⁻u,F ((d:ℝ)*u)∂volume:=by
  let S:ℝ→ℝ:=fun u=>(d:ℝ)*u
  let T:ℝ→ℝ:=fun t=>t/(d:ℝ)
  have hdR:0<(d:ℝ):=hd
  have hS:Measurable S:=measurable_const.mul measurable_id
  have hT:Measurable T:=measurable_id.div_const _
  have he:∀t,S (T t)=t:=by intro t;dsimp [S,T];field_simp [hdR.ne']
  calc
    _=∫⁻t,(F∘S) (T t)∂volume:=lintegral_congr (fun t=>(congrArg F (he t)).symm)
    _=∫⁻u,F (S u)∂Measure.map T volume:=(lintegral_map (hF.comp hS) hT).symm
    _=_:=by rw [actual_time_normalize_volume hd,lintegral_smul_measure,smul_eq_mul]

def renewalOldPrefixIndexEquiv {n m:ℕ}(hm:m≤n):
    Fin m⊕Fin (n-m)≃Fin n:=finSumFinEquiv.trans (finCongr (by omega))

def renewalOldPrefixJoin {n m:ℕ}(hm:m≤n):
    RenewalFamily m×RenewalFamily (n-m)≃ᵐRenewalFamily n:=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin m⊕Fin (n-m)=>RenewalPhase)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin n=>RenewalPhase) (renewalOldPrefixIndexEquiv hm))

theorem renewalOldPrefixJoin_measurePreserving {n m:ℕ}(hm:m≤n):
    MeasurePreserving (renewalOldPrefixJoin hm)
      ((renewalEnvironment m).prod (renewalEnvironment (n-m))) (renewalEnvironment n):=by
  unfold renewalOldPrefixJoin renewalEnvironment
  exact (measurePreserving_piCongrLeft (fun _:Fin n=>renewalClockMeasure)
    (renewalOldPrefixIndexEquiv hm)).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _:Fin m⊕Fin (n-m)=>renewalClockMeasure))

theorem renewalOldPrefixJoin_prefix {n m:ℕ}(hm:m≤n)
    (v:RenewalFamily m×RenewalFamily (n-m))(j:Fin m):
    renewalOldPrefixJoin hm v ⟨j.val,by have:=j.isLt;omega⟩=v.1 j:=by
  have he:renewalOldPrefixIndexEquiv hm (Sum.inl j)=(⟨j.val,by have:=j.isLt;omega⟩:Fin n):=by
    apply Fin.ext
    simp [renewalOldPrefixIndexEquiv,finSumFinEquiv_apply_left]
  rw [←he]
  unfold renewalOldPrefixJoin
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem renewalOldPrefixJoin_tail {n m:ℕ}(hm:m≤n)
    (v:RenewalFamily m×RenewalFamily (n-m))(j:Fin (n-m)):
    renewalOldPrefixJoin hm v ⟨m+j.val,by have:=j.isLt;omega⟩=v.2 j:=by
  have he:renewalOldPrefixIndexEquiv hm (Sum.inr j)=(⟨m+j.val,by have:=j.isLt;omega⟩:Fin n):=by
    apply Fin.ext
    simp [renewalOldPrefixIndexEquiv,finSumFinEquiv_apply_right]
  rw [←he]
  unfold renewalOldPrefixJoin
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem renewalOldPrefixJoin_agrees {n m:ℕ}(hm:m≤n)
    (p:RenewalFamily m)(g:RenewalFamily (n-m))(w:RenewalPhase):
    renewalOldPrefixJoin hm (p,g)=renewalForgetNewest (renewalNormalizedFullClock hm p g w):=by
  funext j
  by_cases h:j.val<m
  · let i:Fin m:=⟨j.val,h⟩
    have he:(⟨i.val,by have:=i.isLt;omega⟩:Fin n)=j:=rfl
    rw [←he,renewalOldPrefixJoin_prefix]
    change p i=renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w)
      ⟨i.val,by have:=i.isLt;omega⟩
    rw [renewalPrefixTailJoin_prefix]
  · let i:Fin (n-m):=⟨j.val-m,by have:=j.isLt;omega⟩
    have he:(⟨m+i.val,by have:=i.isLt;omega⟩:Fin n)=j:=by apply Fin.ext;dsimp [i];omega
    rw [←he,renewalOldPrefixJoin_tail]
    change g i=renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w)
      ⟨m+i.val,by have:=i.isLt;omega⟩
    let j':Fin (n+1-m):=⟨i.val,by have:=i.isLt;omega⟩
    change g i=renewalPrefixTailJoin hm (p,renewalExtendActiveTail hm g w) (renewalTailClockIndex j')
    rw [renewalPrefixTailJoin_tail]
    simp [renewalExtendActiveTail,j',i.isLt]

theorem renewalFullClock_product_measurePreserving {n m:ℕ}(hm:m≤n):
    MeasurePreserving
      (fun v:RenewalFamily m×(RenewalFamily (n-m)×RenewalPhase)=>
        renewalNormalizedFullClock hm v.1 v.2.1 v.2.2)
      ((renewalEnvironment m).prod ((renewalEnvironment (n-m)).prod renewalClockMeasure))
      (renewalEnvironment (n+1)):=by
  exact (renewalPrefixTailJoin_measurePreserving hm).comp
    ((MeasurePreserving.id (renewalEnvironment m)).prod (renewalExtendActiveTail_measurePreserving hm))

variable {I:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I]

abbrev RenewalNormalizedOld (n m:ℕ)(I:Type*):=RenewalFamily (n-m)×(ℝ×I)
abbrev RenewalNormalizedOut (n m:ℕ)(I:Type*):=(RenewalFamily (n-m)×RenewalPhase)×(ℝ×I)

def renewalNormalizedOldReference (n m:ℕ)(I:Type*)[MeasurableSpace I]:Measure
    (RenewalNormalizedOld n m I):=
  (renewalEnvironment (n-m)).prod ((volume:Measure ℝ).prod (Measure.count:Measure I))

def renewalNormalizedOutReference (n m:ℕ)(I:Type*)[MeasurableSpace I]:Measure
    (RenewalNormalizedOut n m I):=
  ((renewalEnvironment (n-m)).prod renewalClockMeasure).prod
    ((volume:Measure ℝ).prod (Measure.count:Measure I))

def renewalNormalizedOldMap {n m:ℕ}(hm:m≤n)(d:ℝ≥0)(p:RenewalFamily m)
    (v:RenewalNormalizedOld n m I):RenewalOldInput n×I:=
  ((renewalOldPrefixJoin hm (p,v.1),(d:ℝ)*v.2.1),v.2.2)

def renewalNormalizedOutMap {n m:ℕ}(hm:m≤n)(d:ℝ≥0)(p:RenewalFamily m)
    (v:RenewalNormalizedOut n m I):RenewalFamily (n+1)×(ℝ×I):=
  (renewalNormalizedFullClock hm p v.1.1 v.1.2,(d:ℝ)*v.2.1,v.2.2)

theorem renewalNormalizedOldMap_measurable {n m:ℕ}(hm:m≤n)(d:ℝ≥0):
    Measurable (fun v:RenewalFamily m×RenewalNormalizedOld n m I=>renewalNormalizedOldMap hm d v.1 v.2):=
  (((renewalOldPrefixJoin hm).measurable.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (measurable_const.mul measurable_snd.snd.fst)).prodMk measurable_snd.snd.snd

theorem renewalNormalizedOutMap_measurable {n m:ℕ}(hm:m≤n)(d:ℝ≥0):
    Measurable (fun v:RenewalFamily m×RenewalNormalizedOut n m I=>renewalNormalizedOutMap hm d v.1 v.2):=
  (((renewalFullClock_product_measurePreserving hm).measurable.comp
    (measurable_fst.prodMk measurable_snd.fst))).prodMk
      ((measurable_const.mul measurable_snd.snd.fst).prodMk measurable_snd.snd.snd)

end Caloric.Actual
