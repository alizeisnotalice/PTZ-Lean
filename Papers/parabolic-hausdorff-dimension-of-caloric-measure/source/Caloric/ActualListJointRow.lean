import Caloric.ActualListJointColumn

/-! Actual row domination in the joint old/new environment space.
Condition on the same true environment (without conditioning away
the independent newest phase on input) and integrate the true whole
past unit-input estimate on every output group. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
set_option maxHeartbeats 600000
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

def fixedOldLocation {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1))(old:ClockOld n)(e:CantorLabel k):
    Kernel ℝ (Spatial 1):=κ.comap (fun s=>(old,(s,e)))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))

instance fixedOldLocation_markov {n k:ℕ}(κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (old:ClockOld n)(e:CantorLabel k):IsMarkovKernel (fixedOldLocation κ old e):=by
  unfold fixedOldLocation;infer_instance

def listJointRowTest {n k:ℕ}(B:ℕ)(ρ:ℝ)(κ:Kernel (ListInput n k) (Spatial 1))
    (g:ListOutput n k→ℝ≥0∞)(i:ListInput n k)(w:RenewalPhase):ℝ≥0∞:=
  ∫⁻x,∫⁻p,if (((i,w),x),p)∈listSampleLive B ρ then g (listSampleOutput B ρ (((i,w),x),p)) else 0∂wienerMeasure 1∂κ i

lemma listJointRowTest_measurable {n k:ℕ}(B:ℕ){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    {g:ListOutput n k→ℝ≥0∞}(hg:Measurable g):
    Measurable (fun v:ListInput n k×RenewalPhase=>listJointRowTest B ρ κ g v.1 v.2) := by
  let F(p:ListInputSample n k):=if p∈listSampleLive B ρ then g (listSampleOutput B ρ p) else 0
  have hF:Measurable F:=
    Measurable.ite (listSampleLive_measurable B hρ (by linarith)) (hg.comp (listSampleOutput_measurable B hρ hρ3)) measurable_const
  let G(v:(ListInput n k×RenewalPhase)×Spatial 1):=∫⁻p,F (v,p)∂wienerMeasure 1
  have hG:Measurable G:=hF.lintegral_prod_right'
  let K:=liftedLocationKernel κ
  change Measurable (fun v:ListInput n k×RenewalPhase=>∫⁻x,G (v,x)∂K v)
  exact hG.lintegral_kernel_prod_right' 

/-- For a fixed old/new environment, literal physical output test
of the actual joint sample decomposes into the original true labels. -/
lemma listJointRowTest_fixed_environment {n k:ℕ}(B:ℕ)(hB:0<B){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (g:ListOutput n k→ℝ≥0∞)(hg:Measurable g)
    (old:ClockOld n)(w:RenewalPhase)(s:ℝ)(e:CantorLabel k):
    let W:=listPhaseAssembly (old,w)
    let Ω:=actualListDomain (actualRescaledCantor ρ k) (normalizedListLength B (n+1))
        (normalizedListOnset B (n+1)) W
    let K:=fixedOldLocation κ old e
    listJointRowTest B ρ κ g (old,(s,e)) w=
      if renewalActualOpenAt s w then
        ∑j:CantorLabel k,∫⁻x,∫⁻p,fullGroupHitTest Ω (actualSpatialGroup ρ j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂K s
      else 0 := by
  dsimp
  let W:=listPhaseAssembly (old,w)
  let Ω:=actualListDomain (actualRescaledCantor ρ k) (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) W
  let K:=fixedOldLocation κ old e
  let i:ListInput n k:=(old,(s,e))
  have hC:IsCompact (actualRescaledCantor ρ k):=actualRescaledCantor_compact hρ (by linarith)
  have hΩ:IsOpen Ω:=actualListDomain_open hC.isClosed _ _ W
  by_cases hw:renewalActualOpenAt s w
  · rw [if_pos hw]
    have he(x:Spatial 1)(p:SpatialPath 1):
        (if (((i,w),x),p)∈listSampleLive B ρ then g (listSampleOutput B ρ (((i,w),x),p)) else 0)=
          ∑j:CantorLabel k,fullGroupHitTest Ω (actualSpatialGroup ρ j) s x (fun t=>g ((old,w),(t,j))) p := by
      classical
      let τ:=exitTime .forward Ω (x,timeMake s) p
      let y:=(exitPoint .forward Ω (x,timeMake s) p).1
      let e':=actualSpatialLabel (k:=k) ρ y
      have hLive:(((i,w),x),p)∈listSampleLive B ρ↔τ≠⊤ := by
        unfold listSampleLive;change (renewalActualOpenAt s w∧τ≠⊤)↔_
        simp [hw]
      have hOut:listSampleOutput B ρ (((i,w),x),p)=((old,w),(s+τ.toReal,e')):=rfl
      by_cases hfin:τ≠⊤
      · rw [if_pos (hLive.mpr hfin),hOut]
        have hy:y∈actualRescaledCantor ρ k:=(actualListContactPoint_closed hC.isClosed _ _ W ((x,timeMake s),p) hfin).1
        have he':y∈actualSpatialGroup ρ e':=actualSpatialLabel_mem hy
        rw [sum_eq_single e']
        · unfold fullGroupHitTest;dsimp only;rw [if_pos ⟨hfin,he'⟩]
        · intro j hj hje
          unfold fullGroupHitTest
          dsimp only
          rw [if_neg (fun h=>Set.disjoint_left.mp (actualSpatialGroup_pairwise_disjoint hρ hρ3 hje) h.2 he')]
        · simp
      · rw [if_neg (fun h=>hfin (hLive.mp h))]
        symm
        apply sum_eq_zero
        intro j hj
        unfold fullGroupHitTest
        dsimp only
        exact if_neg (fun h=>hfin h.1)
    let T(j:CantorLabel k)(z:Spatial 1×SpatialPath 1):ℝ≥0∞:=
      fullGroupHitTest Ω (actualSpatialGroup ρ j) s z.1 (fun t=>g ((old,w),(t,j))) z.2
    have hg'(j:CantorLabel k):Measurable (fun t:ℝ=>g ((old,w),(t,j))):=
      hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hT(j:CantorLabel k):Measurable (T j):=by
      let J(z:Spatial 1×SpatialPath 1):UnitInputState×SpatialPath 1:=((s,z.1),z.2)
      have hJ:Measurable J:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
      let F(v:UnitInputState×SpatialPath 1):=fullGroupHitTest Ω (actualSpatialGroup ρ j) v.1.1 v.1.2 (fun t=>g ((old,w),(t,j))) v.2
      have hF:Measurable F:=fullGroupHitTest_joint_measurable hΩ
         (actualSpatialGroup_compact hρ (by linarith) j).isClosed.measurableSet (hg' j)
      change Measurable (F∘J)
      exact hF.comp hJ
    let U(j:CantorLabel k)(x:Spatial 1):ℝ≥0∞:=∫⁻p,T j (x,p)∂wienerMeasure 1
    have hU(j:CantorLabel k):Measurable (U j):=(hT j).lintegral_prod_right'
    have hPath(x:Spatial 1)(j:CantorLabel k):Measurable (fun p:SpatialPath 1=>T j (x,p)):=
      fullGroupHitTest_fixed_measurable hΩ (actualSpatialGroup_compact hρ (by linarith) j).isClosed.measurableSet s x (hg' j)
    have hInner(x:Spatial 1):
        (∫⁻p,if (((i,w),x),p)∈listSampleLive B ρ then g (listSampleOutput B ρ (((i,w),x),p)) else 0∂wienerMeasure 1)=
          ∑j:CantorLabel k,U j x :=by
      simp_rw [he]
      change (∫⁻p,∑j:CantorLabel k,T j (x,p)∂wienerMeasure 1)=_
      rw [lintegral_finsetSum _ (fun j _=>hPath x j)]
    change (∫⁻x,∫⁻p,if (((i,w),x),p)∈listSampleLive B ρ then g (listSampleOutput B ρ (((i,w),x),p)) else 0∂wienerMeasure 1∂κ i)=
      ∑j:CantorLabel k,∫⁻x,U j x∂κ i
    simp_rw [hInner]
    exact lintegral_finsetSum _ (fun j _=>hU j)
  · rw [if_neg hw]
    change (∫⁻x,∫⁻p,if (((i,w),x),p)∈listSampleLive B ρ then g (listSampleOutput B ρ (((i,w),x),p)) else 0∂wienerMeasure 1∂κ i)=0
    have he(x:Spatial 1)(p:SpatialPath 1):(((i,w),x),p)∉listSampleLive B ρ:=fun h=>hw h.1
    simp_rw [if_neg (he _ _),lintegral_zero]

/-- Complete actual row bound after integrating the real input time
and finite input labels in a fixed environment. -/
theorem actual_list_joint_fixed_environment_row {K n k:ℕ}(hK:16≤K)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:ListInput n k,∀ᵐx∂κ i,x∈actualSpatialGroup ρ i.2.2)
    {g:ListOutput n k→ℝ≥0∞}(hg:Measurable g)(old:ClockOld n)(w:RenewalPhase):
    (∫⁻z:ℝ×CantorLabel k,listJointRowTest (2*K) ρ κ g (old,z) w∂(volume.prod Measure.count))≤
      ∫⁻z:ℝ×CantorLabel k,listJointRowMajorant (2*K) ((old,w),z)*g ((old,w),z)∂(volume.prod Measure.count) := by
  let B:=2*K
  let W:=listPhaseAssembly (old,w)
  let len:=normalizedListLength B (n+1)
  let u:=normalizedListOnset B (n+1) W
  let Ω:=actualListDomain (actualRescaledCantor ρ k) len (normalizedListOnset B (n+1)) W
  let opened:=normalizedNewestOpen (B:=B) (N:=n+1) (by omega) W
  let L:=√(normalizedListScale B (n+1):ℝ)
  let Kloc(e:CantorLabel k):=fixedOldLocation κ old e
  have hB:1≤B:=by unfold B;omega
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hρ1:ρ<1:=by linarith
  have hΩ:IsOpen Ω:=actualListDomain_open (actualRescaledCantor_compact hρ hρ1).isClosed len _ W
  have hOpen:MeasurableSet opened:=normalizedNewestOpen_measurable (by omega) W
  have hOpenEq(s:ℝ):s∈opened↔renewalActualOpenAt s w:=by
    have hN:=normalizedList_newest_open (B:=B) (by omega) (by omega) W s
    have hNew:W (listNewest (N:=n+1) (by omega))=w:=listPhaseAssembly_newest (old,w)
    rw [hNew] at hN
    exact hN
  let P(z:ℝ×CantorLabel k):ListInput n k×RenewalPhase:=((old,z),w)
  have hP:Measurable P:=(measurable_const.prodMk measurable_id).prodMk measurable_const
  let F(v:ListInput n k×RenewalPhase):=listJointRowTest B ρ κ g v.1 v.2
  have hF:Measurable F:=listJointRowTest_measurable B hρ hρ3 κ hg
  have hM:Measurable (F∘P):=hF.comp hP
  let J(z:ℝ×CantorLabel k):ListOutput n k:=((old,w),z)
  have hJ:Measurable J:=measurable_const.prodMk measurable_id
  let G(y:ListOutput n k):=listJointRowMajorant B y*g y
  have hG0:Measurable G:=(listJointRowMajorant_measurable B).mul hg
  have hG:Measurable (G∘J):=hG0.comp hJ
  change (∫⁻z,(F∘P) z∂(volume.prod Measure.count))≤∫⁻z,(G∘J) z∂(volume.prod Measure.count)

  rw [lintegral_prod _ hM.aemeasurable,lintegral_prod _ hG.aemeasurable]
  change (∫⁻s,∫⁻e,listJointRowTest B ρ κ g (old,(s,e)) w∂Measure.count)≤
    ∫⁻t,∫⁻j,listJointRowMajorant B ((old,w),(t,j))*g ((old,w),(t,j))∂Measure.count
  simp_rw [lintegral_count,tsum_fintype]
  have he(s:ℝ)(e:CantorLabel k):listJointRowTest B ρ κ g (old,(s,e)) w=
      opened.indicator (fun s=>∑j:CantorLabel k,∫⁻x,∫⁻p,fullGroupHitTest Ω (actualSpatialGroup ρ j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s) s := by
    rw [listJointRowTest_fixed_environment B (by omega) hρ hρ3 κ g hg old w s e]
    simp only [←hOpenEq,indicator]
    rfl
  have hInd(s:ℝ)(F:CantorLabel k→ℝ→ℝ≥0∞):
      opened.indicator (fun s=>∑j:CantorLabel k,F j s) s=∑j:CantorLabel k,opened.indicator (F j) s:=by
    by_cases hs:s∈opened <;> simp [Set.indicator,hs]
  let V(e j:CantorLabel k)(s:ℝ):ℝ≥0∞:=∫⁻x,∫⁻p,
    fullGroupHitTest Ω (actualSpatialGroup ρ j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s
  let Q(e j:CantorLabel k):ℝ→ℝ≥0∞:=opened.indicator (V e j)
  have hV(e j:CantorLabel k):Measurable (V e j):=by
    have hg':Measurable (fun t:ℝ=>g ((old,w),(t,j))):=
      hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    let T(z:UnitInputState×SpatialPath 1):=fullGroupHitTest Ω (actualSpatialGroup ρ j)
      z.1.1 z.1.2 (fun t=>g ((old,w),(t,j))) z.2
    have hT:Measurable T:=fullGroupHitTest_joint_measurable hΩ
      (actualSpatialGroup_compact hρ hρ1 j).isClosed.measurableSet hg'
    let F(z:UnitInputState):=∫⁻p,T (z,p)∂wienerMeasure 1
    have hF:Measurable F:=hT.lintegral_prod_right'
    change Measurable (fun s=>∫⁻x,F (s,x)∂Kloc e s)
    exact hF.lintegral_kernel_prod_right'
  have hQ(e j:CantorLabel k):Measurable (Q e j):=(hV e j).indicator hOpen
  have hRow(s:ℝ):(∑e:CantorLabel k,listJointRowTest B ρ κ g (old,(s,e)) w)=
      ∑j:CantorLabel k,∑e:CantorLabel k,Q e j s := by
    calc
      _=∑e:CantorLabel k,opened.indicator (fun s=>∑j:CantorLabel k,V e j s) s:=
        sum_congr rfl (fun e _=>he s e)
      _=∑e:CantorLabel k,∑j:CantorLabel k,Q e j s:=
        sum_congr rfl (fun e _=>hInd s (V e))
      _=_:=sum_comm
  simp_rw [hRow]
  rw [lintegral_finsetSum _ (fun j _=>Finset.measurable_sum _ fun e _=>hQ e j)]
  have hOuter(j:CantorLabel k):(∫⁻s,∑e:CantorLabel k,Q e j s)=∑e:CantorLabel k,∫⁻s,Q e j s :=
    lintegral_finsetSum _ (fun e _=>hQ e j)
  simp_rw [hOuter]
  have hBound(j:CantorLabel k):
      (∑e:CantorLabel k,∫⁻s,opened.indicator (fun s=>∫⁻x,∫⁻p,fullGroupHitTest Ω (actualSpatialGroup ρ j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s) s)≤
        ∫⁻t,listJointRowMajorant B ((old,w),(t,j))*g ((old,w),(t,j)) := by
    have hg':Measurable (fun t:ℝ=>g ((old,w),(t,j))):=
      hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hF:Measurable (fun v:UnitInputState×SpatialPath 1=>fullGroupHitTest Ω (actualSpatialGroup ρ j)
      v.1.1 v.1.2 (fun t=>g ((old,w),(t,j))) v.2) :=
      fullGroupHitTest_joint_measurable hΩ (actualSpatialGroup_compact hρ hρ1 j).isClosed.measurableSet hg'
    have hEq(e:CantorLabel k):
        (∫⁻s,opened.indicator (fun s=>∫⁻x,∫⁻p,fullGroupHitTest Ω (actualSpatialGroup ρ j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s) s)=
        ∫⁻z,∫⁻p,fullGroupHitTest Ω (actualSpatialGroup ρ j) z.1 z.2 (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂fullUnitInput opened (Kloc e) := by
      rw [lintegral_indicator hOpen]
      unfold fullUnitInput
      rw [Measure.lintegral_compProd hF.lintegral_prod_right']
    simp_rw [hEq]
    change fullGroupUnitAction Ω (actualSpatialGroup ρ j) opened Kloc (fun t=>g ((old,w),(t,j)))≤_
    apply (actual_normalized_unit_row_global hK (N:=n+1) (by omega) hk hρ hSmall hSepρ W Kloc
      (fun e s=>hSupp (old,(s,e))) j hg').trans_eq
    apply lintegral_congr;intro t
    unfold listJointRowMajorant listJointAge
    rw [normalized_joint_age_eq_fixed B hB]
  apply (sum_le_sum fun j _=>hBound j).trans_eq
  have hTest(j:CantorLabel k):Measurable (fun t:ℝ=>listJointRowMajorant B ((old,w),(t,j))*g ((old,w),(t,j))):=
    hG0.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [←lintegral_finsetSum _ (fun j _=>hTest j)]

lemma actual_list_row_fiber_integral {O L W:Type*}
    [MeasurableSpace O][MeasurableSpace L][MeasurableSpace W]
    (μ:Measure O)(ν:Measure L)(ω:Measure W)[SFinite μ][SFinite ν][SFinite ω]
    {F:(O×L)×W→ℝ≥0∞}{G:(O×W)×L→ℝ≥0∞}(hF:Measurable F)(hG:Measurable G)
    (hBound:∀o w,(∫⁻l,F ((o,l),w)∂ν)≤∫⁻l,G ((o,w),l)∂ν):
    (∫⁻v,∫⁻w,F (v,w)∂ω∂μ.prod ν)≤∫⁻z,G z∂(μ.prod ω).prod ν := by
  rw [lintegral_prod _ hF.lintegral_prod_right'.aemeasurable,
    lintegral_prod _ hG.aemeasurable,lintegral_prod _ hG.lintegral_prod_right'.aemeasurable]
  apply lintegral_mono
  intro o
  let P(z:L×W):=( (o,z.1),z.2 )
  have hP:Measurable P:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
  let T:=F∘P
  have hT:Measurable T:=hF.comp hP
  change (∫⁻l,∫⁻w,T (l,w)∂ω∂ν)≤_
  rw [←lintegral_prod _ hT.aemeasurable,lintegral_prod_symm _ hT.aemeasurable]
  exact lintegral_mono (hBound o)

theorem actual_list_joint_row {K n k:ℕ}(hK:16≤K)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (ListInput n k) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:ListInput n k,∀ᵐx∂κ i,x∈actualSpatialGroup ρ i.2.2):
    (actualListJointTransport (2*K) ρ κ).fst≤
      (listOutputReference n k).withDensity (listJointRowMajorant (2*K)) := by
  let B:=2*K
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  apply Measure.le_intro
  intro S hS hSn
  let g:ListOutput n k→ℝ≥0∞:=S.indicator (fun _=>1)
  have hg:Measurable g:=measurable_const.indicator hS
  rw [←lintegral_indicator_one hS,←lintegral_indicator_one hS]
  change (∫⁻y,g y∂Measure.map Prod.fst (actualListJointTransport B ρ κ))≤
    ∫⁻y,g y∂(listOutputReference n k).withDensity (listJointRowMajorant B)
  rw [lintegral_map hg measurable_fst,lintegral_withDensity_eq_lintegral_mul _ (listJointRowMajorant_measurable B) hg]
  change (∫⁻z,(g∘Prod.fst) z∂actualListJointTransport B ρ κ)≤_
  rw [actualListJointTransport_integral B hρ hρ3 κ (hg.comp measurable_fst)]
  change (∫⁻i,∫⁻w,listJointRowTest B ρ κ g i w∂renewalClockMeasure∂listInputReference n k)≤_
  let F(v:ListInput n k×RenewalPhase):=listJointRowTest B ρ κ g v.1 v.2
  have hF:Measurable F:=listJointRowTest_measurable B hρ hρ3 κ hg
  let G(y:ListOutput n k):=listJointRowMajorant B y*g y
  have hG:Measurable G:=(listJointRowMajorant_measurable B).mul hg
  change (∫⁻v,∫⁻w,F (v,w)∂renewalClockMeasure∂(oldClockMeasure n).prod (volume.prod Measure.count))≤
    ∫⁻y,G y∂((oldClockMeasure n).prod renewalClockMeasure).prod (volume.prod Measure.count)
  apply actual_list_row_fiber_integral (oldClockMeasure n) (volume.prod (Measure.count:Measure (CantorLabel k))) renewalClockMeasure hF hG
  intro old w
  exact actual_list_joint_fixed_environment_row hK hk hρ hSmall hSepρ κ hSupp hg old w

end Caloric.Actual
