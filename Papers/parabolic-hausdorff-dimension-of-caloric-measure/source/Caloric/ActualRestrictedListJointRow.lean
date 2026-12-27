import Caloric.ActualRestrictedListJointColumn
import Caloric.ActualRestrictedNormalizedRowGlobal
import Caloric.ActualListJointRow

/-! Joint row domination for the genuine selected physical carrier. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

variable {E:Type*}[Fintype E][Nonempty E][MeasurableSpace E][DiscreteMeasurableSpace E]

def restrictedFixedOldLocation {n:ℕ}(κ:Kernel (RestrictedListInput n E) (Spatial 1))(old:ClockOld n)(e:E):
    Kernel ℝ (Spatial 1):=κ.comap (fun s=>(old,(s,e)))
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))

instance restrictedFixedOldLocation_markov {n:ℕ}(κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (old:ClockOld n)(e:E):IsMarkovKernel (restrictedFixedOldLocation κ old e):=by
  unfold restrictedFixedOldLocation;infer_instance

def restrictedListJointRowTest {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(κ:Kernel (RestrictedListInput n E) (Spatial 1))
    (g:RestrictedListOutput n E→ℝ≥0∞)(i:RestrictedListInput n E)(w:RenewalPhase):ℝ≥0∞:=
  ∫⁻x,∫⁻p,if (((i,w),x),p)∈restrictedSampleLive G B then g (restrictedSampleOutput G B (((i,w),x),p)) else 0∂wienerMeasure 1∂κ i

set_option maxHeartbeats 600000
lemma restrictedListJointRowTest_measurable {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(hρ:0<ρ)(hρ3:ρ≤1/3)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    {g:RestrictedListOutput n E→ℝ≥0∞}(hg:Measurable g):
    Measurable (fun v:RestrictedListInput n E×RenewalPhase=>restrictedListJointRowTest G B κ g v.1 v.2) := by
  let F(p:RestrictedListSample n E):=if p∈restrictedSampleLive G B then g (restrictedSampleOutput G B p) else 0
  have hF:Measurable F:=
    Measurable.ite (restrictedSampleLive_measurable G B) (hg.comp (restrictedSampleOutput_measurable G B hρ hρ3)) measurable_const
  let G(v:(RestrictedListInput n E×RenewalPhase)×Spatial 1):=∫⁻p,F (v,p)∂wienerMeasure 1
  have hG:Measurable G:=hF.lintegral_prod_right'
  let K:=restrictedLiftedLocation κ
  change Measurable (fun v:RestrictedListInput n E×RenewalPhase=>∫⁻x,G (v,x)∂K v)
  exact hG.lintegral_kernel_prod_right' 

/-- For a fixed old/new environment, literal physical output test
of the actual joint sample decomposes into the original true labels. -/
lemma restrictedListJointRowTest_fixed_environment {n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(B:ℕ)(hB:0<B)(hρ:0<ρ)(hρ3:ρ≤1/3)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (g:RestrictedListOutput n E→ℝ≥0∞)(hg:Measurable g)
    (old:ClockOld n)(w:RenewalPhase)(s:ℝ)(e:E):
    let W:=listPhaseAssembly (old,w)
    let Ω:=actualListDomain (G.carrier) (normalizedListLength B (n+1))
        (normalizedListOnset B (n+1)) W
    let K:=restrictedFixedOldLocation κ old e
    restrictedListJointRowTest G B κ g (old,(s,e)) w=
      if renewalActualOpenAt s w then
        ∑j:E,∫⁻x,∫⁻p,fullGroupHitTest Ω (G.group j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂K s
      else 0 := by
  dsimp
  let W:=listPhaseAssembly (old,w)
  let Ω:=actualListDomain (G.carrier) (normalizedListLength B (n+1)) (normalizedListOnset B (n+1)) W
  let K:=restrictedFixedOldLocation κ old e
  let i:RestrictedListInput n E:=(old,(s,e))
  have hC:IsCompact (G.carrier):=G.carrier_compact
  have hΩ:IsOpen Ω:=actualListDomain_open hC.isClosed _ _ W
  by_cases hw:renewalActualOpenAt s w
  · rw [if_pos hw]
    have he(x:Spatial 1)(p:SpatialPath 1):
        (if (((i,w),x),p)∈restrictedSampleLive G B then g (restrictedSampleOutput G B (((i,w),x),p)) else 0)=
          ∑j:E,fullGroupHitTest Ω (G.group j) s x (fun t=>g ((old,w),(t,j))) p := by
      classical
      let τ:=exitTime .forward Ω (x,timeMake s) p
      let y:=(exitPoint .forward Ω (x,timeMake s) p).1
      let e':=G.outputLabel y
      have hLive:(((i,w),x),p)∈restrictedSampleLive G B↔τ≠⊤ := by
        unfold restrictedSampleLive;change (renewalActualOpenAt s w∧τ≠⊤)↔_
        simp [hw]
      have hOut:restrictedSampleOutput G B (((i,w),x),p)=((old,w),(s+τ.toReal,e')):=rfl
      by_cases hfin:τ≠⊤
      · rw [if_pos (hLive.mpr hfin),hOut]
        have hy:y∈G.carrier:=(actualListContactPoint_closed hC.isClosed _ _ W ((x,timeMake s),p) hfin).1
        have he':y∈G.group e':=G.outputLabel_mem hy
        rw [sum_eq_single e']
        · unfold fullGroupHitTest;dsimp only;rw [if_pos ⟨hfin,he'⟩]
        · intro j hj hje
          unfold fullGroupHitTest
          dsimp only
          rw [if_neg (fun h=>Set.disjoint_left.mp (G.group_disjoint hρ hρ3 hje) h.2 he')]
        · simp
      · rw [if_neg (fun h=>hfin (hLive.mp h))]
        symm
        apply sum_eq_zero
        intro j hj
        unfold fullGroupHitTest
        dsimp only
        exact if_neg (fun h=>hfin h.1)
    let T(j:E)(z:Spatial 1×SpatialPath 1):ℝ≥0∞:=
      fullGroupHitTest Ω (G.group j) s z.1 (fun t=>g ((old,w),(t,j))) z.2
    have hg'(j:E):Measurable (fun t:ℝ=>g ((old,w),(t,j))):=
      hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hT(j:E):Measurable (T j):=by
      let J(z:Spatial 1×SpatialPath 1):UnitInputState×SpatialPath 1:=((s,z.1),z.2)
      have hJ:Measurable J:=(measurable_const.prodMk measurable_fst).prodMk measurable_snd
      let F(v:UnitInputState×SpatialPath 1):=fullGroupHitTest Ω (G.group j) v.1.1 v.1.2 (fun t=>g ((old,w),(t,j))) v.2
      have hF:Measurable F:=fullGroupHitTest_joint_measurable hΩ
         (G.compact j).isClosed.measurableSet (hg' j)
      change Measurable (F∘J)
      exact hF.comp hJ
    let U(j:E)(x:Spatial 1):ℝ≥0∞:=∫⁻p,T j (x,p)∂wienerMeasure 1
    have hU(j:E):Measurable (U j):=(hT j).lintegral_prod_right'
    have hPath(x:Spatial 1)(j:E):Measurable (fun p:SpatialPath 1=>T j (x,p)):=
      fullGroupHitTest_fixed_measurable hΩ (G.compact j).isClosed.measurableSet s x (hg' j)
    have hInner(x:Spatial 1):
        (∫⁻p,if (((i,w),x),p)∈restrictedSampleLive G B then g (restrictedSampleOutput G B (((i,w),x),p)) else 0∂wienerMeasure 1)=
          ∑j:E,U j x :=by
      simp_rw [he]
      change (∫⁻p,∑j:E,T j (x,p)∂wienerMeasure 1)=_
      rw [lintegral_finsetSum _ (fun j _=>hPath x j)]
    change (∫⁻x,∫⁻p,if (((i,w),x),p)∈restrictedSampleLive G B then g (restrictedSampleOutput G B (((i,w),x),p)) else 0∂wienerMeasure 1∂κ i)=
      ∑j:E,∫⁻x,U j x∂κ i
    simp_rw [hInner]
    exact lintegral_finsetSum _ (fun j _=>hU j)
  · rw [if_neg hw]
    change (∫⁻x,∫⁻p,if (((i,w),x),p)∈restrictedSampleLive G B then g (restrictedSampleOutput G B (((i,w),x),p)) else 0∂wienerMeasure 1∂κ i)=0
    have he(x:Spatial 1)(p:SpatialPath 1):(((i,w),x),p)∉restrictedSampleLive G B:=fun h=>hw h.1
    simp_rw [if_neg (he _ _),lintegral_zero]

/-- Complete actual row bound after integrating the real input time
and finite input labels in a fixed environment. -/
theorem actual_restricted_list_joint_fixed_environment_row {K n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(hK:16≤K)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2)
    {g:RestrictedListOutput n E→ℝ≥0∞}(hg:Measurable g)(old:ClockOld n)(w:RenewalPhase):
    (∫⁻z:ℝ×E,restrictedListJointRowTest G (2*K) κ g (old,z) w∂(volume.prod Measure.count))≤
      ∫⁻z:ℝ×E,restrictedJointRowMajorant (2*K) ((old,w),z)*g ((old,w),z)∂(volume.prod Measure.count) := by
  let B:=2*K
  let W:=listPhaseAssembly (old,w)
  let len:=normalizedListLength B (n+1)
  let u:=normalizedListOnset B (n+1) W
  let Ω:=actualListDomain (G.carrier) len (normalizedListOnset B (n+1)) W
  let opened:=normalizedNewestOpen (B:=B) (N:=n+1) (by omega) W
  let L:=√(normalizedListScale B (n+1):ℝ)
  let Kloc(e:E):=restrictedFixedOldLocation κ old e
  have hB:1≤B:=by unfold B;omega
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  have hρ1:ρ<1:=by linarith
  have hΩ:IsOpen Ω:=actualListDomain_open (G.carrier_compact).isClosed len _ W
  have hOpen:MeasurableSet opened:=normalizedNewestOpen_measurable (by omega) W
  have hOpenEq(s:ℝ):s∈opened↔renewalActualOpenAt s w:=by
    have hN:=normalizedList_newest_open (B:=B) (by omega) (by omega) W s
    have hNew:W (listNewest (N:=n+1) (by omega))=w:=listPhaseAssembly_newest (old,w)
    rw [hNew] at hN
    exact hN
  let P(z:ℝ×E):RestrictedListInput n E×RenewalPhase:=((old,z),w)
  have hP:Measurable P:=(measurable_const.prodMk measurable_id).prodMk measurable_const
  let F(v:RestrictedListInput n E×RenewalPhase):=restrictedListJointRowTest G B κ g v.1 v.2
  have hF:Measurable F:=restrictedListJointRowTest_measurable G B hρ hρ3 κ hg
  have hM:Measurable (F∘P):=hF.comp hP
  let J(z:ℝ×E):RestrictedListOutput n E:=((old,w),z)
  have hJ:Measurable J:=measurable_const.prodMk measurable_id
  let R(y:RestrictedListOutput n E):=restrictedJointRowMajorant B y*g y
  have hG0:Measurable R:=(restrictedJointRowMajorant_measurable B).mul hg
  have hG:Measurable (R∘J):=hG0.comp hJ
  change (∫⁻z,(F∘P) z∂(volume.prod Measure.count))≤∫⁻z,(R∘J) z∂(volume.prod Measure.count)

  rw [lintegral_prod _ hM.aemeasurable,lintegral_prod _ hG.aemeasurable]
  change (∫⁻s,∫⁻e,restrictedListJointRowTest G B κ g (old,(s,e)) w∂Measure.count)≤
    ∫⁻t,∫⁻j,restrictedJointRowMajorant B ((old,w),(t,j))*g ((old,w),(t,j))∂Measure.count
  simp_rw [lintegral_count,tsum_fintype]
  have he(s:ℝ)(e:E):restrictedListJointRowTest G B κ g (old,(s,e)) w=
      opened.indicator (fun s=>∑j:E,∫⁻x,∫⁻p,fullGroupHitTest Ω (G.group j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s) s := by
    rw [restrictedListJointRowTest_fixed_environment G B (by omega) hρ hρ3 κ g hg old w s e]
    simp only [←hOpenEq,indicator]
    rfl
  have hInd(s:ℝ)(F:E→ℝ→ℝ≥0∞):
      opened.indicator (fun s=>∑j:E,F j s) s=∑j:E,opened.indicator (F j) s:=by
    by_cases hs:s∈opened <;> simp [Set.indicator,hs]
  let V(e j:E)(s:ℝ):ℝ≥0∞:=∫⁻x,∫⁻p,
    fullGroupHitTest Ω (G.group j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s
  let Q(e j:E):ℝ→ℝ≥0∞:=opened.indicator (V e j)
  have hV(e j:E):Measurable (V e j):=by
    have hg':Measurable (fun t:ℝ=>g ((old,w),(t,j))):=
      hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    let T(z:UnitInputState×SpatialPath 1):=fullGroupHitTest Ω (G.group j)
      z.1.1 z.1.2 (fun t=>g ((old,w),(t,j))) z.2
    have hT:Measurable T:=fullGroupHitTest_joint_measurable hΩ
      (G.compact j).isClosed.measurableSet hg'
    let F(z:UnitInputState):=∫⁻p,T (z,p)∂wienerMeasure 1
    have hF:Measurable F:=hT.lintegral_prod_right'
    change Measurable (fun s=>∫⁻x,F (s,x)∂Kloc e s)
    exact hF.lintegral_kernel_prod_right'
  have hQ(e j:E):Measurable (Q e j):=(hV e j).indicator hOpen
  have hRow(s:ℝ):(∑e:E,restrictedListJointRowTest G B κ g (old,(s,e)) w)=
      ∑j:E,∑e:E,Q e j s := by
    calc
      _=∑e:E,opened.indicator (fun s=>∑j:E,V e j s) s:=
        sum_congr rfl (fun e _=>he s e)
      _=∑e:E,∑j:E,Q e j s:=
        sum_congr rfl (fun e _=>hInd s (V e))
      _=_:=sum_comm
  simp_rw [hRow]
  rw [lintegral_finsetSum _ (fun j _=>Finset.measurable_sum _ fun e _=>hQ e j)]
  have hOuter(j:E):(∫⁻s,∑e:E,Q e j s)=∑e:E,∫⁻s,Q e j s :=
    lintegral_finsetSum _ (fun e _=>hQ e j)
  simp_rw [hOuter]
  have hBound(j:E):
      (∑e:E,∫⁻s,opened.indicator (fun s=>∫⁻x,∫⁻p,fullGroupHitTest Ω (G.group j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s) s)≤
        ∫⁻t,restrictedJointRowMajorant B ((old,w),(t,j))*g ((old,w),(t,j)) := by
    have hg':Measurable (fun t:ℝ=>g ((old,w),(t,j))):=
      hg.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hF:Measurable (fun v:UnitInputState×SpatialPath 1=>fullGroupHitTest Ω (G.group j)
      v.1.1 v.1.2 (fun t=>g ((old,w),(t,j))) v.2) :=
      fullGroupHitTest_joint_measurable hΩ (G.compact j).isClosed.measurableSet hg'
    have hEq(e:E):
        (∫⁻s,opened.indicator (fun s=>∫⁻x,∫⁻p,fullGroupHitTest Ω (G.group j) s x (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂Kloc e s) s)=
        ∫⁻z,∫⁻p,fullGroupHitTest Ω (G.group j) z.1 z.2 (fun t=>g ((old,w),(t,j))) p∂wienerMeasure 1∂fullUnitInput opened (Kloc e) := by
      rw [lintegral_indicator hOpen]
      unfold fullUnitInput
      rw [Measure.lintegral_compProd hF.lintegral_prod_right']
    simp_rw [hEq]
    change restrictedFullGroupUnitAction Ω (G.group j) opened Kloc (fun t=>g ((old,w),(t,j)))≤_
    apply (actual_restricted_normalized_unit_row_global G hK (N:=n+1) (by omega) hk hρ hSmall hSepρ W Kloc
      (fun e s=>hSupp (old,(s,e))) j hg').trans_eq
    apply lintegral_congr;intro t
    unfold restrictedJointRowMajorant restrictedJointAge
    rw [normalized_joint_age_eq_fixed B hB]
  apply (sum_le_sum fun j _=>hBound j).trans_eq
  have hTest(j:E):Measurable (fun t:ℝ=>restrictedJointRowMajorant B ((old,w),(t,j))*g ((old,w),(t,j))):=
    hG0.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  rw [←lintegral_finsetSum _ (fun j _=>hTest j)]

theorem actual_restricted_list_joint_row {K n k:ℕ}{ρ:ℝ}(G:ActualRestrictedGroups k ρ E)(hK:16≤K)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (κ:Kernel (RestrictedListInput n E) (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀i:RestrictedListInput n E,∀ᵐx∂κ i,x∈G.group i.2.2):
    (actualRestrictedListJointTransport G (2*K) κ).fst≤
      (restrictedListOutputReference n E).withDensity (restrictedJointRowMajorant (2*K)) := by
  let B:=2*K
  have hρ3:ρ≤1/3:=by norm_num at hSmall;linarith
  apply Measure.le_intro
  intro S hS hSn
  let g:RestrictedListOutput n E→ℝ≥0∞:=S.indicator (fun _=>1)
  have hg:Measurable g:=measurable_const.indicator hS
  rw [←lintegral_indicator_one hS,←lintegral_indicator_one hS]
  change (∫⁻y,g y∂Measure.map Prod.fst (actualRestrictedListJointTransport G B κ))≤
    ∫⁻y,g y∂(restrictedListOutputReference n E).withDensity (restrictedJointRowMajorant B)
  rw [lintegral_map hg measurable_fst,lintegral_withDensity_eq_lintegral_mul _ (restrictedJointRowMajorant_measurable B) hg]
  change (∫⁻z,(g∘Prod.fst) z∂actualRestrictedListJointTransport G B κ)≤_
  rw [actualRestrictedListJointTransport_integral G B hρ hρ3 κ (hg.comp measurable_fst)]
  change (∫⁻i,∫⁻w,restrictedListJointRowTest G B κ g i w∂renewalClockMeasure∂restrictedListInputReference n E)≤_
  let F(v:RestrictedListInput n E×RenewalPhase):=restrictedListJointRowTest G B κ g v.1 v.2
  have hF:Measurable F:=restrictedListJointRowTest_measurable G B hρ hρ3 κ hg
  let R(y:RestrictedListOutput n E):=restrictedJointRowMajorant B y*g y
  have hG:Measurable R:=(restrictedJointRowMajorant_measurable B).mul hg
  change (∫⁻v,∫⁻w,F (v,w)∂renewalClockMeasure∂(oldClockMeasure n).prod (volume.prod Measure.count))≤
    ∫⁻y,R y∂((oldClockMeasure n).prod renewalClockMeasure).prod (volume.prod Measure.count)
  apply actual_list_row_fiber_integral (oldClockMeasure n) (volume.prod (Measure.count:Measure (E))) renewalClockMeasure hF hG
  intro old w
  exact actual_restricted_list_joint_fixed_environment_row G hK hk hρ hSmall hSepρ κ hSupp hg old w

end Caloric.Actual
