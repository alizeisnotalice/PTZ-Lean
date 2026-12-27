import PlanarFourier.OSTEnergyPacking
import PlanarFourier.OSTDensitySelection
import PlanarFourier.OSTStageOutput
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Exact recovered source body: PlanarFourier.OSTAssignedForest -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Assign every genuinely covered removed tile to one actual top,
once and only once. No double counting from overlapping full trees. -/
theorem assign_removed_tiles {ρ:TreeClass}(S A:Finset (MultiTile ρ))(T:Finset TreeTop)
    (hA:A⊆S)(hcover:∀ P∈A,∃ U∈T,P∈fullTree S U):
    ∃ B:TreeTop→Finset (MultiTile ρ),(∀ U∈T,B U⊆fullTree S U) ∧
      (∀ U∈T,B U⊆A) ∧
      (∀ {N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ),
        stageOutput A ξ a c x=∑ U∈T,stageOutput (B U) ξ a c x):=by
  classical
  let pick (P:MultiTile ρ):TreeTop:=if hP:P∈A then Classical.choose (hcover P hP) else ⟨⟨0,0⟩,0⟩
  let B (U:TreeTop):Finset (MultiTile ρ):=A.filter (fun P=>pick P=U)
  have hp (P:MultiTile ρ)(hP:P∈A):pick P∈T ∧ P∈fullTree S (pick P):=by
    unfold pick
    rw [dif_pos hP]
    exact Classical.choose_spec (hcover P hP)
  refine ⟨B,?_,fun U hU=>filter_subset _ _,?_⟩
  · intro U hU P hP
    obtain ⟨hh,he⟩:=mem_filter.mp hP
    exact he ▸ (hp P hh).2
  · intro N ξ a c x
    unfold stageOutput B
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun P hP=>(hp P hP).1) _

/-- This is the exact single-tree analytic interface already
proved independently by the partner in the prior full kernel run.
The reconstruction must discharge it by the new actual §5 proof;
its declaration alone is not a completed endpoint. -/
def verifiedTreeL1Endpoint (q r:ℝ):Prop:=
  ∃ C:ℝ,0<C∧∀ ρ:TreeClass,∀ S B:Finset (MultiTile ρ),∀ T:TreeTop,∀ M:ℤ,
    separated S→T.admissible M→(∀ P∈S,P.bounded M)→B⊆fullTree S T→
    ∀ {N:ℕ}(E:Set ℝ),MeasurableSet E→∀ ξ:Fin (N+1)→ℝ→ℝ,∀ a:Fin N→ℝ→ℂ,
    (∀ i,Measurable (ξ i))→(∀ i,Measurable (a i))→
    (∀ x,StrictMono (fun i=>ξ i x))→(∀ x,∑ i:Fin N,‖a i x‖^q≤1)→
    ∀ μ e:ℝ,0≤μ→0≤e→cutoffDensityBound S M E ξ a q (μ^q)→
    ∀ c:MultiTile ρ→ℂ,energyBound S M (fun P=>‖c P‖^2) e→
      (∫⁻ x in E,ENNReal.ofReal ‖stageOutput B ξ a c x‖)≤ENNReal.ofReal (C*e*μ*T.len)

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTStageStep -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped Classical ENNReal BigOperators
noncomputable section

lemma list_toFinset_sum_le {α:Type*}[DecidableEq α](L:List α)(f:α→ℝ)(hf:∀a,0≤f a):
    ∑ a∈L.toFinset,f a≤(L.map f).sum:=by
  induction L with
  | nil=>simp
  | cons a L ih=>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    by_cases h:a∈L.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (le_add_of_nonneg_left (hf a))
    · rw [sum_insert h]
      exact add_le_add_left ih _

def energyTopSet {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop)):Finset TreeTop:=
  (B.map ForestStep.top).toFinset

lemma energyTopSet_length {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop)):
    (∑ T∈energyTopSet B,ENNReal.ofReal T.len)≤ENNReal.ofReal (forestLength B):=by
  have h:=list_toFinset_sum_le (B.map ForestStep.top) TreeTop.len (fun T=>T.len_pos.le)
  have hh:=ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_sum_of_nonneg (fun T _=>T.len_pos.le),List.map_map] at hh
  exact hh

lemma energyRemoved_covered {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    {P:MultiTile ρ}(hP:P∈forestRemoved B):
    ∃ T∈energyTopSet B,P∈fullTree S T:=by
  obtain ⟨a,ha,hP⟩:=(mem_forestRemoved B P).mp hP
  have hdata:=h.1 a ha
  exact ⟨a.top,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩),
    mem_fullTree.mpr ⟨hdata.2.2.2.1 hP,hdata.2.2.2.2.2.2 P hP⟩⟩

lemma energyTopSet_admissible {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (T:TreeTop)(hT:T∈energyTopSet B):T.admissible M:=by
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hT)
  exact (h.1 a ha).1

lemma finset_union_ENNReal_sum_le {α:Type*}[DecidableEq α](A B:Finset α)(f:α→ℝ≥0∞):
    ∑ a∈A∪B,f a≤(∑ a∈A,f a)+(∑ a∈B,f a):=by
  have he:(∑ a∈A∪B,f a)+(∑ a∈A∩B,f a)=(∑ a∈A,f a)+(∑ a∈B,f a):=Finset.sum_union_inter
  rw [←he]
  exact le_add_of_nonneg_right (zero_le _)

lemma stageOutput_partition {ρ:TreeClass}{N:ℕ}(S R:Finset (MultiTile ρ))
    (h:R⊆S)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(c:MultiTile ρ→ℂ)(x:ℝ):
    stageOutput S ξ a c x=stageOutput (S\R) ξ a c x+stageOutput R ξ a c x:=by
  have he:(S\R)∪R=S:=sdiff_union_of_subset h
  calc
    stageOutput S ξ a c x=stageOutput ((S\R)∪R) ξ a c x:=
      congrArg (fun V=>stageOutput V ξ a c x) he.symm
    _=_:=stageOutput_union _ _ ξ a c Finset.sdiff_disjoint x

/-- Apply the genuine independently proved tree L¹ estimate to
a family of actual removed tiles exactly once. -/
theorem actual_covered_tree_L1 {q C:ℝ}
    (hTree:∀ρ:TreeClass,∀S B:Finset (MultiTile ρ),∀T:TreeTop,∀M:ℤ,
      separated S→T.admissible M→(∀P∈S,P.bounded M)→B⊆fullTree S T→
      ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ μ e:ℝ,0≤μ→0≤e→cutoffDensityBound S M E ξ a q (μ^q)→
      ∀c:MultiTile ρ→ℂ,energyBound S M (fun P=>‖c P‖^2) e→
      (∫⁻ x in E,ENNReal.ofReal ‖stageOutput B ξ a c x‖)≤ENNReal.ofReal (C*e*μ*T.len))
    (hC:0<C){ρ:TreeClass}{N:ℕ}(S A:Finset (MultiTile ρ))(M:ℤ)
    (hS:separated S)(hB:∀P∈S,P.bounded M)(hA:A⊆S)(U:Finset TreeTop)
    (hAdm:∀T∈U,T.admissible M)(hCover:∀P∈A,∃T∈U,P∈fullTree S T)
    (E:Set ℝ)(hE:MeasurableSet E)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hInc:∀x,StrictMono (fun i=>ξ i x))(hBudget:∀x,∑i:Fin N,‖a i x‖^q≤1)
    (μ e:ℝ)(hμ:0≤μ)(he:0≤e)(hD:cutoffDensityBound S M E ξ a q (μ^q))
    (c:MultiTile ρ→ℂ)(hEn:energyBound S M (fun P=>‖c P‖^2) e):
    (∫⁻ x in E,ENNReal.ofReal ‖stageOutput A ξ a c x‖)≤
      ENNReal.ofReal (C*e*μ)*(∑ T∈U,ENNReal.ofReal T.len):=by
  obtain ⟨V,hV,hVA,hSum⟩:=assign_removed_tiles S A U hA hCover
  have hpoint(x:ℝ):ENNReal.ofReal ‖stageOutput A ξ a c x‖≤
      ∑ T∈U,ENNReal.ofReal ‖stageOutput (V T) ξ a c x‖:=by
    rw [hSum ξ a c x,←ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
  calc
    _≤∫⁻ x in E,∑ T∈U,ENNReal.ofReal ‖stageOutput (V T) ξ a c x‖:=lintegral_mono hpoint
    _≤∑ T∈U,ENNReal.ofReal (C*e*μ*T.len):=by
      rw [lintegral_finset_sum]
      · exact sum_le_sum (fun T hT=>hTree ρ S (V T) T M hS (hAdm T hT) hB (hV T hT)
          E hE ξ a hξ ha hInc hBudget μ e hμ he hD c hEn)
      · intro T hT
        exact ENNReal.measurable_ofReal.comp ((stageOutput_measurable (V T) ξ a c hξ ha).norm)
    _=_:=by simp_rw [ENNReal.ofReal_mul (by positivity:0≤C*e*μ)];rw [←Finset.mul_sum]

/-- One exact stage of simultaneous *actual* density and energy
lowering. The extra length cost appears only when the energy cap
must actually be reduced. -/
theorem actual_stage_step {q r:ℝ}(hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀P∈S,P.bounded M)→(∀P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀μ d e e':ℝ,0≤μ→0<d→0<e→e/2≤e'→e'≤e→
      cutoffDensityBound S M E ξ a q (μ^q)→∀f:TimeL2,
      energyBound S M (fun P=>‖packetCoefficient f P‖^2) e→
      ∃R⊆S,cutoffDensityBound R M E ξ a q d∧
        energyBound R M (fun P=>‖packetCoefficient f P‖^2) e'∧
        (∫⁻ x in E,ENNReal.ofReal ‖stageOutput (S\R) ξ a (packetCoefficient f) x‖)≤
          ENNReal.ofReal (C*e*μ)*
           ((24576:ℝ≥0∞)*(ENNReal.ofReal d)⁻¹*volume E+
            if e'=e then 0 else ENNReal.ofReal (16*EnergyPackingConst (Classical.choose exists_gram_decay)*‖f‖^2/e^2)):=by
  obtain ⟨C,hC,H⟩:=hTree
  refine ⟨C,hC,fun ρ S M L hS hB hL N E hE ξ a hξ ha hInc hBudget μ d e e' hμ hd he he' he'le hD f hEn=>?_⟩
  obtain ⟨A,hAdmA,hLenA,hDen⟩:=actual_density_selection S L M E ξ a q d hL hB hξ ha hBudget hd
  let S0:=densityResidual S A
  have hS0:S0⊆S:=densityResidual_subset S A
  have hSep0:separated S0:=fun P hP Q hQ=>hS P (hS0 hP) Q (hS0 hQ)
  have hEn0:=energyBound_subset hS0 (fun P=>sq_nonneg _) hEn
  by_cases hEq:e'=e
  · refine ⟨S0,hS0,hDen,by simpa only [hEq] using hEn0,?_⟩
    have hCover(P:MultiTile ρ)(hP:P∈S\S0):∃T∈densityTopSet A,P∈fullTree S T:=
      densityRemoved_covered (mem_sdiff.mp hP).1 (mem_sdiff.mp hP).2
    have hh:=actual_covered_tree_L1 H hC S (S\S0) M hS hB sdiff_subset (densityTopSet A) hAdmA hCover
      E hE ξ a hξ ha hInc hBudget μ e hμ he.le hD (packetCoefficient f) hEn
    rw [if_pos hEq,add_zero]
    exact hh.trans (mul_le_mul_left' hLenA _)
  · obtain ⟨F,hF,hLenF,hStop⟩:=actual_energy_selection S0 L M f e he hSep0
      (fun P hP=>hL P (hS0 hP)) (fun P hP=>hB P (hS0 hP)) hEn0
    let R:=S0\forestRemoved F
    let U:=densityTopSet A∪energyTopSet F
    have hRS:R⊆S:=sdiff_subset.trans hS0
    have hU(T:TreeTop)(hT:T∈U):T.admissible M:=by
      rcases Finset.mem_union.mp hT with hT|hT
      · exact hAdmA T hT
      · exact energyTopSet_admissible hF T hT
    have hCover(P:MultiTile ρ)(hP:P∈S\R):∃T∈U,P∈fullTree S T:=by
      by_cases hp:P∈S0
      · have hpF:P∈forestRemoved F:=by
          by_contra hh
          exact (mem_sdiff.mp hP).2 (mem_sdiff.mpr ⟨hp,hh⟩)
        obtain ⟨T,hT,hPT⟩:=energyRemoved_covered hF hpF
        exact ⟨T,Finset.mem_union.mpr (Or.inr hT),fullTree_subset hS0 _ hPT⟩
      · obtain ⟨T,hT,hPT⟩:=densityRemoved_covered (mem_sdiff.mp hP).1 hp
        exact ⟨T,Finset.mem_union.mpr (Or.inl hT),hPT⟩
    have hLength:(∑T∈U,ENNReal.ofReal T.len)≤
        (24576:ℝ≥0∞)*(ENNReal.ofReal d)⁻¹*volume E+
        ENNReal.ofReal (16*EnergyPackingConst (Classical.choose exists_gram_decay)*‖f‖^2/e^2):=
      (finset_union_ENNReal_sum_le _ _ _).trans
        (add_le_add hLenA ((energyTopSet_length F).trans (ENNReal.ofReal_le_ofReal hLenF)))
    refine ⟨R,hRS,cutoffDensityBound_subset sdiff_subset hDen,
      energyBound_threshold_mono (by positivity :0≤e/2) he' hStop,?_⟩
    have hh:=actual_covered_tree_L1 H hC S (S\R) M hS hB sdiff_subset U hU hCover
      E hE ξ a hξ ha hInc hBudget μ e hμ he.le hD (packetCoefficient f) hEn
    rw [if_neg hEq]
    exact hh.trans (mul_le_mul_left' hLength _)

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTStageNumerics -/
namespace PlanarFourier.OST
open Real Filter
open scoped BigOperators Topology
noncomputable section

def stageTheta (r:ℝ):ℝ:=(1+2/r)/2
def stageAlpha (r:ℝ):ℝ:=stageTheta r/2
def stageRatio (r:ℝ):ℝ:=(2:ℝ)^(1/r-stageTheta r/2)

lemma stageTheta_range {r:ℝ}(hr:2<r):2/r<stageTheta r∧stageTheta r<1:=by
  have h:2/r<1 := (div_lt_one (by linarith)).mpr hr
  unfold stageTheta
  constructor <;> linarith
lemma stageAlpha_range {r:ℝ}(hr:2<r):0<stageAlpha r∧stageAlpha r<1/2:=by
  have h:=stageTheta_range hr
  have hp:0<2/r:=div_pos (by norm_num) (by linarith)
  unfold stageAlpha
  constructor <;> linarith [h.1,h.2]
lemma stageRatio_range {r:ℝ}(hr:2<r):0<stageRatio r∧stageRatio r<1:=by
  unfold stageRatio
  refine ⟨by positivity,?_⟩
  calc
    _<(2:ℝ)^(0:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
      have hθ:2/r<stageTheta r:=(stageTheta_range hr).1
      have he:2/r=2*(1/r):=by ring
      linarith only [hθ,he])
    _=1:=Real.rpow_zero _

lemma min_geometric_le {A B θ:ℝ}(hA:0<A)(hB:0<B)(hθ:0≤θ)(hθ1:θ≤1):
    min A B≤A^(1-θ)*B^θ:=by
  by_cases h:A≤B
  · rw [min_eq_left h]
    calc
      A=A^(1-θ)*A^θ:=by rw [←rpow_add hA,sub_add_cancel,rpow_one]
      _≤_:=mul_le_mul_of_nonneg_left (rpow_le_rpow hA.le h hθ) (rpow_nonneg hA.le _)
  · rw [min_eq_right (le_of_not_ge h)]
    calc
      B=B^(1-θ)*B^θ:=by rw [←rpow_add hB,sub_add_cancel,rpow_one]
      _≤_:=mul_le_mul_of_nonneg_right (rpow_le_rpow hB.le (le_of_not_ge h) (sub_nonneg.mpr hθ1)) (rpow_nonneg hB.le _)

def stageWeight (r A B:ℝ)(j:ℕ):ℝ:=
  (2:ℝ)^((j:ℝ)/r)*min A (B*(2:ℝ)^(-(j:ℝ)/2))

/-- Real geometric stage series: no BMO multiplicity result is
needed for this p≈2 range. Two actual restricted exponents come from
choosing a strictly intermediate θ∈(2/r,1). -/
theorem stage_geometric_bound {r A B:ℝ}(hr:2<r)(hA:0<A)(hB:0<B)(J:Finset ℕ):
    ∑ j∈J,stageWeight r A B j≤
      A^(1-stageTheta r)*B^(stageTheta r)/(1-stageRatio r):=by
  have hθ:=stageTheta_range hr
  have hθ0:0<stageTheta r:=(div_pos (by norm_num:0<(2:ℝ)) (show 0<r by linarith)).trans hθ.1
  let ρ:=stageRatio r
  have hρ:=stageRatio_range hr
  let H:=A^(1-stageTheta r)*B^(stageTheta r)
  have hH:0≤H:=by unfold H;positivity
  have hterm (j:ℕ):stageWeight r A B j≤H*ρ^j:=by
    unfold stageWeight
    refine (mul_le_mul_of_nonneg_left (min_geometric_le hA (by positivity) hθ0.le hθ.2.le) (by positivity)).trans_eq ?_
    have hp:(B*(2:ℝ)^(-(j:ℝ)/2))^(stageTheta r)=
        B^(stageTheta r)*(2:ℝ)^(-(j:ℝ)/2*stageTheta r):=by
      rw [Real.mul_rpow hB.le (by positivity),←Real.rpow_mul (by norm_num)]
    have hρp:ρ^j=(2:ℝ)^((1/r-stageTheta r/2)*(j:ℝ)):=by
      unfold ρ stageRatio
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
    rw [hp,hρp]
    unfold H
    calc
      _=A^(1-stageTheta r)*B^stageTheta r*((2:ℝ)^((j:ℝ)/r)*(2:ℝ)^(-(j:ℝ)/2*stageTheta r)):=by ring
      _=_:=by
        rw [←Real.rpow_add (by norm_num)]
        have he:(j:ℝ)/r+(-(j:ℝ)/2*stageTheta r)=(1/r-stageTheta r/2)*(j:ℝ):=by ring
        rw [he]
  calc
    _≤∑ j∈J,H*ρ^j:=Finset.sum_le_sum (fun j _=>hterm j)
    _≤H*(∑' j:ℕ,ρ^j):=by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hρ.1.le hρ.2).sum_le_tsum _ (fun n _=>pow_nonneg hρ.1.le n)) hH
    _=_:=by rw [tsum_geometric_of_lt_one hρ.1.le hρ.2];unfold H;rw [div_eq_mul_inv]

lemma stage_small_power {r m:ℝ}(hr:2<r)(hm:0<m)(hm1:m≤1):
    m^(1-1/r)≤m^(1-stageAlpha r):=by
  have hθ:=stageTheta_range hr
  exact Real.rpow_le_rpow_of_exponent_ge hm hm1 (by
    unfold stageAlpha
    have hEq:2/r=2*(1/r):=by ring
    linarith only [hθ.1,hEq])

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTStageSchedule -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Filter
open scoped Classical ENNReal BigOperators Topology
noncomputable section

def densityStage (D:ℝ)(j:ℕ):ℝ:=D*(2:ℝ)^(-(j:ℝ))
def muStage (q D:ℝ)(j:ℕ):ℝ:=(densityStage D j)^(1/q)
def energyStage (A B:ℝ)(j:ℕ):ℝ:=min A (B*(2:ℝ)^(-(j:ℝ)/2))

lemma densityStage_pos {D:ℝ}(hD:0<D)(j:ℕ):0<densityStage D j:=by unfold densityStage;positivity
lemma muStage_pos {q D:ℝ}(hD:0<D)(j:ℕ):0<muStage q D j:=by unfold muStage;exact Real.rpow_pos_of_pos (densityStage_pos hD j) _
lemma muStage_power {q D:ℝ}(hq:0<q)(hD:0<D)(j:ℕ):(muStage q D j)^q=densityStage D j:=by
  unfold muStage
  rw [←Real.rpow_mul (densityStage_pos hD j).le,show (1/q)*q=1 by field_simp [hq.ne'],Real.rpow_one]
lemma energyStage_pos {A B:ℝ}(hA:0<A)(hB:0<B)(j:ℕ):0<energyStage A B j:=by unfold energyStage;exact lt_min hA (by positivity)
lemma energyStage_initial {A B:ℝ}(h:A≤B):energyStage A B 0=A:=by unfold energyStage;simp [min_eq_left h]
lemma energyStage_next_le {A B:ℝ}(hB:0≤B)(j:ℕ):energyStage A B (j+1)≤energyStage A B j:=by
  unfold energyStage
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith)) hB)
lemma energyStage_half_le_next {A B:ℝ}(hA:0<A)(hB:0<B)(j:ℕ):
    energyStage A B j/2≤energyStage A B (j+1):=by
  unfold energyStage
  apply le_min
  · exact (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)).trans (by linarith)
  · refine (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans ?_
    have h: (2:ℝ)^(-(j:ℝ)/2)/2≤(2:ℝ)^(-((j+1:ℕ):ℝ)/2):=by
      calc
        _=(2:ℝ)^(-(j:ℝ)/2)*(2:ℝ)^(-1:ℝ):=by rw [Real.rpow_neg_one,div_eq_mul_inv]
        _=(2:ℝ)^(-(j:ℝ)/2-1):=by rw [←Real.rpow_add (by norm_num)] <;> congr 1 <;> ring
        _≤_:=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast;linarith)
    linarith [mul_le_mul_of_nonneg_left h hB.le]
lemma energyStage_packing_lower {A B:ℝ}(hA:0<A)(hB:0<B)(j:ℕ)
    (hne:energyStage A B (j+1)≠energyStage A B j):
    B*(2:ℝ)^(-((j+1:ℕ):ℝ)/2)≤energyStage A B j:=by
  have hle:=energyStage_next_le (A:=A) hB.le j
  have hstrict:=lt_of_le_of_ne hle hne
  have hcap:energyStage A B (j+1)<A:=hstrict.trans_le (min_le_left _ _)
  have he:energyStage A B (j+1)=B*(2:ℝ)^(-((j+1:ℕ):ℝ)/2):=by
    unfold energyStage at hcap ⊢
    by_cases h:A≤B*(2:ℝ)^(-((j+1:ℕ):ℝ)/2)
    · rw [min_eq_left h] at hcap;exact (lt_irrefl A hcap).elim
    · exact min_eq_right (le_of_not_ge h)
  rw [←he]
  exact hle

lemma stage_energy_tendsto_zero {A B:ℝ}(hA:0<A)(hB:0<B):
    Tendsto (energyStage A B) atTop (𝓝 0):=by
  have hbase:0<(2:ℝ)^(-1/2:ℝ)∧(2:ℝ)^(-1/2:ℝ)<1:=by
    refine ⟨by positivity,?_⟩
    rw [←Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hlim:Tendsto (fun j:ℕ=>B*((2:ℝ)^(-1/2:ℝ))^j) atTop (𝓝 0):=by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rw [abs_of_pos hbase.1];exact hbase.2))
  apply squeeze_zero (fun j=>(energyStage_pos hA hB j).le) (fun j=>?_ ) hlim
  unfold energyStage
  refine (min_le_right _ _).trans_eq ?_
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  congr 2
  ring

lemma muStage_times_pow {q r D:ℝ}(hqr:r.HolderConjugate q)(hD:0<D)(j:ℕ):
    muStage q D j*(2:ℝ)^j=D^(1/q)*(2:ℝ)^((j:ℝ)/r):=by
  have hr:=hqr.pos
  have hq:=hqr.symm.pos
  have hconj:1/r+1/q=1:=by simpa only [one_div,inv_one] using hqr.inv_add_inv_eq_one
  have hmu:muStage q D j=D^(1/q)*(2:ℝ)^(-(j:ℝ)*(1/q)):=by
    unfold muStage densityStage
    rw [Real.mul_rpow hD.le (by positivity),←Real.rpow_mul (by norm_num)]
  have he: -(j:ℝ)*(1/q)+(j:ℝ)=(j:ℝ)/r:=by
    rw [show -(j:ℝ)*(1/q)+(j:ℝ)=(j:ℝ)*(1-(1/q)) by ring,show 1-1/q=1/r by linarith]
    ring
  calc
    _=(D^(1/q)*(2:ℝ)^(-(j:ℝ)*(1/q)))*(2:ℝ)^j:=by rw [hmu]
    _=D^(1/q)*((2:ℝ)^(-(j:ℝ)*(1/q))*(2:ℝ)^(j:ℝ)):=by rw [Real.rpow_natCast];ring
    _=_:=by rw [←Real.rpow_add (by norm_num),he]

lemma energy_budget_const_nonneg:0≤16*EnergyPackingConst (Classical.choose exists_gram_decay):=by
  have h:0<Classical.choose exists_gram_decay:=(Classical.choose_spec exists_gram_decay).1
  unfold EnergyPackingConst CrossGramConst
  have h4:=pSeriesConst_nonneg 4
  have h8:=pSeriesConst_nonneg 8
  positivity

/-- Explicit quantitative cost of the actual stage: both packing
budgets are bounded by O(2^j |E|); the energy term is omitted unless
the cap genuinely drops, so it is valid even for large |F|. -/
theorem stage_length_budget {D A B E0 F0:ℝ}(hD:0<D)(hA:0<A)(hB:0<B)
    (hE:0<E0)(hF:0≤F0)(hFB:F0≤B^2*E0)(j:ℕ):
    (24576:ℝ≥0∞)*(ENNReal.ofReal (densityStage D (j+1)))⁻¹*ENNReal.ofReal E0+
      (if energyStage A B (j+1)=energyStage A B j then 0 else
         ENNReal.ofReal (16*EnergyPackingConst (Classical.choose exists_gram_decay)*F0/(energyStage A B j)^2))
    ≤ENNReal.ofReal ((49152/D+2*(16*EnergyPackingConst (Classical.choose exists_gram_decay)))*E0*(2:ℝ)^j):=by
  let K:=16*EnergyPackingConst (Classical.choose exists_gram_decay)
  have hK:0≤K:=energy_budget_const_nonneg
  have hDj:=densityStage_pos hD (j+1)
  have hEj:=energyStage_pos hA hB j
  have hDen:(24576:ℝ≥0∞)*(ENNReal.ofReal (densityStage D (j+1)))⁻¹*ENNReal.ofReal E0=
      ENNReal.ofReal ((49152/D)*E0*(2:ℝ)^j):=by
    rw [←ENNReal.ofReal_inv_of_pos hDj,←ENNReal.ofReal_ofNat,
      ←ENNReal.ofReal_mul (by norm_num),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold densityStage
    rw [Real.rpow_neg (by norm_num),Real.rpow_natCast,pow_succ]
    field_simp [hD.ne']
    ring
  have hEn:(if energyStage A B (j+1)=energyStage A B j then 0 else
         ENNReal.ofReal (K*F0/(energyStage A B j)^2))≤ENNReal.ofReal (2*K*E0*(2:ℝ)^j):=by
    by_cases h:energyStage A B (j+1)=energyStage A B j
    · rw [if_pos h];exact zero_le _
    · rw [if_neg h]
      have hlo:=energyStage_packing_lower hA hB j h
      have hlo2:=pow_le_pow_left₀ (by positivity :0≤B*(2:ℝ)^(-((j+1:ℕ):ℝ)/2)) hlo 2
      have he2: (B*(2:ℝ)^(-((j+1:ℕ):ℝ)/2))^2=B^2/(2:ℝ)^(j+1):=by
        have hp:((2:ℝ)^(-((j+1:ℕ):ℝ)/2))^2=((2:ℝ)^(j+1))⁻¹:=by
          rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
          norm_num only [Nat.cast_ofNat]
          rw [show -((j+1:ℕ):ℝ)/2*2= -((j+1:ℕ):ℝ) by ring,Real.rpow_neg (by norm_num),
            Real.rpow_natCast]
        rw [mul_pow,hp,div_eq_mul_inv]
      rw [he2] at hlo2
      apply ENNReal.ofReal_le_ofReal
      calc
        _≤K*(B^2*E0)/(energyStage A B j)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hFB hK) (by positivity)
        _≤K*(B^2*E0)/(B^2/(2:ℝ)^(j+1)):=div_le_div_of_nonneg_left (by positivity) (by positivity) hlo2
        _=_:=by rw [pow_succ];field_simp [hB.ne'];ring
  rw [hDen]
  refine (add_le_add_left hEn _).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  unfold K
  ring

lemma init_density_actual {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(M:ℤ)
    (E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(q:ℝ)
    (hBudget:∀x,∑ i:Fin N,‖a i x‖^q≤1):
    cutoffDensityBound S M E ξ a q 512:=by
  intro T hT hne
  have he (x:ℝ):densityWeight T x=ENNReal.ofReal T.len*timeWeight T.time 4 x:=by
    unfold densityWeight timeWeight timeWeightReal TreeTop.len
    norm_num
    rw [←ENNReal.ofReal_mul T.time.len_pos.le]
    congr 1
    field_simp [T.time.len_ne_zero]
  unfold densityMass
  calc
    _≤∫⁻ x in E,densityWeight T x:=lintegral_mono (fun x=>mul_le_of_le_one_right' (lowerMarginal_le_one T ξ a q x (hBudget x)))
    _≤∫⁻ x,densityWeight T x:=by
      simpa only [Measure.restrict_univ] using lintegral_mono_set (f:=densityWeight T) (Set.subset_univ E)
    _≤_:=by
      simp_rw [he]
      rw [lintegral_const_mul _ (timeWeight_measurable _ _)]
      refine (mul_le_mul_left' (normalized_weight4_integral T.time) _).trans_eq ?_
      rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul T.len_pos.le]
      congr 1;ring

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTStageTotal -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Filter
open scoped Classical ENNReal BigOperators Topology
noncomputable section

def modelL1 {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(f:TimeL2):ℝ≥0∞:=
  ∫⁻ x in E,ENNReal.ofReal ‖stageOutput S ξ a (packetCoefficient f) x‖

lemma modelL1_partition {ρ:TreeClass}{N:ℕ}(S R:Finset (MultiTile ρ))(hR:R⊆S)
    (E:Set ℝ)(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(f:TimeL2)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i)):
    modelL1 S E ξ a f≤modelL1 (S\R) E ξ a f+modelL1 R E ξ a f:=by
  unfold modelL1
  calc
    _≤∫⁻ x in E,ENNReal.ofReal ‖stageOutput (S\R) ξ a (packetCoefficient f) x‖+
                    ENNReal.ofReal ‖stageOutput R ξ a (packetCoefficient f) x‖:=by
      apply lintegral_mono
      intro x
      dsimp only
      rw [stageOutput_partition S R hR,←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
    _=_:=lintegral_add_left (ENNReal.measurable_ofReal.comp ((stageOutput_measurable (S\R) ξ a _ hξ ha).norm)) _

lemma modelL1_zero_coeff {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(f:TimeL2)
    (hz:∀ P∈S,packetCoefficient f P=0):modelL1 S E ξ a f=0:=by
  unfold modelL1
  have h(x:ℝ):stageOutput S ξ a (packetCoefficient f) x=0:=by
    unfold stageOutput
    exact sum_eq_zero (fun P hP=>by rw [hz P hP,zero_mul,zero_mul])
  simp_rw [h,norm_zero,ENNReal.ofReal_zero,lintegral_zero]

/-- Actual stage construction, with finite termination for all
nonzero coefficients. The single external interface is the genuine
tree L¹ theorem, which the independent §5 source reconstructs. -/
theorem actual_stage_total (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀ P∈S,P.bounded M)→(∀ P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(E:Set ℝ),MeasurableSet E→volume E≠∞→0<volume E→
      ∀ξ:Fin (N+1)→ℝ→ℝ,∀a:Fin N→ℝ→ℂ,
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ f:TimeL2,∀ A B:ℝ,0<A→0<B→A≤B→
      energyBound S M (fun P=>‖packetCoefficient f P‖^2) A→‖f‖^2≤B^2*(volume E).toReal→
      modelL1 S E ξ a f≤ENNReal.ofReal (C*(volume E).toReal*A^(1-stageTheta r)*B^(stageTheta r)):=by
  obtain ⟨C0,hC0,H⟩:=actual_stage_step (q:=q) (r:=r) hTree
  let D:ℝ:=512
  have hD:0<D:=by norm_num
  let K:=49152/D+2*(16*EnergyPackingConst (Classical.choose exists_gram_decay))
  have hK:0<K:=by
    unfold K D
    have h:=energy_budget_const_nonneg
    positivity
  let C1:=C0*K*D^(1/q)
  have hC1:0<C1:=by unfold C1;positivity
  let C:=C1/(1-stageRatio r)
  have hC:0<C:=by unfold C;exact div_pos hC1 (sub_pos.mpr (stageRatio_range hr).2)
  refine ⟨C,hC,fun ρ S M L hS hB hL N E hE hEfin hEpos ξ a hξ ha hInc hBudget f A B hA hBpos hAB hEn hFB=>?_⟩
  let E0:ℝ:=(volume E).toReal
  have hE0:0<E0:=ENNReal.toReal_pos hEpos.ne' hEfin
  have hEreal:volume E=ENNReal.ofReal E0:=(ENNReal.ofReal_toReal hEfin).symm
  let W (j:ℕ):ℝ≥0∞:=ENNReal.ofReal (C1*E0*stageWeight r A B j)
  have hStage (n:ℕ):
      ∃R⊆S,cutoffDensityBound R M E ξ a q (densityStage D n)∧
        energyBound R M (fun P=>‖packetCoefficient f P‖^2) (energyStage A B n)∧
        modelL1 S E ξ a f≤(∑ j∈Finset.range n,W j)+modelL1 R E ξ a f:=by
    induction n with
    | zero=>
      refine ⟨S,Finset.Subset.rfl,?_,?_,by simp⟩
      · simpa [densityStage,D] using init_density_actual S M E ξ a q hBudget
      · simpa [energyStage_initial hAB] using hEn
    | succ n ih=>
      obtain ⟨R,hRS,hDR,hER,hL1⟩:=ih
      have hSep:separated R:=fun P hP Q hQ=>hS P (hRS hP) Q (hRS hQ)
      obtain ⟨R',hR'R,hD',hE',hcost⟩:=H ρ R M L hSep
        (fun P hP=>hB P (hRS hP)) (fun P hP=>hL P (hRS hP))
        E hE ξ a hξ ha hInc hBudget (muStage q D n) (densityStage D (n+1))
        (energyStage A B n) (energyStage A B (n+1))
        (muStage_pos hD n).le (densityStage_pos hD _)
        (energyStage_pos hA hBpos _) (energyStage_half_le_next hA hBpos n)
        (energyStage_next_le hBpos.le n)
        (by rw [muStage_power hqr.symm.pos hD];exact hDR) f hER
      have hcost':modelL1 (R\R') E ξ a f≤W n:=by
        have hLcost:=stage_length_budget hD hA hBpos hE0 (sq_nonneg ‖f‖) hFB n
        rw [hEreal] at hcost
        have hh:=hcost.trans (mul_le_mul_left' hLcost _)
        refine hh.trans_eq ?_
        unfold W C1 K
        rw [←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hC0.le (energyStage_pos hA hBpos n).le) (muStage_pos hD n).le)]
        congr 1
        have hmu:=muStage_times_pow hqr hD n
        unfold stageWeight energyStage
        calc
          C0*min A (B*(2:ℝ)^(-(n:ℝ)/2))*muStage q D n*
              ((49152/D+2*(16*EnergyPackingConst (Classical.choose exists_gram_decay)))*E0*(2:ℝ)^n)
              =C0*(49152/D+2*(16*EnergyPackingConst (Classical.choose exists_gram_decay)))*E0*
                min A (B*(2:ℝ)^(-(n:ℝ)/2))*(muStage q D n*(2:ℝ)^n):=by ring
          _=_:=by rw [hmu];ring
      refine ⟨R',hR'R.trans hRS,hD',hE',?_⟩
      rw [Finset.sum_range_succ]
      refine hL1.trans ((add_le_add_left (modelL1_partition R R' hR'R E ξ a f hξ ha) _).trans ?_)
      rw [←add_assoc]
      exact add_le_add_right (add_le_add_left hcost' _) _
  -- Actual finite termination: singleton top inequality excludes
  -- every nonzero surviving coefficient once the threshold tends to zero.
  have hz(P:MultiTile ρ)(hP:P∈S):
      ∀ᶠ n:ℕ in atTop,packetCoefficient f P=0∨
        energyStage A B n*Real.sqrt P.time.len<‖packetCoefficient f P‖:=by
    by_cases h:packetCoefficient f P=0
    · exact Eventually.of_forall (fun _=>Or.inl h)
    · have hpos:0<‖packetCoefficient f P‖:=norm_pos_iff.mpr h
      have ht:Tendsto (fun n:ℕ=>energyStage A B n*Real.sqrt P.time.len) atTop (𝓝 0):=by
        simpa using (stage_energy_tendsto_zero hA hBpos).mul tendsto_const_nhds
      exact (ht.eventually (gt_mem_nhds hpos)).mono (fun n hn=>Or.inr hn)
  have hAll:∀ᶠ n:ℕ in atTop,∀ P∈S,packetCoefficient f P=0∨
        energyStage A B n*Real.sqrt P.time.len<‖packetCoefficient f P‖:=
    (eventually_all_finset S).mpr hz
  obtain ⟨n,hn⟩:=hAll.exists
  obtain ⟨R,hRS,hDR,hER,hL1⟩:=hStage n
  have hZero:∀ P∈R,packetCoefficient f P=0:=by
    intro P hP
    rcases hn P (hRS hP) with h|h
    · exact h
    · exact (not_lt_of_ge (singleton_coeff_abs (energyStage_pos hA hBpos n).le hER hP (hB P (hRS hP)))) h |>.elim
  rw [modelL1_zero_coeff R E ξ a f hZero,add_zero] at hL1
  refine hL1.trans ?_
  unfold W
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>by unfold stageWeight;positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [←Finset.mul_sum]
  have h:=stage_geometric_bound hr hA hBpos (Finset.range n)
  refine (mul_le_mul_of_nonneg_left h (by positivity:C1*E0≥0)).trans_eq ?_
  unfold C
  ring

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTMajorContraction -/
namespace PlanarFourier.OST
open Set MeasureTheory Real
open scoped ENNReal Classical
noncomputable section

/-- Major-subset tests for every actual finite measurable set imply
full restricted integral tests. The normalized supremum is bounded
because the finite packet operator has a genuine pointwise bound;
there is no assumption of a global L² endpoint. -/
theorem major_subset_contraction {X:Type*}[MeasurableSpace X](μ:Measure X)(g:X→ℝ≥0∞)
    (H K γ:ℝ)(hH:0≤H)(hK:0≤K)(hγ:0<γ)(hγ1:γ<1)
    (hg:∀x,g x≤ENNReal.ofReal H)
    (hMajor:∀V:Set X,MeasurableSet V→μ V≠∞→0<μ V→
      ∃W⊆V,MeasurableSet W∧μ V≤2*μ W∧
        (∫⁻ x in W,g x∂μ)≤ENNReal.ofReal (K*(μ V).toReal^γ))
    (E:Set X)(hE:MeasurableSet E)(hEfin:μ E≠∞):
    (∫⁻ x in E,g x∂μ)≤ENNReal.ofReal (K/(1-(1/2:ℝ)^γ)*(μ E).toReal^γ):=by
  classical
  let m(V:Set X):ℝ:=(μ V).toReal
  let I(V:Set X):ℝ:=(∫⁻ x in V,g x∂μ).toReal
  have hfin(V:Set X)(hV:V⊆E):μ V≠∞:=ne_top_of_le_ne_top hEfin (measure_mono hV)
  have hIB(V:Set X)(hV:V⊆E):
      (∫⁻ x in V,g x∂μ)≤ENNReal.ofReal (H*m V):=by
    refine (lintegral_mono hg).trans_eq ?_
    rw [setLIntegral_const,←ENNReal.ofReal_toReal (hfin V hV),←ENNReal.ofReal_mul hH]
  have hIfin(V:Set X)(hV:V⊆E):(∫⁻ x in V,g x∂μ)≠∞:=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hIB V hV)
  have hIR(V:Set X)(hV:V⊆E):I V≤H*m V:=by
    have h:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (hIB V hV)
    rw [ENNReal.toReal_ofReal (mul_nonneg hH ENNReal.toReal_nonneg)] at h
    exact h
  have hMass(V:Set X)(hV:V⊆E):m V≤m E:=ENNReal.toReal_mono hEfin (measure_mono hV)
  by_cases hE0:μ E=0
  · have h:=hIB E Subset.rfl
    simp [m,hE0,Real.zero_rpow hγ.ne'] at h ⊢
    exact h
  have hEpos:0<μ E:=lt_of_le_of_ne (zero_le _) (Ne.symm hE0)
  let Z:Set ℝ:={z|∃ V:Set X, V⊆E ∧ MeasurableSet V ∧ 0<μ V ∧ z=I V/(m V)^γ}
  have hZne:Z.Nonempty:=⟨I E/(m E)^γ,E,Subset.rfl,hE,hEpos,rfl⟩
  have hZB:BddAbove Z:=by
    refine ⟨H*(m E)^(1-γ),?_⟩
    intro z hz
    obtain ⟨V,hV,hVm,hVp,rfl⟩:=hz
    have hv:0<m V:=ENNReal.toReal_pos hVp.ne' (hfin V hV)
    calc
      _≤H*m V/(m V)^γ:=div_le_div_of_nonneg_right (hIR V hV) (by positivity)
      _=H*(m V)^(1-γ):=by rw [mul_div_assoc,show m V/(m V)^γ=(m V)^(1-γ) by
        calc
          m V/(m V)^γ=(m V)^(1:ℝ)/(m V)^γ:=by rw [Real.rpow_one]
          _=_:=(Real.rpow_sub hv 1 γ).symm]
      _≤_:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le (hMass V hV) (sub_nonneg.mpr hγ1.le)) hH
  let B:=sSup Z
  have hB:0≤B:=(div_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans
    (le_csSup hZB (show I E/(m E)^γ∈Z from ⟨E,Subset.rfl,hE,hEpos,rfl⟩))
  have hNormalized(V:Set X)(hV:V⊆E)(hVm:MeasurableSet V):I V≤B*(m V)^γ:=by
    by_cases h:μ V=0
    · have hh:=hIR V hV
      unfold m at hh ⊢
      simpa [h,Real.zero_rpow hγ.ne'] using hh
    · have hv:0<μ V:=lt_of_le_of_ne (zero_le _) (Ne.symm h)
      have hm:0<m V:=ENNReal.toReal_pos hv.ne' (hfin V hV)
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hm _)).1
        (le_csSup hZB (show I V/(m V)^γ∈Z from ⟨V,hV,hVm,hv,rfl⟩))
  have hρ:0<(1/2:ℝ)^γ:=by positivity
  have hρ1:(1/2:ℝ)^γ<1:=Real.rpow_lt_one (by norm_num) (by norm_num) hγ
  have hBound:B≤K+B*(1/2:ℝ)^γ:=by
    apply csSup_le hZne
    intro z hz
    obtain ⟨V,hV,hVm,hVp,rfl⟩:=hz
    obtain ⟨W,hWV,hWm,hWmajor,hImajor⟩:=hMajor V hVm (hfin V hV) hVp
    let R:=V\W
    have hWE:W⊆E:=hWV.trans hV
    have hRV:R⊆V:=diff_subset
    have hRE:R⊆E:=hRV.trans hV
    have hRm:MeasurableSet R:=hVm.diff hWm
    have hWfin:=hfin W hWE
    have hRfin:=hfin R hRE
    have hVmpos:0<m V:=ENNReal.toReal_pos hVp.ne' (hfin V hV)
    have hvol:(μ V).toReal≤2*(μ W).toReal:=by
      have hh:=ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hWfin) hWmajor
      simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using hh
    have hVE:μ R+μ W=μ V:=by
      have hh:=measure_diff_add_inter V hWm (μ:=μ)
      rwa [inter_eq_right.mpr hWV] at hh
    have hMR:m R≤m V/2:=by
      have hh:=congrArg ENNReal.toReal hVE
      rw [ENNReal.toReal_add hRfin hWfin] at hh
      unfold m
      linarith
    have hUnion:R∪W=V:=diff_union_of_subset hWV
    have hdis:Disjoint R W:=disjoint_sdiff_left
    have hInt:(∫⁻x in V,g x∂μ)=(∫⁻x in R,g x∂μ)+(∫⁻x in W,g x∂μ):=by
      rw [←hUnion,lintegral_union hWm hdis]
    have hI:I V=I R+I W:=by
      unfold I;rw [hInt,ENNReal.toReal_add (hIfin R hRE) (hIfin W hWE)]
    have hIW:I W≤K*(m V)^γ:=by
      have hh:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hImajor
      rw [ENNReal.toReal_ofReal (mul_nonneg hK (Real.rpow_nonneg ENNReal.toReal_nonneg _))] at hh
      exact hh
    have hIR':I R≤B*((m V/2)^γ):=(hNormalized R hRE hRm).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ENNReal.toReal_nonneg hMR hγ.le) hB)
    have hIbound:I V≤(K+B*(1/2:ℝ)^γ)*(m V)^γ:=by
      rw [hI]
      refine (add_le_add hIR' hIW).trans_eq ?_
      rw [show m V/2=m V*(1/2) by ring,Real.mul_rpow hVmpos.le (by norm_num)]
      ring
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hVmpos _)).2 hIbound
  have hBfinal:B≤K/(1-(1/2:ℝ)^γ):=(le_div_iff₀ (sub_pos.mpr hρ1)).2 (by nlinarith only [hBound])
  have hLast:I E≤K/(1-(1/2:ℝ)^γ)*(m E)^γ:=
    (hNormalized E Subset.rfl hE).trans (mul_le_mul_of_nonneg_right hBfinal (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  rw [←ENNReal.ofReal_toReal (hIfin E Subset.rfl)]
  exact ENNReal.ofReal_le_ofReal hLast

end
end PlanarFourier.OST

