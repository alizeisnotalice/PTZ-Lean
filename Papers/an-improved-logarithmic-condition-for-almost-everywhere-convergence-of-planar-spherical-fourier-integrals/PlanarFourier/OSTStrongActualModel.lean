import PlanarFourier.OSTStageTotal
import PlanarFourier.OSTGoodEnergy
import PlanarFourier.OSTBadGlobal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option maxHeartbeats 2000000

/- Exact recovered source body: PlanarFourier.OSTRestrictedMajor -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Filter
open scoped Classical ENNReal BigOperators
noncomputable section

lemma restricted_normsq_le {f:TimeL2}{F:Set ℝ}(hF:MeasurableSet F)(hFfin:volume F≠∞)
    (hf:restrictedInput f F):‖f‖^2≤(volume F).toReal:=by
  have h:=restrictedInput_energy hF hf
  rw [←ENNReal.ofReal_toReal hFfin] at h
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h

/-- Actual two restricted exponents, with a genuine major subset
of the test set when |F|/|E| is small. In the opposite regime all
packets are retained and the initial energy bound is used. -/
theorem actual_restricted_major (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀P∈S,P.bounded M)→(∀P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀F E:Set ℝ,MeasurableSet F→MeasurableSet E→volume F≠∞→volume E≠∞→
      0<volume F→0<volume E→∀f:TimeL2,restrictedInput f F→
      ∃E'⊆E,MeasurableSet E'∧volume E≤2*volume E'∧
        modelL1 S E' ξ a f≤ENNReal.ofReal
           (C*(volume E).toReal*((volume F).toReal/(volume E).toReal)^(stageAlpha r))∧
        modelL1 S E' ξ a f≤ENNReal.ofReal
           (C*(volume E).toReal*((volume F).toReal/(volume E).toReal)^(1-stageAlpha r)):=by
  obtain ⟨C0,hC0,H0⟩:=actual_stage_total q r hqr hr hTree
  obtain ⟨C1,hC1,H1⟩:=actual_good_energy
  obtain ⟨C2,hC2,H2⟩:=actual_bad_collection_L1 q r hqr hr
  let K:=2+12*C1
  have hK:0<K:=by unfold K;positivity
  let θ:=stageTheta r
  let α:=stageAlpha r
  have hθ:=stageTheta_range hr
  have hθ0:0<θ:=by
    have h:0<2/r:=by positivity
    exact h.trans hθ.1
  have hα:=stageAlpha_range hr
  let Cbig:=C0*C1^(1-θ)*K^θ
  let Csmall:=C0*(12*C1)^(1-θ)*K^θ
  let Cbad:=C2*12^(-1/r)
  let C:=1+Cbig+Csmall+Cbad
  have hCb:0≤Cbig:=by unfold Cbig;positivity
  have hCs:0≤Csmall:=by unfold Csmall;positivity
  have hCd:0≤Cbad:=by unfold Cbad;positivity
  have hC:0<C:=by unfold C;linarith
  refine ⟨C,hC,fun ρ S M L hS hB hL N ξ a hξ ha hInc hBudget F E hF hE hFfin hEfin hFpos hEpos f hf=>?_⟩
  let F0:ℝ:=(volume F).toReal
  let E0:ℝ:=(volume E).toReal
  let m:=F0/E0
  have hF0:0<F0:=ENNReal.toReal_pos hFpos.ne' hFfin
  have hE0:0<E0:=ENNReal.toReal_pos hEpos.ne' hEfin
  have hm:0<m:=by unfold m;positivity
  have hFE:F0=m*E0:=by unfold m;field_simp [hE0.ne']
  have hfe:‖f‖^2≤F0:=restricted_normsq_le hF hFfin hf
  let B:=K*Real.sqrt m
  have hBpos:0<B:=by unfold B;positivity
  have hBsq:B^2=K^2*m:=by unfold B;rw [mul_pow,Real.sq_sqrt hm.le]
  have hB0:0≤B:=hBpos.le
  by_cases hLarge:1≤m
  · have hABlarge : C1≤B:=by
      have hm':1≤Real.sqrt m:= (Real.le_sqrt (by norm_num) hm.le).2 (by simpa using hLarge)
      unfold B K
      have hh:=mul_le_mul_of_nonneg_left hm' hK.le
      unfold K at hh
      linarith
    have hGood:∀P∈S,¬P.time.cell⊆fullMaxBad F 1:=by
      intro P hP
      rw [fullMaxBad_one_empty]
      intro h
      exact (h (center_mem_cell P.time)).elim
    have hEn:energyBound S M (fun P=>‖packetCoefficient f P‖^2) C1:=by
      simpa only [mul_one] using H1 ρ S hS F hF 1 zero_lt_one hGood f hf M
    have hEB:‖f‖^2≤B^2*E0:=by
      rw [hBsq]
      refine hfe.trans ?_
      rw [hFE]
      have hK2:1≤K^2:=by unfold K;nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (mul_nonneg hm.le hE0.le)]
    have h:=H0 ρ S M L hS hB hL E hE hEfin hEpos ξ a hξ ha hInc hBudget f C1 B hC1 hBpos hABlarge hEn hEB
    have hh:modelL1 S E ξ a f≤ENNReal.ofReal (Cbig*E0*m^α):=by
      refine h.trans_eq ?_
      congr 1
      unfold Cbig B α stageAlpha θ
      rw [Real.mul_rpow hK.le (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,←Real.rpow_mul hm.le]
      unfold E0
      ring
    refine ⟨E,Set.Subset.rfl,hE,by exact le_mul_of_one_le_left (zero_le _) (by norm_num),?_,?_⟩
    · exact hh.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C;linarith) hE0.le) (Real.rpow_nonneg hm.le _)))
    · have hp:m^α≤m^(1-α):=Real.rpow_le_rpow_of_exponent_le hLarge (by unfold α;linarith [hα.2])
      exact hh.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul (mul_le_mul_of_nonneg_right (by unfold C;linarith : Cbig≤C) hE0.le) hp
          (Real.rpow_nonneg hm.le _) (by positivity)))
  · have hm1:m≤1:=(le_of_lt (lt_of_not_ge hLarge))
    let lam:=12*m
    have hlam:0<lam:=by unfold lam;positivity
    let G:=fullMaxBad F lam
    let E':Set ℝ:=E\G
    have hE':MeasurableSet E':=hE.diff (fullMaxBad_open F lam).measurableSet
    have hE'sub:E'⊆E:=diff_subset
    have hE'fin:volume E'≠∞:=ne_top_of_le_ne_top hEfin (measure_mono hE'sub)
    have hGbound:volume G≤ENNReal.ofReal ((5/12)*E0):=by
      have h:=fullMaxBad_measure hFfin hlam
      rw [←ENNReal.ofReal_toReal hFfin,←ENNReal.ofReal_mul (by positivity)] at h
      refine h.trans_eq ?_
      congr 1
      change 5/(12*m)*F0=5/12*E0
      rw [hFE]
      field_simp [hm.ne']
      ring
    have hE'_half:(volume E).toReal/2≤(volume E').toReal:=by
      have hh:volume E≤volume E'+volume G:=by
        have hsub:E⊆E'∪G:=by intro x hx;by_cases hh:x∈G;exact Or.inr hh;exact Or.inl ⟨hx,hh⟩
        exact (measure_mono hsub).trans (measure_union_le _ _)
      have hh':volume E≤volume E'+ENNReal.ofReal ((5/12)*E0):=
        hh.trans (add_le_add_left hGbound _)
      have hhR:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hE'fin,ENNReal.ofReal_ne_top⟩) hh'
      rw [ENNReal.toReal_add hE'fin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hhR
      change E0≤(volume E').toReal+5/12*E0 at hhR
      linarith
    have hE'pos:0<volume E':=by
      by_contra hh
      have hz:volume E'=0:=le_antisymm (le_of_not_gt hh) (zero_le _)
      rw [hz,ENNReal.toReal_zero] at hE'_half
      linarith
    have hmajor:volume E≤2*volume E':=by
      rw [←ENNReal.ofReal_toReal hEfin,←ENNReal.ofReal_toReal hE'fin,←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hE'_half])
    let Sbad:=S.filter (fun P=>P.time.cell⊆G)
    let Sgood:=S\Sbad
    have hGS:Sgood⊆S:=sdiff_subset
    have hBS:Sbad⊆S:=filter_subset _ _
    have hSepG:separated Sgood:=fun P hP Q hQ=>hS P (hGS hP) Q (hGS hQ)
    have hSepB:separated Sbad:=fun P hP Q hQ=>hS P (hBS hP) Q (hBS hQ)
    have hGood(P:MultiTile ρ)(hP:P∈Sgood):¬P.time.cell⊆G:=by
      intro h
      exact (mem_sdiff.mp hP).2 (mem_filter.mpr ⟨(mem_sdiff.mp hP).1,h⟩)
    let A:=C1*lam
    have hA:0<A:=by unfold A;positivity
    have hAB:A≤B:=by
      have hmS:m≤Real.sqrt m:=by
        have hs:=Real.sq_sqrt hm.le
        have hh:Real.sqrt m≤1:=(Real.sqrt_le_one).2 hm1
        nlinarith [Real.sqrt_nonneg m,mul_nonneg (Real.sqrt_nonneg m) (sub_nonneg.mpr hh)]
      unfold A lam B K
      have hh:=mul_le_mul_of_nonneg_left hmS (by positivity:0≤12*C1)
      nlinarith [Real.sqrt_nonneg m]
    have hEB:‖f‖^2≤B^2*(volume E').toReal:=by
      rw [hBsq]
      refine hfe.trans ?_
      rw [hFE]
      have hK2:2≤K^2:=by
        have hK2':2≤K:=by unfold K;linarith
        nlinarith [sq_nonneg (K-2)]
      have hh: E0≤K^2*(volume E').toReal:=by
        have hhalf: E0≤2*(volume E').toReal:=by linarith [hE'_half]
        exact hhalf.trans (mul_le_mul_of_nonneg_right hK2 ENNReal.toReal_nonneg)
      nlinarith [mul_le_mul_of_nonneg_left hh hm.le]
    have hEn:=H1 ρ Sgood hSepG F hF lam hlam hGood f hf M
    have hstage:=H0 ρ Sgood M L hSepG (fun P hP=>hB P (hGS hP)) (fun P hP=>hL P (hGS hP))
      E' hE' hE'fin hE'pos ξ a hξ ha hInc hBudget f A B hA hBpos hAB hEn hEB
    have hstage':modelL1 Sgood E' ξ a f≤ENNReal.ofReal (Csmall*E0*m^(1-α)):=by
      refine hstage.trans (ENNReal.ofReal_le_ofReal ?_)
      have hle:(volume E').toReal≤E0:=ENNReal.toReal_mono hEfin (measure_mono hE'sub)
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle hC0.le) (Real.rpow_nonneg hA.le _)) (Real.rpow_nonneg hBpos.le _)).trans_eq ?_
      unfold A lam B Csmall α stageAlpha θ
      rw [show C1*(12*m)=12*C1*m by ring,
        Real.mul_rpow (by positivity:0≤12*C1) hm.le,Real.mul_rpow hK.le (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow,←Real.rpow_mul hm.le]
      calc
        _=C0*(12*C1)^(1-stageTheta r)*K^stageTheta r*E0*
            (m^(1-stageTheta r)*m^((1/2:ℝ)*stageTheta r)):=by ring
        _=_:=by rw [←Real.rpow_add hm];congr 1;ring
    have hbad:modelL1 Sbad E' ξ a f≤ENNReal.ofReal (Cbad*E0*m^(1-α)):=by
      have h:=H2 ρ Sbad hSepB F hF hFfin lam hlam (fun P hP=>(mem_filter.mp hP).2)
        f hf ξ a hξ ha hInc hBudget
      unfold modelL1
      refine (lintegral_mono_set (show E'⊆Gᶜ from fun x hx=>hx.2)).trans (h.trans ?_)
      rw [←ENNReal.ofReal_toReal hFfin,←ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hp:=stage_small_power hr hm hm1
      unfold lam Cbad
      rw [Real.mul_rpow (by norm_num:0≤(12:ℝ)) hm.le]
      change C2*(12^(-1/r)*m^(-1/r))*F0≤_
      rw [hFE]
      calc
        C2*((12:ℝ)^(-1/r)*m^(-1/r))*(m*E0)=C2*12^(-1/r)*E0*(m^(-1/r)*m^(1:ℝ)):=by rw [Real.rpow_one];ring
        _=C2*12^(-1/r)*E0*m^(1-1/r):=by rw [←Real.rpow_add hm];congr 1;ring
        _≤_:=mul_le_mul_of_nonneg_left hp (by positivity)
    have hpart:=modelL1_partition S Sgood hGS E' ξ a f hξ ha
    have hEq:S\Sgood=Sbad:=by ext P;simp [Sgood,Sbad] <;> tauto
    rw [hEq] at hpart
    have hfull:modelL1 S E' ξ a f≤ENNReal.ofReal (C*E0*m^(1-α)):=by
      refine hpart.trans ((add_le_add hbad hstage').trans ?_)
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have h:Cbad+Csmall≤C:=by unfold C;linarith
      nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hE0.le (Real.rpow_nonneg hm.le (1-α)))]
    refine ⟨E',hE'sub,hE',hmajor,?_,hfull⟩
    exact hfull.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hm hm1 (by unfold α;linarith [hα.2])) (by positivity)))

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTRestrictedFull -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

lemma tileJumpFactor_norm_le_one {ρ:TreeClass}{N:ℕ}(P:MultiTile ρ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ)(q:ℝ)(hq:0<q)
    (hInc:StrictMono (fun i=>ξ i x))(hBudget:∑i:Fin N,‖a i x‖^q≤1):
    ‖tileJumpFactor P ξ a x‖≤1:=by
  have h:=same_time_tileJumpFactor_budget {P} P.time (by intro Q hQ;have he:=mem_singleton.mp hQ;subst Q;rfl) hInc hq hBudget
  rw [Finset.sum_singleton] at h
  by_contra! hh
  have h1:=Real.rpow_lt_rpow (by norm_num:0≤(1:ℝ)) hh hq
  rw [Real.one_rpow] at h1
  exact h1.not_le h

lemma finite_model_pointwise_bounded {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(q:ℝ)(hq:0<q)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)
    (hInc:∀x,StrictMono (fun i=>ξ i x))(hBudget:∀x,∑i:Fin N,‖a i x‖^q≤1)
    (f:TimeL2):∃ H≥0,∀x,‖stageOutput S ξ a (packetCoefficient f) x‖≤H:=by
  obtain ⟨K,hK,HK⟩:=uniform_modelPacket_decay 0
  let H:=∑P∈S,‖packetCoefficient f P‖*(K/Real.sqrt P.time.len)
  refine ⟨H,sum_nonneg (fun P _=>by positivity),fun x=>?_⟩
  unfold stageOutput
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro P hP
  simp only [norm_mul]
  refine (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (tileJumpFactor_norm_le_one P ξ a x q hq (hInc x) (hBudget x))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa using HK ρ P x

lemma restricted_zero_input {f:TimeL2}{F:Set ℝ}(hF:MeasurableSet F)(hzero:volume F=0)(hf:restrictedInput f F):f=0:=by
  have h:=restrictedInput_energy hF hf
  rw [hzero,←ENNReal.ofReal_zero] at h
  have hn:‖f‖^2≤0:=(ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg f])

lemma modelL1_null_set {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(E:Set ℝ)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(f:TimeL2)(h:volume E=0):
    modelL1 S E ξ a f=0:=by
  unfold modelL1
  rw [Measure.restrict_eq_zero.mpr h,lintegral_zero_measure]

/-- Actual all-set restricted L¹ bounds for both strict exponents,
obtained by the normalized-major-set contraction proved separately. -/
theorem actual_two_restricted_full (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀P∈S,P.bounded M)→(∀P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀F E:Set ℝ,MeasurableSet F→MeasurableSet E→volume F≠∞→volume E≠∞→
      ∀f:TimeL2,restrictedInput f F→
      modelL1 S E ξ a f≤ENNReal.ofReal (C*
        (volume F).toReal^(stageAlpha r)*(volume E).toReal^(1-stageAlpha r))∧
      modelL1 S E ξ a f≤ENNReal.ofReal (C*
        (volume F).toReal^(1-stageAlpha r)*(volume E).toReal^(stageAlpha r)):=by
  obtain ⟨K,hK,HK⟩:=actual_restricted_major q r hqr hr hTree
  let α:=stageAlpha r
  have hα:=stageAlpha_range hr
  have hα0:0<α:=hα.1
  have hα1:α<1:=by linarith [hα.2]
  have hβ0:0<1-α:=by linarith
  have hβ1:1-α<1:=by linarith
  have hρ (γ:ℝ)(hγ:0<γ):0<1-(1/2:ℝ)^γ:=sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hγ)
  let C:=K/(1-(1/2:ℝ)^α)+K/(1-(1/2:ℝ)^(1-α))
  have hC:0<C:=by unfold C;exact add_pos (div_pos hK (hρ α hα0)) (div_pos hK (hρ (1-α) hβ0))
  refine ⟨C,hC,fun ρ S M L hS hB hL N ξ a hξ ha hInc hBudget F E hF hE hFfin hEfin f hf=>?_⟩
  by_cases hF0:volume F=0
  · have hh:=restricted_zero_input hF hF0 hf
    subst f
    have hzero:∀P∈S,packetCoefficient (0:TimeL2) P=0:=fun P _=>by simp [packetCoefficient]
    rw [modelL1_zero_coeff _ _ _ _ _ hzero]
    exact ⟨zero_le _,zero_le _⟩
  · let g(x:ℝ):ℝ≥0∞:=ENNReal.ofReal ‖stageOutput S ξ a (packetCoefficient f) x‖
    obtain ⟨H,hH,hg⟩:=finite_model_pointwise_bounded S q hqr.symm.pos ξ a hInc hBudget f
    have hFpos:0<volume F:=lt_of_le_of_ne (zero_le _) (Ne.symm hF0)
    let F0:ℝ:=(volume F).toReal
    have hFreal:0<F0:=ENNReal.toReal_pos hFpos.ne' hFfin
    have hMajor (β:ℝ)(hβ:β=α∨β=1-α)(V:Set ℝ)(hV:MeasurableSet V)(hVfin:volume V≠∞)(hVpos:0<volume V):
        ∃ W⊆V,MeasurableSet W∧volume V≤2*volume W∧
          (∫⁻ x in W,g x)≤ENNReal.ofReal ((K*F0^β)*(volume V).toReal^(1-β)):=by
      obtain ⟨W,hWV,hW,hmajor,hA,hB'⟩:=HK ρ S M L hS hB hL ξ a hξ ha hInc hBudget
        F V hF hV hFfin hVfin hFpos hVpos f hf
      have hVreal:0<(volume V).toReal:=ENNReal.toReal_pos hVpos.ne' hVfin
      have hh:modelL1 S W ξ a f≤ENNReal.ofReal (K*(volume V).toReal*(F0/(volume V).toReal)^β):=by
        rcases hβ with he|he
        · rw [he];exact hA
        · rw [he];exact hB'
      refine ⟨W,hWV,hW,hmajor,hh.trans_eq ?_⟩
      congr 1
      rw [Real.div_rpow hFreal.le hVreal.le]
      have he:(volume V).toReal/((volume V).toReal)^β=(volume V).toReal^(1-β):=by
        calc
          (volume V).toReal/((volume V).toReal)^β=
              ((volume V).toReal)^(1:ℝ)/((volume V).toReal)^β:=by rw [Real.rpow_one]
          _=_:=(Real.rpow_sub hVreal 1 β).symm
      rw [←he]
      ring
    have hA:=major_subset_contraction volume g H (K*F0^α) (1-α)
      hH (by positivity) hβ0 hβ1 (fun x=>ENNReal.ofReal_le_ofReal (hg x))
      (hMajor α (Or.inl rfl)) E hE hEfin
    have hB':=major_subset_contraction volume g H (K*F0^(1-α)) α
      hH (by positivity) hα0 hα1 (fun x=>ENNReal.ofReal_le_ofReal (hg x))
      (fun V hV hVfin hVp=>by simpa only [show 1-(1-α)=α by ring] using hMajor (1-α) (Or.inr rfl) V hV hVfin hVp)
      E hE hEfin
    refine ⟨hA.trans (ENNReal.ofReal_le_ofReal ?_),hB'.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · change K*F0^α/(1-(1/2:ℝ)^(1-α))*(volume E).toReal^(1-α)≤ C*F0^α*(volume E).toReal^(1-α)
      have hC':K/(1-(1/2:ℝ)^(1-α))≤C:=by
        unfold C
        exact le_add_of_nonneg_left (div_nonneg hK.le (hρ α hα0).le)
      have hEq:K*F0^α/(1-(1/2:ℝ)^(1-α))=K/(1-(1/2:ℝ)^(1-α))*F0^α:=by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)
    · change K*F0^(1-α)/(1-(1/2:ℝ)^α)*(volume E).toReal^α≤C*F0^(1-α)*(volume E).toReal^α
      have hC':K/(1-(1/2:ℝ)^α)≤C:=by
        unfold C
        exact le_add_of_nonneg_right (div_nonneg hK.le (hρ (1-α) hβ0).le)
      have hEq:K*F0^(1-α)/(1-(1/2:ℝ)^α)=K/(1-(1/2:ℝ)^α)*F0^(1-α):=by ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTRestrictedNumerics -/

/-! Numeric core of the actual two restricted exponents interpolation.
The masses are literal dyadic-amplitude level masses in the later
Lebesgue proof. No strong endpoint or weak model result is assumed. -/
noncomputable section
open scoped BigOperators
namespace PlanarFourier.OST
open Finset Real

def amp (j:ℤ) : ℝ := (2:ℝ)^(j:ℝ)

lemma amp_pos (j:ℤ) : 0<amp j := by unfold amp;positivity
lemma amp_sq (j:ℤ) : (amp j)^2= (2:ℝ)^(2*(j:ℝ)) := by
  unfold amp
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
  congr 1;ring

def ampKernel (α:ℝ) (j k:ℤ) : ℝ :=
  ((2:ℝ)^(2*α-1))^(Int.natAbs (j-k))

lemma ampKernel_nonneg (α:ℝ) (j k:ℤ) : 0≤ampKernel α j k := by unfold ampKernel;positivity
lemma ampKernel_symm (α:ℝ) (j k:ℤ) : ampKernel α j k=ampKernel α k j := by
  unfold ampKernel
  rw [show j-k=-(k-j) by ring,Int.natAbs_neg]

lemma ampKernel_row (α:ℝ) (hα:α<1/2) (K:Finset ℤ) (j:ℤ) :
    ∑ k∈K,ampKernel α j k≤2/(1-(2:ℝ)^(2*α-1)) := by
  classical
  let ρ:ℝ := (2:ℝ)^(2*α-1)
  have hρ:0<ρ := by unfold ρ;positivity
  have hρ1:ρ<1 := by
    unfold ρ
    calc
      _<(2:ℝ)^(0:ℝ):=Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      _=1:=Real.rpow_zero _
  have hs : Summable (fun m:ℕ=>ρ^m) := summable_geometric_of_lt_one hρ.le hρ1
  let A:=K.filter (fun k=>k≤j)
  let B:=K.filter (fun k=>j<k)
  have hAB : A∪B=K := by
    ext k
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩);exact h;exact h
    · intro hk
      rcases le_or_gt k j with hj|hj
      · exact Or.inl ⟨hk,hj⟩
      · exact Or.inr ⟨hk,hj⟩
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro k ha hb
    exact (not_lt_of_ge (mem_filter.mp ha).2) (mem_filter.mp hb).2
  let f (k:ℤ):ℕ := (j-k).toNat
  let g (k:ℤ):ℕ := (k-j).toNat
  have hf : Set.InjOn f (A:Set ℤ) := by
    intro a ha b hb hh
    have h1: a≤j := (mem_filter.mp ha).2
    have h2: b≤j := (mem_filter.mp hb).2
    dsimp [f] at hh
    omega
  have hg : Set.InjOn g (B:Set ℤ) := by
    intro a ha b hb hh
    have h1:j<a := (mem_filter.mp ha).2
    have h2:j<b := (mem_filter.mp hb).2
    dsimp [g] at hh;omega
  have hA : (∑ k∈A,ampKernel α j k)≤(1-ρ)⁻¹ := by
    calc
      _=∑ k∈A,ρ^(f k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := (mem_filter.mp hk).2
        unfold ampKernel f ρ
        congr 1
        have hpos:0≤j-k:=sub_nonneg.mpr hk'
        exact_mod_cast (Int.natAbs_of_nonneg hpos).trans (Int.toNat_of_nonneg hpos).symm
      _=∑ m∈A.image f,ρ^m := (sum_image (f:=fun m=>ρ^m) hf).symm
      _≤∑' m:ℕ,ρ^m := hs.sum_le_tsum _ (fun _ _=>by positivity)
      _=_ := tsum_geometric_of_lt_one hρ.le hρ1
  have hB : (∑ k∈B,ampKernel α j k)≤(1-ρ)⁻¹ := by
    calc
      _=∑ k∈B,ρ^(g k) := by
        apply sum_congr rfl
        intro k hk
        have hk' := (mem_filter.mp hk).2
        unfold ampKernel g ρ
        congr 1
        rw [show j-k=-(k-j) by ring,Int.natAbs_neg]
        have hpos:0≤k-j:=sub_nonneg.mpr hk'.le
        exact_mod_cast (Int.natAbs_of_nonneg hpos).trans (Int.toNat_of_nonneg hpos).symm
      _=∑ m∈B.image g,ρ^m := (sum_image (f:=fun m=>ρ^m) hg).symm
      _≤∑' m:ℕ,ρ^m := hs.sum_le_tsum _ (fun _ _=>by positivity)
      _=_ := tsum_geometric_of_lt_one hρ.le hρ1
  rw [←hAB,sum_union hd]
  calc
    _≤(1-ρ)⁻¹+(1-ρ)⁻¹ := add_le_add hA hB
    _=2/(1-(2:ℝ)^(2*α-1)) := by unfold ρ;ring

/-- Exact AM–GM after applying the better exponent for the order of
dyadic amplitude labels. The bound involves the two true L² masses
rather than any approximate or discretized output operator. -/
lemma ampPair_bound {α:ℝ} (ha:0<α) (ha2:α<1/2)
    (j k:ℤ) {u v:ℝ} (hu:0≤u) (hv:0≤v) :
    amp j*amp k*min (u^α*v^(1-α)) (u^(1-α)*v^α)≤
      ampKernel α j k*((amp j)^2*u+(amp k)^2*v) := by
  have ha1 : 0≤1-α := by linarith
  have hpos : 0≤amp j*amp k := mul_nonneg (amp_pos j).le (amp_pos k).le
  let A := (amp j)^2*u
  let B := (amp k)^2*v
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAM (θ:ℝ) (hθ:0≤θ) (hθ1:0≤1-θ) :
      A^θ*B^(1-θ)≤A+B := by
    refine (Real.geom_mean_le_arith_mean2_weighted hθ hθ1 hA hB (by ring)).trans ?_
    nlinarith [mul_nonneg hθ1 hA,mul_nonneg hθ hB]
  have hEq (θ:ℝ) :
      amp j*amp k*(u^θ*v^(1-θ))=
      (2:ℝ)^((1-2*θ)*((j:ℝ)-(k:ℝ)))*(A^θ*B^(1-θ)) := by
    have hAj:A^θ=(2:ℝ)^((j:ℝ)*2*θ)*u^θ:=by
      unfold A amp
      rw [Real.mul_rpow (sq_nonneg _) hu]
      have hp:(((2:ℝ)^(j:ℝ))^2)^θ=(2:ℝ)^((j:ℝ)*2*θ):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),←Real.rpow_mul (by norm_num)] <;> congr 1 <;> ring
      rw [hp]
    have hBk:B^(1-θ)=(2:ℝ)^((k:ℝ)*2*(1-θ))*v^(1-θ):=by
      unfold B amp
      rw [Real.mul_rpow (sq_nonneg _) hv]
      have hp:(((2:ℝ)^(k:ℝ))^2)^(1-θ)=(2:ℝ)^((k:ℝ)*2*(1-θ)):=by
        rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),←Real.rpow_mul (by norm_num)] <;> congr 1 <;> ring
      rw [hp]
    unfold amp
    rw [hAj,hBk]
    calc
      _=(2:ℝ)^((j:ℝ)+(k:ℝ))*(u^θ*v^(1-θ)):=by rw [Real.rpow_add (by norm_num)]
      _=(2:ℝ)^((1-2*θ)*((j:ℝ)-(k:ℝ))+(j:ℝ)*2*θ+(k:ℝ)*2*(1-θ))*(u^θ*v^(1-θ)):=by congr 2;ring
      _=_:=by simp_rw [Real.rpow_add (show 0<(2:ℝ) by norm_num)];ring
  by_cases hj:j≤k
  · have hK : (2:ℝ)^((1-2*α)*((j:ℝ)-(k:ℝ)))=ampKernel α j k := by
      unfold ampKernel
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
      have hcast : (Int.natAbs (j-k):ℝ)=(k:ℝ)-j := by
        have h : (Int.natAbs (j-k):ℤ)=k-j := by omega
        have hh:=congrArg (fun z:ℤ=>(z:ℝ)) h
        simpa only [Int.cast_natCast,Int.cast_sub] using hh
      rw [hcast];congr 1;ring
    calc
      _≤amp j*amp k*(u^α*v^(1-α)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hpos
      _=ampKernel α j k*(A^α*B^(1-α)) := by rw [hEq,hK]
      _≤_ := mul_le_mul_of_nonneg_left (hAM α ha.le ha1) (ampKernel_nonneg _ _ _)
  · have hK : (2:ℝ)^((1-2*(1-α))*((j:ℝ)-(k:ℝ)))=ampKernel α j k := by
      unfold ampKernel
      rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num)]
      have hcast : (Int.natAbs (j-k):ℝ)=(j:ℝ)-k := by
        have h : (Int.natAbs (j-k):ℤ)=j-k := by omega
        have hh:=congrArg (fun z:ℤ=>(z:ℝ)) h
        simpa only [Int.cast_natCast,Int.cast_sub] using hh
      rw [hcast];congr 1;ring
    have he : 1-(1-α)=α := by ring
    calc
      _≤amp j*amp k*(u^(1-α)*v^α) := mul_le_mul_of_nonneg_left (min_le_right _ _) hpos
      _=ampKernel α j k*(A^(1-α)*B^α) := by
        have h:=hEq (1-α)
        rw [he,hK] at h
        exact h
      _≤_ := mul_le_mul_of_nonneg_left (by simpa only [he] using hAM (1-α) ha1 (by rw [he];exact ha.le)) (ampKernel_nonneg _ _ _)

theorem restricted_two_exponent_matrix {α:ℝ} (ha:0<α) (ha2:α<1/2)
    (J K:Finset ℤ) (u v:ℤ→ℝ)
    (hu:∀ j∈J,0≤u j) (hv:∀ k∈K,0≤v k) :
    (∑ j∈J,∑ k∈K,amp j*amp k*min ((u j)^α*(v k)^(1-α)) ((u j)^(1-α)*(v k)^α)) ≤
    (2/(1-(2:ℝ)^(2*α-1)))*((∑ j∈J,(amp j)^2*u j)+(∑ k∈K,(amp k)^2*v k)) := by
  let H:=2/(1-(2:ℝ)^(2*α-1))
  let a (j:ℤ):ℝ := (amp j)^2*u j
  let b (k:ℤ):ℝ := (amp k)^2*v k
  have ha' (j:ℤ) (hj:j∈J):0≤a j := mul_nonneg (sq_nonneg _) (hu _ hj)
  have hb' (k:ℤ) (hk:k∈K):0≤b k := mul_nonneg (sq_nonneg _) (hv _ hk)
  calc
    _≤∑ j∈J,∑ k∈K,ampKernel α j k*(a j+b k) := by
      apply sum_le_sum
      intro j hj
      apply sum_le_sum
      intro k hk
      exact ampPair_bound ha ha2 _ _ (hu _ hj) (hv _ hk)
    _=(∑ j∈J,a j*(∑ k∈K,ampKernel α j k))+
        (∑ k∈K,b k*(∑ j∈J,ampKernel α k j)) := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro k hk
        ring
      · rw [Finset.sum_comm]
        apply sum_congr rfl
        intro k hk
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro j hj
        rw [ampKernel_symm α j k]
        ring
    _≤(∑ j∈J,a j*H)+(∑ k∈K,b k*H) := by
      apply add_le_add <;> apply sum_le_sum
      · intro j hj
        exact mul_le_mul_of_nonneg_left (ampKernel_row α ha2 K j) (ha' _ hj)
      · intro k hk
        exact mul_le_mul_of_nonneg_left (ampKernel_row α ha2 J k) (hb' _ hk)
    _=_ := by simp_rw [←Finset.sum_mul];unfold H a b;ring

end PlanarFourier.OST
end

/- Exact recovered source body: PlanarFourier.OSTActualLevels -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex Filter
open scoped Classical ENNReal BigOperators Topology
noncomputable section

lemma amp_mono : StrictMono amp:=fun j k h=>Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast h)
lemma amp_prev (j:ℤ):amp (j-1)=amp j/2:=by
  unfold amp
  push_cast
  rw [Real.rpow_sub (by norm_num),Real.rpow_one]

def amplitudeLevel (f:TimeL2)(j:ℤ):Set ℝ:={x|amp (j-1)<‖f x‖∧‖f x‖≤amp j}

lemma amplitudeLevel_measurable (f:TimeL2)(j:ℤ):MeasurableSet (amplitudeLevel f j):=
  (measurableSet_lt measurable_const (Lp.stronglyMeasurable f).measurable.norm).inter
    (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const)

lemma amplitudeLevel_disjoint (f:TimeL2):Pairwise (fun j k=>Disjoint (amplitudeLevel f j) (amplitudeLevel f k)):=by
  intro j k hn
  apply Set.disjoint_left.mpr
  intro x hj hk
  rcases lt_or_gt_of_ne hn with h|h
  · have hh:=amp_mono.monotone (show j≤k-1 by omega)
    exact (not_lt_of_ge (hj.2.trans hh)) hk.1
  · have hh:=amp_mono.monotone (show k≤j-1 by omega)
    exact (not_lt_of_ge (hk.2.trans hh)) hj.1

lemma exists_amplitudeLevel (f:TimeL2){x:ℝ}(hx:f x≠0):∃ j:ℤ,x∈amplitudeLevel f j:=by
  have hz:0<‖f x‖:=norm_pos_iff.mpr hx
  let r:=Real.log ‖f x‖/Real.log 2
  let j:ℤ:=⌈r⌉
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hj1:(j:ℝ)-1<r:=by linarith [Int.ceil_lt_add_one r]
  have hj2:r≤j:=Int.le_ceil r
  have he:(2:ℝ)^r=‖f x‖:=by
    unfold r
    rw [Real.rpow_def_of_pos (by norm_num)]
    have h:Real.log 2*(Real.log ‖f x‖/Real.log 2)=Real.log ‖f x‖:=by field_simp [hlog.ne']
    rw [h,Real.exp_log hz]
  refine ⟨j,?_,?_⟩
  · rw [←he];unfold amp;push_cast;exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hj1
  · rw [←he];unfold amp;exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj2

lemma level_mass_energy (f:TimeL2)(j:ℤ):
    ENNReal.ofReal ((amp j)^2/4)*volume (amplitudeLevel f j)≤
      ∫⁻ x in amplitudeLevel f j,ENNReal.ofReal (‖f x‖^2):=by
  rw [←setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (amplitudeLevel_measurable f j)] with x hx
  have h:=hx.1.le
  rw [amp_prev] at h
  apply ENNReal.ofReal_le_ofReal
  have hh:=pow_le_pow_left₀ (div_nonneg (amp_pos j).le (by norm_num)) h 2
  nlinarith

lemma amplitudeLevel_finite (f:TimeL2)(j:ℤ):volume (amplitudeLevel f j)≠∞:=by
  have hh:(∫⁻ x in amplitudeLevel f j,ENNReal.ofReal (‖f x‖^2))≤timeEnergy volume f:=by
    simpa only [Measure.restrict_univ,timeEnergy] using
      lintegral_mono_set (f:=fun x=>ENNReal.ofReal (‖f x‖^2)) (Set.subset_univ (amplitudeLevel f j))
  have h:=(level_mass_energy f j).trans hh
  rw [timeL2_energy] at h
  intro htop
  have hpos:0<(amp j)^2/4:=div_pos (pow_pos (amp_pos j) 2) (by norm_num)
  rw [htop,ENNReal.mul_top ((ENNReal.ofReal_pos.mpr hpos).ne')] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

/-- Exact genuine L² mass budget of arbitrary finite disjoint
dyadic-amplitude levels, with no finite support premise. -/
theorem actual_level_energy (f:TimeL2)(J:Finset ℤ):
    ∑ j∈J,(amp j)^2*(volume (amplitudeLevel f j)).toReal≤4*‖f‖^2:=by
  have h (j:ℤ):ENNReal.ofReal ((amp j)^2*(volume (amplitudeLevel f j)).toReal)≤
      4*(∫⁻ x in amplitudeLevel f j,ENNReal.ofReal (‖f x‖^2)):=by
    have hh:=mul_le_mul_left' (level_mass_energy f j) (4:ℝ≥0∞)
    have hEq:(4:ℝ≥0∞)*(ENNReal.ofReal ((amp j)^2/4)*volume (amplitudeLevel f j))=
        ENNReal.ofReal ((amp j)^2*(volume (amplitudeLevel f j)).toReal):=by
      calc
        _=ENNReal.ofReal (4:ℝ)*(ENNReal.ofReal ((amp j)^2/4)*ENNReal.ofReal (volume (amplitudeLevel f j)).toReal):=by
          rw [ENNReal.ofReal_toReal (amplitudeLevel_finite f j)]
          norm_num
        _=ENNReal.ofReal (4*(((amp j)^2/4)*(volume (amplitudeLevel f j)).toReal)):=by
          rw [←ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (by norm_num)),←ENNReal.ofReal_mul (by norm_num)]
        _=_:=by congr 1;ring
    rw [hEq] at hh
    exact hh
  have hsum:ENNReal.ofReal (∑ j∈J,(amp j)^2*(volume (amplitudeLevel f j)).toReal)≤
      ENNReal.ofReal (4*‖f‖^2):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>by positivity)]
    calc
      _≤∑ j∈J,4*(∫⁻ x in amplitudeLevel f j,ENNReal.ofReal (‖f x‖^2)):=sum_le_sum (fun j _=>h j)
      _≤_:=by
        rw [←Finset.mul_sum,←lintegral_biUnion_finset ((amplitudeLevel_disjoint f).set_pairwise J) (fun j _=>amplitudeLevel_measurable f j)]
        have hh:(∫⁻ x in ⋃ j∈J,amplitudeLevel f j,ENNReal.ofReal (‖f x‖^2))≤timeEnergy volume f:=
          by simpa only [Measure.restrict_univ,timeEnergy] using
            lintegral_mono_set (f:=fun x=>ENNReal.ofReal (‖f x‖^2)) (Set.subset_univ (⋃ j∈J,amplitudeLevel f j))
        rw [timeL2_energy] at hh
        exact (mul_le_mul_left' hh _).trans_eq (by
          have h4:(4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ):=by norm_num
          rw [h4,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))])
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsum

def levelPart (f:TimeL2)(j:ℤ):TimeL2:=
  ((Lp.memLp f).indicator (amplitudeLevel_measurable f j)).toLp ((amplitudeLevel f j).indicator f)

lemma levelPart_ae (f:TimeL2)(j:ℤ):
    levelPart f j=ᵐ[volume](amplitudeLevel f j).indicator f:=
  MemLp.coeFn_toLp _

def normalizedLevel (f:TimeL2)(j:ℤ):TimeL2:=((amp j:ℂ)⁻¹)•levelPart f j

lemma normalizedLevel_restricted (f:TimeL2)(j:ℤ):
    restrictedInput (normalizedLevel f j) (amplitudeLevel f j):=by
  unfold normalizedLevel restrictedInput
  filter_upwards [Lp.coeFn_smul ((amp j:ℂ)⁻¹) (levelPart f j),levelPart_ae f j] with x hx hy
  rw [hx]
  change ‖((amp j:ℂ)⁻¹) • (levelPart f j x)‖≤_
  rw [hy]
  by_cases h:x∈amplitudeLevel f j
  · rw [indicator_of_mem h,indicator_of_mem h,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amp_pos j)]
    exact (inv_mul_le_iff₀ (amp_pos j)).2 (by simpa using h.2)
  · simp [h]

lemma normalizedLevel_scale (f:TimeL2)(j:ℤ):
    (amp j:ℂ)•normalizedLevel f j=levelPart f j:=by
  unfold normalizedLevel
  rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast (amp_pos j).ne'),one_smul]

def finiteLevelInput (f:TimeL2)(J:Finset ℤ):TimeL2:=∑ j∈J,levelPart f j

lemma timeL2_coe_sum {ι:Type*}(s:Finset ι)(f:ι→TimeL2):
    (fun x:ℝ=>(∑i∈s,f i) x)=ᵐ[volume]fun x=>∑i∈s,f i x:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simpa using (Lp.coeFn_zero (μ:=(volume:Measure ℝ)) (p:=2) (E:=ℂ))
  | @insert i s hi ih=>
    simp only [sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑j∈s,f j),ih] with x h hx
    exact h.trans (congrArg (fun z:ℂ=>f i x+z) hx)

lemma finiteLevelInput_ae (f:TimeL2)(J:Finset ℤ):
    finiteLevelInput f J=ᵐ[volume](⋃ j∈J,amplitudeLevel f j).indicator f:=by
  have h:∀ᵐ x∂volume,∀j∈J,levelPart f j x=(amplitudeLevel f j).indicator f x:=
    (eventually_all_finset J).mpr (fun j _=>levelPart_ae f j)
  unfold finiteLevelInput
  filter_upwards [timeL2_coe_sum J (levelPart f),h] with x hx hlev
  rw [hx]
  by_cases he:x∈⋃ j∈J,amplitudeLevel f j
  · obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp he
    rw [indicator_of_mem he,sum_eq_single j]
    · rw [hlev j hj,indicator_of_mem hxj]
    · intro k hk hne
      rw [hlev k hk,indicator_of_not_mem (fun hxk=>Set.disjoint_left.mp (amplitudeLevel_disjoint f hne) hxk hxj)]
    · exact fun hn=>(hn hj).elim
  · rw [indicator_of_not_mem he]
    apply sum_eq_zero
    intro j hj
    rw [hlev j hj,indicator_of_not_mem (fun hh=>he (mem_iUnion₂.mpr ⟨j,hj,hh⟩))]

def levelWindow (n:ℕ):Finset ℤ:=Finset.Icc (-(n:ℤ)) (n:ℤ)

theorem finiteLevelInput_pointwise (f:TimeL2):
    ∀ᵐ x∂volume,Tendsto (fun n:ℕ=>finiteLevelInput f (levelWindow n) x) atTop (𝓝 (f x)):=by
  have hAE:∀ᵐ x∂volume,∀n:ℕ,finiteLevelInput f (levelWindow n) x=(⋃ j∈levelWindow n,amplitudeLevel f j).indicator f x:=
    ae_all_iff.mpr (fun n=>finiteLevelInput_ae f _)
  filter_upwards [hAE] with x hx
  by_cases hzero:f x=0
  · have he:∀ n,finiteLevelInput f (levelWindow n) x=0:=fun n=>by rw [hx];by_cases hh:x∈⋃ j∈levelWindow n,amplitudeLevel f j <;> simp [hh,hzero]
    simpa only [he,hzero] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0))
  · obtain ⟨j,hj⟩:=exists_amplitudeLevel f hzero
    have he:∀ᶠ n:ℕ in atTop,finiteLevelInput f (levelWindow n) x=f x:=by
      filter_upwards [eventually_ge_atTop j.natAbs] with n hn
      rw [hx,indicator_of_mem]
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_Icc.mpr (by omega),hj⟩
    exact tendsto_const_nhds.congr' (he.mono (fun _ h=>h.symm))

theorem finiteLevelInput_tendsto (f:TimeL2):
    Tendsto (fun n:ℕ=>finiteLevelInput f (levelWindow n)) atTop (𝓝 f):=by
  let F(n:ℕ):TimeL2:=finiteLevelInput f (levelWindow n)
  have hAE:∀ᵐ x∂volume,∀n:ℕ,F n x=(⋃ j∈levelWindow n,amplitudeLevel f j).indicator f x:=ae_all_iff.mpr (fun n=>finiteLevelInput_ae f _)
  have hpt:∀ᵐ x∂volume,Tendsto (fun n=>F n x) atTop (𝓝 (f x)):=by
    filter_upwards [hAE] with x hx
    by_cases hzero:f x=0
    · have he:∀ n,F n x=0:=fun n=>by rw [hx];by_cases hh:x∈⋃ j∈levelWindow n,amplitudeLevel f j <;> simp [hh,hzero]
      simpa only [he,hzero] using (tendsto_const_nhds : Tendsto (fun _:ℕ=>(0:ℂ)) atTop (𝓝 0))
    · obtain ⟨j,hj⟩:=exists_amplitudeLevel f hzero
      have he:∀ᶠ n:ℕ in atTop,F n x=f x:=by
        filter_upwards [eventually_ge_atTop j.natAbs] with n hn
        rw [hx,indicator_of_mem]
        exact mem_iUnion₂.mpr ⟨j,Finset.mem_Icc.mpr (by omega),hj⟩
      exact tendsto_const_nhds.congr' (he.mono (fun _ h=>h.symm))
  have hdom(n:ℕ):∀ᵐ x∂volume,‖(F n-f) x‖^2≤‖f x‖^2:=by
    filter_upwards [hAE,Lp.coeFn_sub (F n) f] with x hx hsub
    rw [hsub]
    change ‖F n x-f x‖^2≤_
    rw [hx]
    by_cases hh:x∈⋃ j∈levelWindow n,amplitudeLevel f j
    · simp [hh]
    · simp [hh,norm_neg]
  have hLim: Tendsto (fun n=>∫ x,‖(F n-f) x‖^2) atTop (𝓝 0):=by
    have hpt':∀ᵐ x∂volume,Tendsto (fun n=>‖(F n-f) x‖^2) atTop (𝓝 0):=by
      filter_upwards [hpt,ae_all_iff.mpr (fun n=>Lp.coeFn_sub (F n) f)] with x hx he
      simp_rw [he]
      have hh:= (hx.sub (tendsto_const_nhds : Tendsto (fun _:ℕ=>f x) atTop (𝓝 (f x)))).norm.pow 2
      simpa using hh
    simpa using tendsto_integral_of_dominated_convergence (fun x=>‖f x‖^2)
      (fun n=>((Lp.stronglyMeasurable (F n-f)).measurable.norm.pow_const 2).aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))
      (fun n=>(hdom n).mono (fun x hx=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hx)) hpt'
  have hNorm:Tendsto (fun n=>‖F n-f‖^2) atTop (𝓝 0):=by
    have he(n:ℕ):‖F n-f‖^2=∫ x,‖(F n-f) x‖^2:=timeL2_norm_sq_integral (F n-f)
    simpa only [he] using hLim
  have hN:Tendsto (fun n=>‖F n-f‖) atTop (𝓝 0):=by
    have hh:∀ n,Real.sqrt (‖F n-f‖^2)=‖F n-f‖:=fun n=>Real.sqrt_sq (norm_nonneg _)
    simpa only [Function.comp_def,hh,Real.sqrt_zero] using (Real.continuous_sqrt.continuousAt.tendsto.comp hNorm)
  exact tendsto_iff_norm_sub_tendsto_zero.2 hN

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTStrongFinitePairs -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex Filter
open scoped Classical ENNReal BigOperators Topology
noncomputable section

def actualModel {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(f:TimeL2)(x:ℝ):ℂ:=stageOutput S ξ a (packetCoefficient f) x

lemma actualModel_smul {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(c:ℂ)(f:TimeL2)(x:ℝ):
    actualModel S ξ a (c•f) x=c*actualModel S ξ a f x:=by
  unfold actualModel stageOutput packetCoefficient
  simp_rw [inner_smul_right]
  rw [mul_sum]
  apply sum_congr rfl
  intro P hP
  ring
lemma actualModel_sum {ρ:TreeClass}{N:ℕ}{ι:Type*}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(J:Finset ι)(f:ι→TimeL2)(x:ℝ):
    actualModel S ξ a (∑ j∈J,f j) x=∑ j∈J,actualModel S ξ a (f j) x:=by
  unfold actualModel stageOutput packetCoefficient
  simp_rw [inner_sum,sum_mul]
  exact sum_comm
lemma actualModel_measurable {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))(f:TimeL2):
    Measurable (actualModel S ξ a f):=stageOutput_measurable _ _ _ _ hξ ha

lemma finiteLevel_model_formula {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(J:Finset ℤ)(f:TimeL2)(x:ℝ):
    actualModel S ξ a (finiteLevelInput f J) x=
      ∑ j∈J,(amp j:ℂ)*actualModel S ξ a (normalizedLevel f j) x:=by
  unfold finiteLevelInput
  rw [actualModel_sum]
  apply sum_congr rfl
  intro j hj
  rw [←normalizedLevel_scale f j,actualModel_smul]

lemma finiteLevel_model_norm {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(ξ:Fin (N+1)→ℝ→ℝ)
    (a:Fin N→ℝ→ℂ)(J:Finset ℤ)(f:TimeL2)(x:ℝ):
    ‖actualModel S ξ a (finiteLevelInput f J) x‖≤
       ∑ j∈J,amp j*‖actualModel S ξ a (normalizedLevel f j) x‖:=by
  rw [finiteLevel_model_formula]
  refine (norm_sum_le _ _).trans_eq ?_
  apply sum_congr rfl
  intro j hj
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amp_pos j)]

lemma finiteLevel_norm_bound (f:TimeL2)(J:Finset ℤ):
    ∀ᵐ x∂volume,‖finiteLevelInput f J x‖≤∑ j∈J,(amplitudeLevel f j).indicator (fun _=>amp j) x:=by
  filter_upwards [finiteLevelInput_ae f J] with x hx
  rw [hx]
  by_cases h:x∈⋃ j∈J,amplitudeLevel f j
  · obtain ⟨j,hj,hxj⟩:=mem_iUnion₂.mp h
    rw [indicator_of_mem h]
    refine hxj.2.trans ?_
    have hterm:(amplitudeLevel f j).indicator (fun _=>amp j) x=amp j:=indicator_of_mem hxj _
    rw [←hterm]
    apply single_le_sum (f:=fun k=>(amplitudeLevel f k).indicator (fun _=>amp k) x) _ hj
    intro k hk
    dsimp only
    by_cases hh:x∈amplitudeLevel f k
    · rw [indicator_of_mem hh];exact (amp_pos k).le
    · rw [indicator_of_not_mem hh]
  · rw [indicator_of_not_mem h,norm_zero]
    exact sum_nonneg (fun j _=>by by_cases hh:x∈amplitudeLevel f j <;> simp [hh,(amp_pos j).le])

/-- The real finite amplitude bilinear step, using literal input and
test-function L² masses. There is no operator endpoint assumption. -/
theorem actual_finite_pair_bound (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀P∈S,P.bounded M)→(∀P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ f h:TimeL2,∀J K:Finset ℤ,
      (∫⁻ x,ENNReal.ofReal (‖actualModel S ξ a (finiteLevelInput f J) x‖*‖finiteLevelInput h K x‖))≤
      ENNReal.ofReal (C*(‖f‖^2+‖h‖^2)):=by
  obtain ⟨C0,hC0,H0⟩:=actual_two_restricted_full q r hqr hr hTree
  let α:=stageAlpha r
  have hα:=stageAlpha_range hr
  have hR:0<(2:ℝ)^(2*α-1)∧(2:ℝ)^(2*α-1)<1:=by
    refine ⟨Real.rpow_pos_of_pos (by norm_num) _,?_⟩
    rw [←Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by unfold α at *;linarith [hα.2])
  let R:=2/(1-(2:ℝ)^(2*α-1))
  have hRp:0<R:=div_pos (by norm_num) (sub_pos.mpr hR.2)
  refine ⟨4*C0*R,by positivity,
    fun ρ S M L hS hB hL N ξ a hξ ha hInc hBudget f h J K=>?_⟩
  let u(j:ℤ):ℝ:=(volume (amplitudeLevel f j)).toReal
  let v(k:ℤ):ℝ:=(volume (amplitudeLevel h k)).toReal
  let p(j:ℤ)(k:ℤ):ℝ:=min ((u j)^α*(v k)^(1-α)) ((u j)^(1-α)*(v k)^α)
  let G(j:ℤ)(x:ℝ):ℝ:=‖actualModel S ξ a (normalizedLevel f j) x‖
  have hpair (j k:ℤ): (∫⁻ x in amplitudeLevel h k,ENNReal.ofReal (G j x))≤ENNReal.ofReal (C0*p j k):=by
    have H:=H0 ρ S M L hS hB hL ξ a hξ ha hInc hBudget
      (amplitudeLevel f j) (amplitudeLevel h k) (amplitudeLevel_measurable f j) (amplitudeLevel_measurable h k)
      (amplitudeLevel_finite f j) (amplitudeLevel_finite h k) (normalizedLevel f j) (normalizedLevel_restricted f j)
    change (∫⁻ x in amplitudeLevel h k,ENNReal.ofReal (G j x))≤ENNReal.ofReal (C0*u j^α*v k^(1-α))∧
      (∫⁻ x in amplitudeLevel h k,ENNReal.ofReal (G j x))≤ENNReal.ofReal (C0*u j^(1-α)*v k^α) at H
    unfold p
    by_cases hab:u j^α*v k^(1-α)≤u j^(1-α)*v k^α
    · rw [min_eq_left hab]
      simpa only [mul_assoc] using H.1
    · rw [min_eq_right (le_of_not_ge hab)]
      simpa only [mul_assoc] using H.2
  have hpoint:∀ᵐ x∂volume,
      ENNReal.ofReal (‖actualModel S ξ a (finiteLevelInput f J) x‖*‖finiteLevelInput h K x‖)≤
      ∑ j∈J,∑ k∈K,ENNReal.ofReal (amp j*amp k)*
        (amplitudeLevel h k).indicator (fun y=>ENNReal.ofReal (G j y)) x:=by
    filter_upwards [finiteLevel_norm_bound h K] with x hx
    have hF:=finiteLevel_model_norm S ξ a J f x
    have hh:=mul_le_mul hF hx (norm_nonneg _) (sum_nonneg (fun j _=>mul_nonneg (amp_pos j).le (norm_nonneg _)))
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    have hi(k:ℤ):0≤(amplitudeLevel h k).indicator (fun _=>amp k) x:=by
      by_cases hk:x∈amplitudeLevel h k
      · rw [indicator_of_mem hk];exact (amp_pos k).le
      · rw [indicator_of_not_mem hk]
    rw [Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg (mul_nonneg (amp_pos j).le (norm_nonneg _)) (sum_nonneg (fun k _=>hi k)))]
    apply sum_congr rfl
    intro j hj
    rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (mul_nonneg (amp_pos j).le (norm_nonneg _)) (hi k))]
    apply sum_congr rfl
    intro k hk
    by_cases he:x∈amplitudeLevel h k
    · rw [indicator_of_mem he,indicator_of_mem he,←ENNReal.ofReal_mul (mul_nonneg (amp_pos j).le (amp_pos k).le)]
      congr 1
      unfold G
      ring
    · simp [he]
  have hInt: (∫⁻x,ENNReal.ofReal (‖actualModel S ξ a (finiteLevelInput f J) x‖*‖finiteLevelInput h K x‖))≤
      ENNReal.ofReal (C0*(∑j∈J,∑k∈K,amp j*amp k*p j k)):=by
    refine (lintegral_mono_ae hpoint).trans ?_
    have hm(j k:ℤ):Measurable (fun x=>ENNReal.ofReal (amp j*amp k)*
        (amplitudeLevel h k).indicator (fun y=>ENNReal.ofReal (G j y)) x):=
      measurable_const.mul ((ENNReal.measurable_ofReal.comp ((actualModel_measurable S ξ a hξ ha _).norm)).indicator (amplitudeLevel_measurable h k))
    have hp(j k:ℤ):0≤p j k:=by unfold p;exact le_min (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    have hpos(j k:ℤ):0≤amp j*amp k*p j k:=mul_nonneg (mul_nonneg (amp_pos j).le (amp_pos k).le) (hp j k)
    rw [lintegral_finset_sum]
    · rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hC0.le (sum_nonneg (fun k _=>hpos j k)))]
      apply sum_le_sum
      intro j hj
      rw [lintegral_finset_sum K (fun k _=>hm j k)]
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg hC0.le (hpos j k))]
      apply sum_le_sum
      intro k hk
      have hmeas:Measurable ((amplitudeLevel h k).indicator (fun y=>ENNReal.ofReal (G j y))):=
        ((ENNReal.measurable_ofReal.comp ((actualModel_measurable S ξ a hξ ha _).norm)).indicator (amplitudeLevel_measurable h k))
      rw [lintegral_const_mul _ hmeas,lintegral_indicator (amplitudeLevel_measurable h k)]
      refine (mul_le_mul_left' (hpair j k) _).trans_eq ?_
      rw [←ENNReal.ofReal_mul (mul_nonneg (amp_pos j).le (amp_pos k).le)]
      congr 1;ring
    · intro j hj
      exact Finset.measurable_sum K (fun k _=>hm j k)
  have hNum:=restricted_two_exponent_matrix hα.1 hα.2 J K u v (fun j _=>ENNReal.toReal_nonneg) (fun k _=>ENNReal.toReal_nonneg)
  have hF:=actual_level_energy f J
  have hH:=actual_level_energy h K
  refine hInt.trans (ENNReal.ofReal_le_ofReal ?_)
  have hh:=hNum.trans (mul_le_mul_of_nonneg_left (add_le_add hF hH) hRp.le)
  exact (mul_le_mul_of_nonneg_left hh hC0.le).trans_eq (by ring)

end
end PlanarFourier.OST


/- Exact recovered source body: PlanarFourier.OSTStrongActualModel -/
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex Filter
open scoped Classical ENNReal BigOperators Topology
noncomputable section

lemma actualModel_memLp {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))(q:ℝ)(hq:0<q)
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)
    (hξ:∀i,Measurable (ξ i))(ha:∀i,Measurable (a i))
    (hInc:∀x,StrictMono (fun i=>ξ i x))(hBudget:∀x,∑i:Fin N,‖a i x‖^q≤1)
    (f:TimeL2):MemLp (actualModel S ξ a f) 2 volume:=by
  unfold actualModel stageOutput
  apply memLp_finset_sum
  intro P hP
  have hp:MemLp (fun x=>packetCoefficient f P*tilePhysical P x) 2 volume:=
    (tileSchwartz P).memLp 2 volume |>.const_smul (packetCoefficient f P)
  apply hp.of_le
  · exact ((measurable_const.mul (tilePhysical_measurable P)).mul (tileJumpFactor_measurable P hξ ha)).aestronglyMeasurable
  · exact ae_of_all _ (fun x=>by rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (tileJumpFactor_norm_le_one P ξ a x q hq (hInc x) (hBudget x)))

lemma finiteModel_continuous_input {ρ:TreeClass}{N:ℕ}(S:Finset (MultiTile ρ))
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)(x:ℝ):
    Continuous (fun f:TimeL2=>actualModel S ξ a f x):=by
  unfold actualModel stageOutput packetCoefficient
  apply continuous_finset_sum
  intro P hP
  exact ((continuous_const.inner continuous_id).mul continuous_const).mul continuous_const

lemma lintegral_of_bounded_limit {X:Type*}[MeasurableSpace X]{μ:Measure X}
    (F:ℕ→X→ℝ≥0∞)(G:X→ℝ≥0∞)(B:ℝ≥0∞)
    (hm:∀ n,Measurable (F n))(ht:∀ᵐ x∂μ,Tendsto (fun n=>F n x) atTop (𝓝 (G x)))
    (hB:∀n,(∫⁻x,F n x∂μ)≤B):
    (∫⁻x,G x∂μ)≤B:=by
  calc
    _=∫⁻ x,liminf (fun n=>F n x) atTop∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [ht] with x hx
      exact hx.liminf_eq.symm
    _≤liminf (fun n=>(∫⁻ x,F n x∂μ)) atTop:=lintegral_liminf_le hm
    _≤B:=by
      have h:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hB)
      simpa using h

/-- Finite input amplitude sums tested against an entirely
arbitrary true L² function, by the actual pointwise convergence
of its finite amplitude sums and Fatou. -/
theorem actual_finite_input_pair (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀P∈S,P.bounded M)→(∀P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ f h:TimeL2,∀J:Finset ℤ,
      (∫⁻ x,ENNReal.ofReal (‖actualModel S ξ a (finiteLevelInput f J) x‖*‖h x‖))≤
      ENNReal.ofReal (C*(‖f‖^2+‖h‖^2)):=by
  obtain ⟨C,hC,H⟩:=actual_finite_pair_bound q r hqr hr hTree
  refine ⟨C,hC,fun ρ S M L hS hB hL N ξ a hξ ha hInc hBudget f h J=>?_⟩
  let F(n:ℕ)(x:ℝ):ℝ≥0∞:=ENNReal.ofReal
    (‖actualModel S ξ a (finiteLevelInput f J) x‖*‖finiteLevelInput h (levelWindow n) x‖)
  let G(x:ℝ):ℝ≥0∞:=ENNReal.ofReal
    (‖actualModel S ξ a (finiteLevelInput f J) x‖*‖h x‖)
  apply lintegral_of_bounded_limit F G
  · intro n
    exact ENNReal.measurable_ofReal.comp ((actualModel_measurable S ξ a hξ ha _).norm.mul
      (Lp.stronglyMeasurable (finiteLevelInput h (levelWindow n))).measurable.norm)
  · filter_upwards [finiteLevelInput_pointwise h] with x hx
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.mul hx.norm)
  · intro n
    exact H ρ S M L hS hB hL ξ a hξ ha hInc hBudget f h J (levelWindow n)

/-- Strong L² bound for finite amplitude inputs with original
input norm at most one. The test is the true normalized L² model
output; its existence requires only the finite packet sum, not
the sought uniform model bound. -/
theorem actual_unit_finite_model (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M L:ℤ,
      separated S→(∀P∈S,P.bounded M)→(∀P∈S,L≤P.time.scale)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ f:TimeL2,‖f‖≤1→∀J:Finset ℤ,
      timeEnergy volume (actualModel S ξ a (finiteLevelInput f J))≤ENNReal.ofReal (C^2):=by
  obtain ⟨K,hK,HK⟩:=actual_finite_input_pair q r hqr hr hTree
  refine ⟨2*K,by positivity,fun ρ S M L hS hB hL N ξ a hξ ha hInc hBudget f hf J=>?_⟩
  let u:=actualModel S ξ a (finiteLevelInput f J)
  let hmem:=actualModel_memLp S q hqr.symm.pos ξ a hξ ha hInc hBudget (finiteLevelInput f J)
  let U:TimeL2:=hmem.toLp u
  have hAE:U=ᵐ[volume]u:=MemLp.coeFn_toLp hmem
  have hEnergy:timeEnergy volume u=ENNReal.ofReal (‖U‖^2):=by
    rw [←timeEnergy_congr hAE,timeL2_energy]
  by_cases hU:U=0
  · rw [hEnergy,hU,norm_zero,zero_pow (by decide:2≠0),ENNReal.ofReal_zero]
    exact zero_le _
  · have hUp:0<‖U‖:=norm_pos_iff.mpr hU
    let h:TimeL2:=((‖U‖:ℂ)⁻¹)•U
    have hhn:‖h‖=1:=by
      unfold h
      rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hUp,inv_mul_cancel₀ hUp.ne']
    have hPair:=HK ρ S M L hS hB hL ξ a hξ ha hInc hBudget f h J
    have hPairEq:(∫⁻ x,ENNReal.ofReal (‖u x‖*‖h x‖))=ENNReal.ofReal ‖U‖:=by
      have he:∀ᵐ x∂volume,ENNReal.ofReal (‖u x‖*‖h x‖)=
        ENNReal.ofReal (‖U‖⁻¹)*ENNReal.ofReal (‖U x‖^2):=by
        filter_upwards [hAE,Lp.coeFn_smul ((‖U‖:ℂ)⁻¹) U] with x hx hs
        rw [←hx,hs]
        change ENNReal.ofReal (‖U x‖*‖((‖U‖:ℂ)⁻¹)•(U x)‖)=_
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hUp,
          ←ENNReal.ofReal_mul (inv_nonneg.mpr hUp.le)]
        congr 1;ring
      have hm:Measurable (fun x=>ENNReal.ofReal (‖U x‖^2)):=ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable U).measurable.norm.pow_const 2)
      rw [lintegral_congr_ae he,lintegral_const_mul _ hm]
      change ENNReal.ofReal (‖U‖⁻¹)*timeEnergy volume U=ENNReal.ofReal ‖U‖
      rw [timeL2_energy,←ENNReal.ofReal_mul (inv_nonneg.mpr hUp.le)]
      congr 1
      field_simp [hUp.ne'] <;> ring
    change (∫⁻ x,ENNReal.ofReal (‖u x‖*‖h x‖))≤ENNReal.ofReal (K*(‖f‖^2+‖h‖^2)) at hPair
    rw [hPairEq,hhn,one_pow] at hPair
    have hBound:‖U‖≤2*K:=by
      have hh:‖U‖≤K*(‖f‖^2+1):=(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hPair
      have hf2:‖f‖^2≤1:=pow_le_one₀ (norm_nonneg _) hf
      nlinarith [mul_le_mul_of_nonneg_left hf2 hK.le]
    rw [hEnergy]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hBound 2)

/-- Actual separated finite packet model strong L² endpoint for
all r>2, conditional only on the exact independently established
single-tree theorem. All size/density/selection/exceptional-set
and two-exponent interpolation arguments are in the present closure. -/
theorem OST_actual_separated_model_L2_of_tree (q r:ℝ)(hqr:r.HolderConjugate q)(hr:2<r)
    (hTree:verifiedTreeL1Endpoint q r):
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S:Finset (MultiTile ρ),∀M:ℤ,
      separated S→(∀P∈S,P.bounded M)→
      ∀{N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→
      (∀x,StrictMono (fun i=>ξ i x))→(∀x,∑i:Fin N,‖a i x‖^q≤1)→
      ∀ f:TimeL2,
      (∫⁻ x,ENNReal.ofReal (‖actualModel S ξ a f x‖^2))≤ENNReal.ofReal (C^2)*timeEnergy volume f:=by
  obtain ⟨C,hC,H⟩:=actual_unit_finite_model q r hqr hr hTree
  refine ⟨C,hC,fun ρ S M hS hB N ξ a hξ ha hInc hBudget f=>?_⟩
  by_cases hS0:S.Nonempty
  · obtain ⟨P,hP,hmin⟩:=S.exists_min_image (fun P:MultiTile ρ=>P.time.scale) hS0
    let L:=P.time.scale
    have hL:∀Q∈S,L≤Q.time.scale:=hmin
    have hUnit(g:TimeL2)(hg:‖g‖≤1):
        timeEnergy volume (actualModel S ξ a g)≤ENNReal.ofReal (C^2):=by
      let F(n:ℕ)(x:ℝ):ℝ≥0∞:=ENNReal.ofReal (‖actualModel S ξ a (finiteLevelInput g (levelWindow n)) x‖^2)
      let G(x:ℝ):ℝ≥0∞:=ENNReal.ofReal (‖actualModel S ξ a g x‖^2)
      apply lintegral_of_bounded_limit F G
      · intro n
        exact ENNReal.measurable_ofReal.comp ((actualModel_measurable S ξ a hξ ha _).norm.pow_const 2)
      · exact ae_of_all _ (fun x=>by
          have ht:=((finiteModel_continuous_input S ξ a x).continuousAt.tendsto).comp (finiteLevelInput_tendsto g)
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.norm.pow 2))
      · intro n
        exact H ρ S M L hS hB hL ξ a hξ ha hInc hBudget g hg (levelWindow n)
    by_cases hf0:f=0
    · subst f
      have hz(x:ℝ):actualModel S ξ a (0:TimeL2) x=0:=by unfold actualModel stageOutput packetCoefficient;simp
      simp_rw [hz,norm_zero,zero_pow (by decide:2≠0),ENNReal.ofReal_zero,lintegral_zero]
      exact zero_le _
    · have hfpos:0<‖f‖:=norm_pos_iff.mpr hf0
      let g:TimeL2:=((‖f‖:ℂ)⁻¹)•f
      have hgn:‖g‖=1:=by
        unfold g
        rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hfpos,inv_mul_cancel₀ hfpos.ne']
      have hfg:f=(‖f‖:ℂ)•g:=by
        unfold g
        rw [smul_smul,mul_inv_cancel₀ (by exact_mod_cast hfpos.ne'),one_smul]
      have he(x:ℝ):ENNReal.ofReal (‖actualModel S ξ a f x‖^2)=
          ENNReal.ofReal (‖f‖^2)*ENNReal.ofReal (‖actualModel S ξ a g x‖^2):=by
        conv_lhs => rw [hfg,actualModel_smul]
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hfpos,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
      simp_rw [he]
      have hm:Measurable (fun x=>ENNReal.ofReal (‖actualModel S ξ a g x‖^2)):=ENNReal.measurable_ofReal.comp ((actualModel_measurable S ξ a hξ ha g).norm.pow_const 2)
      rw [lintegral_const_mul _ hm,timeL2_energy]
      refine (mul_le_mul_left' (hUnit g hgn.le) _).trans_eq (mul_comm _ _)
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hS0
    subst S
    simp [actualModel,stageOutput]

end
end PlanarFourier.OST

