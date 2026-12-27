import Caloric.ActualNormalizedClockList
import Caloric.ActualPositiveTransportSchur

/-! Actual fixed normalized clock list row bound on each genuine
closed phase cell. The restart depends only on the fixed phase and
integer half-step, never on a variable RN representative. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function Metric

def normalizedNewestOpen {B N:ℕ}(hN:0<N)(w:ClockListPhase N):Set ℝ:=
  clockOpenWindows (normalizedListLength B N (listNewest hN)) (normalizedListOnset B N w (listNewest hN))

lemma normalizedNewestOpen_measurable {B N:ℕ}(hN:0<N)(w:ClockListPhase N):
    MeasurableSet (normalizedNewestOpen (B:=B) hN w):=(clockOpenWindows_open _ _).measurableSet

lemma normalizedNewestOpen_subset {B N:ℕ}(hN:0<N)(w:ClockListPhase N):
    normalizedNewestOpen (B:=B) hN w⊆listWindowOpen (normalizedListLength B N) (normalizedListOnset B N w) :=
  fun t ht=>mem_iUnion.mpr ⟨listNewest hN,ht⟩

lemma negative_nine_sixteen_half_bound {r:ℝ}(hr:1/2≤r):
    r^(-9/16:ℝ)≤2 := by
  have hp:0<r:=by linarith
  calc
    _≤(1/2:ℝ)^(-9/16:ℝ):=rpow_le_rpow_of_nonpos (by norm_num) hr (by norm_num)
    _≤(1/2:ℝ)^(-1:ℝ):=rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    _=_:=by norm_num [rpow_neg_one]

lemma totalUnitSurvivorDensity_domain_congr {k:ℕ}{Ω Ω':Set (SpaceTime 1)}
    (d:ℝ)(opened:Set ℝ)(κ:(Fin k→Bool)→Kernel ℝ (Spatial 1))
    [∀e,IsMarkovKernel (κ e)](hΩ:IsOpen Ω)(hΩ':IsOpen Ω')(h:Ω=Ω'):
    totalUnitSurvivorDensity d opened κ hΩ=totalUnitSurvivorDensity d opened κ hΩ' := by
  subst Ω'
  rfl

theorem actual_normalized_unit_row_cell {K N k:ℕ}(hK:16≤K)(hN:0<N)(hk:0<k){ρ:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hSepρ:2*ρ≤(1/2:ℝ)^18)
    (w:ClockListPhase N)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (hSupp:∀e s,∀ᵐx∂κ e s,x∈actualSpatialGroup ρ e)
    (e:Fin k→ Bool){g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (i:MergedEnd (normalizedListLength (2*K) N) (normalizedListOnset (2*K) N w)×ℕ):
    let len:=normalizedListLength (2*K) N
    let u:=normalizedListOnset (2*K) N w
    let C:=actualRescaledCantor ρ k
    let Ω:=actualListDomain C len (normalizedListOnset (2*K) N) w
    let L:=√(normalizedListScale (2*K) N:ℝ)
    let opened:=normalizedNewestOpen (B:=2*K) hN w
    let test:=(actualClosedCell len u i).indicator g
    fullGroupUnitAction Ω (actualSpatialGroup ρ e) opened κ test≤
      ∫⁻t,ENNReal.ofReal (2^60*L^2)*actualClosedAgeWeight len u (9/16) t*test t := by
  dsimp
  let B:=2*K
  let len:=normalizedListLength B N
  let u:=normalizedListOnset B N w
  let C:=actualRescaledCantor ρ k
  let Ω:=actualListDomain C len (normalizedListOnset B N) w
  let L:=√(normalizedListScale B N:ℝ)
  let opened:=normalizedNewestOpen (B:=B) hN w
  let D:=actualClosedCell len u i
  let a:=i.1.val
  let b:=nextWindowStart u a
  let d:=phaseRestart a i.2
  let v:ℝ≥0:=min 1 ((b-d).toNNReal)
  let test:=D.indicator g
  have hB:1≤B:=by unfold B;omega
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=actualRescaledCantor_compact hρ hρ1
  have hCn:C.Nonempty:=by
    obtain ⟨x,hx⟩:=actualSpatialGroup_nonempty ρ (fun _=>false:Fin k→ Bool)
    exact ⟨x,mem_iUnion.mpr ⟨_,hx⟩⟩
  have hL:1≤L:=by unfold L;simpa using sqrt_le_sqrt (show (1:ℝ)≤(normalizedListScale B N:ℝ) from normalizedListScale_ge_one hB)
  have hA:1≤normalizedListScale B N:=normalizedListScale_ge_one hB
  have hΩ:IsOpen Ω:=actualListDomain_open hC.isClosed len (normalizedListOnset B N) w
  have hDom:Ω=(compactAbsorbingTarget C B (normalizedListScale B N:ℝ) (normalizedListOnsetAll B N w) (some N))ᶜ :=
    normalizedListDomain_eq_source B N w
  have hΩc:Ωᶜ.Nonempty:=by
    rw [hDom,compl_compl]
    exact actual_list_target_nonempty hK (by linarith :0<normalizedListScale B N)
      _ (normalizedListOnsetAll_source_gap hB w) hC hCn
  have hOpen:MeasurableSet opened:=normalizedNewestOpen_measurable hN w
  have hLen(j:Fin N):1≤len j:=normalizedListLength_ge_one hB j
  have hGap(j:Fin N)(m n:ℤ)(hmn:m<n):((n-m:ℤ):ℝ)≤u j n-u j m:=
    normalizedListOnset_integer_gap hB w j hmn
  have hFuture:=normalizedList_future_starts hB hN w
  have hStrip:=actual_closed_phase_strip len u i.1.property (nextWindowStart_isLeast u hGap hFuture a)
  have hD:MeasurableSet D:=actualClosedCell_measurable len u i
  have ht:Measurable test:=hg.indicator hD
  have had:a≤d:=by unfold d phaseRestart;linarith [show (0:ℝ)≤(i.2:ℝ)/2 by positivity]
  have hv:v≤1:=min_le_left _ _
  have hSource:∀ᵐy∂volume,totalUnitSurvivorDensity d opened κ hΩ y≤
      ENNReal.ofReal (2^48*L^2*(1+infDist y C)^(3/4:ℝ)) := by
    have hh:=actual_total_unit_survivor_bound (N:=N) hk hK hρ hSmall hSepρ hA
      (normalizedListOnsetAll B N w) (normalizedListOnsetAll_source_gap hB w) d opened hOpen κ hSupp
    let Ω':Set (SpaceTime 1):=(compactAbsorbingTarget C B (normalizedListScale B N:ℝ) (normalizedListOnsetAll B N w) (some N))ᶜ
    have hΩ':IsOpen Ω':=(compactAbsorbingTarget_closed hC.isClosed B (normalizedListScale B N:ℝ)
      (normalizedListOnsetAll B N w) (some N)).isOpen_compl
    rw [totalUnitSurvivorDensity_domain_congr d opened κ hΩ hΩ' hDom]
    exact hh
  change fullGroupUnitAction Ω (actualSpatialGroup ρ e) opened κ test≤
    ∫⁻t,ENNReal.ofReal (2^60*L^2)*actualClosedAgeWeight len u (9/16) t*test t
  by_cases hdb:d≤b
  · have hvb:d+(v:ℝ)≤b:=by
      unfold v
      rw [NNReal.coe_min,NNReal.coe_one,Real.coe_toNNReal _ (sub_nonneg.2 hdb)]
      linarith [min_le_right (1:ℝ) (b-d)]
    have hClosedD:Disjoint (Icc d (d+(v:ℝ))) (listWindowOpen len u):=hStrip.mono_left (Icc_subset_Icc had hvb)
    have hClosed:Disjoint (Icc d (d+(v:ℝ))) opened:=hClosedD.mono_right (normalizedNewestOpen_subset hN w)
    have hPhase:∀r:ℝ≥0,r≤v→∀y:Spatial 1,(y,timeMake (d+(r:ℝ)))∉Ω↔y∈C := by
      intro r hr y
      have hr':(r:ℝ)≤(v:ℝ):=by exact_mod_cast hr
      have hh:d+(r:ℝ)∉listWindowOpen len u:=fun h=>
        Set.disjoint_left.mp hClosedD ⟨by linarith [r.property],by linarith⟩ h
      change ¬(y∉C∨d+(r:ℝ)∈listWindowOpen len u)↔y∈C
      simp [hh]
    have hTest:∀t,t∉Ioc d (d+(v:ℝ))→ test t=0 := by
      intro t ht
      apply indicator_of_notMem
      intro h
      have hE:=phaseCell_elapsed_bounds h
      apply ht
      constructor
      · linarith [hE.1]
      · unfold v;rw [NNReal.coe_min,NNReal.coe_one,Real.coe_toNNReal _ (sub_nonneg.2 hdb)]
        have hmin:t-d≤min 1 (b-d):=le_min hE.2.1 (by linarith [h.1.2])
        linarith
    apply (actual_full_unit_phase_row_bound hk hρ hSmall hL hΩ hΩc d hv opened hOpen κ e ht hTest hClosed hPhase hSource).trans
    apply lintegral_mono
    intro t
    change ENNReal.ofReal (2^59*L^2*(t-d)^(-9/16:ℝ))*test t≤
      ENNReal.ofReal (2^60*L^2)*actualClosedAgeWeight len u (9/16) t*test t
    by_cases htD:t∈D
    · have hE:=phaseCell_elapsed_bounds htD
      have hStripT:t∈actualClosedStrip len u i.1:=htD.1
      rw [actualClosedAgeWeight_on_strip len u hLen hGap hFuture (9/16) i.1 hStripT,
        ←ENNReal.ofReal_mul (by positivity :0≤2^60*L^2)]
      apply mul_le_mul' _ le_rfl
      apply ENNReal.ofReal_le_ofReal
      by_cases hJ:i.2=0
      · obtain ⟨he,hle⟩:=hE.2.2.1 hJ
        change t-d=t-a at he
        rw [he,min_eq_right hle]
        rw [show -(9/16:ℝ)=(-9/16:ℝ) by ring]
        apply mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ)^59≤2^60) (sq_nonneg L))
          (rpow_nonneg (sub_nonneg.2 hStripT.1.le) _)
      · obtain ⟨hr,ha1⟩:=hE.2.2.2 hJ
        have hR:=negative_nine_sixteen_half_bound hr.le
        rw [min_eq_left ha1.le,one_rpow]
        nlinarith [mul_le_mul_of_nonneg_left hR (show 0≤2^59*L^2 from by positivity)]
    · rw [show test t=0 from indicator_of_notMem htD _,mul_zero,mul_zero]
  · have hempty:D=∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro t ht
      have hE:=phaseCell_elapsed_bounds ht
      linarith [ht.1.2,hE.1,lt_of_not_ge hdb]
    have hT:test=0:=by funext t;change D.indicator g t=0;rw [hempty];simp
    rw [hT]
    unfold fullGroupUnitAction fullGroupHitTest
    simp

end Caloric.Actual
