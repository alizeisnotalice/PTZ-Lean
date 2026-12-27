import PlanarFourier.VariationAngularDifferences
import PlanarFourier.VariationLemma23
import PlanarFourier.VariationFlatReceiver
import R210.DyadicMax
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.MeanInequalities

set_option maxHeartbeats 2000000

/- Exact recovered source body: PlanarFourier.VariationSectorPartition -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real Complex
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace
noncomputable section

lemma sector_pairwise (j:ℕ):Pairwise (fun k l=>Disjoint (sector j k) (sector j l)):=by
  intro k l hne
  apply Set.disjoint_left.mpr
  intro ξ hk hl
  have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
  have hπ:0<Real.pi:=Real.pi_pos
  have hk' : (2*Real.pi*(k:ℝ))/(sectorCount j:ℝ)≤pointAngle ξ∧
      pointAngle ξ<(2*Real.pi*((k:ℝ)+1))/(sectorCount j:ℝ):=hk
  have hl' : (2*Real.pi*(l:ℝ))/(sectorCount j:ℝ)≤pointAngle ξ∧
      pointAngle ξ<(2*Real.pi*((l:ℝ)+1))/(sectorCount j:ℝ):=hl
  rcases lt_or_gt_of_ne (fun he:k.val=l.val=>hne (Fin.ext he)) with h | h
  · have hkl:(k:ℝ)+1≤(l:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    have he:(2*Real.pi*((k:ℝ)+1))/(sectorCount j:ℝ)≤
        (2*Real.pi*(l:ℝ))/(sectorCount j:ℝ):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl (by positivity)) hN.le
    exact (not_lt_of_ge (he.trans hl'.1)) hk'.2
  · have hkl:(l:ℝ)+1≤(k:ℝ):=by exact_mod_cast Nat.succ_le_of_lt h
    have he:(2*Real.pi*((l:ℝ)+1))/(sectorCount j:ℝ)≤
        (2*Real.pi*(k:ℝ))/(sectorCount j:ℝ):=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkl (by positivity)) hN.le
    exact (not_lt_of_ge (he.trans hk'.1)) hl'.2

lemma sector_cover (j:ℕ)(ξ:E):∃ k:Fin (sectorCount j),ξ∈sector j k:=by
  let a:=pointAngle ξ*(sectorCount j:ℝ)/(2*Real.pi)
  have hA:0≤a:=by unfold a;exact div_nonneg (mul_nonneg (pointAngle_range ξ).1 (Nat.cast_nonneg _)) (by positivity)
  have hN:0<(sectorCount j:ℝ):=by exact_mod_cast sectorCount_pos j
  have ha:a<(sectorCount j:ℝ):=by
    unfold a
    apply (div_lt_iff₀ (by positivity:0<2*Real.pi)).2
    exact (mul_lt_mul_of_pos_right (pointAngle_range ξ).2 hN).trans_eq (by ring)
  have hk:⌊a⌋₊<sectorCount j:=by
    exact_mod_cast (lt_of_le_of_lt (Nat.floor_le hA) ha)
  refine ⟨⟨⌊a⌋₊,hk⟩,?_⟩
  have h1:=Nat.floor_le hA
  have h2:=Nat.lt_floor_add_one a
  change 2*Real.pi*(⌊a⌋₊:ℝ)/(sectorCount j:ℝ)≤pointAngle ξ ∧
    pointAngle ξ<2*Real.pi*((⌊a⌋₊:ℝ)+1)/(sectorCount j:ℝ)
  constructor
  · apply (div_le_iff₀ hN).2
    change (⌊a⌋₊:ℝ)≤pointAngle ξ*(sectorCount j:ℝ)/(2*Real.pi) at h1
    nlinarith [(le_div_iff₀ (by positivity:0<2*Real.pi)).1 h1]
  · apply (lt_div_iff₀ hN).2
    change pointAngle ξ*(sectorCount j:ℝ)/(2*Real.pi)<(⌊a⌋₊:ℝ)+1 at h2
    nlinarith [(div_lt_iff₀ (by positivity:0<2*Real.pi)).1 h2]

def sectorInput (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):ActualL2:=
  frequency (indicatorSymbol (sector j k) (sector_measurable j k)) g

lemma sectorInput_ae (j:ℕ)(k:Fin (sectorCount j))(g:ActualL2):
    sectorInput j k g=ᵐ[volume](sector j k).indicator (fun ξ=>g ξ):=by
  filter_upwards [frequency_ae (indicatorSymbol (sector j k) (sector_measurable j k)) g] with ξ h
  rw [sectorInput,h,indicatorSymbol_apply]
  by_cases hx:ξ∈sector j k <;> simp [hx]

lemma sectorInput_supported (j:ℕ)(k:Fin (sectorCount j)){g:ActualL2}(hg:AnnularInput g):
    sectorSupported j k (sectorInput j k g):=by
  filter_upwards [sectorInput_ae j k g,hg] with ξ h hg'
  intro hx
  rw [h]
  by_cases hs:ξ∈sector j k
  · rw [indicator_of_mem hs]
    exact hg' (fun ha=>hx ⟨ha,hs⟩)
  · simp [hs]

lemma sector_indicator_sum (j:ℕ)(ξ:E)(z:ℂ):
    ∑ k:Fin (sectorCount j),(if ξ∈sector j k then z else 0)=z:=by
  obtain ⟨k,hk⟩:=sector_cover j ξ
  rw [←Finset.add_sum_erase _ _ (mem_univ k),if_pos hk]
  rw [sum_eq_zero,add_zero]
  intro l hl
  exact if_neg (fun h=>Set.disjoint_left.mp (sector_pairwise j (ne_of_mem_erase hl)) h hk)

theorem sectorInput_sum (j:ℕ)(g:ActualL2):∑k:Fin (sectorCount j),sectorInput j k g=g:=by
  apply Lp.ext
  have h:=ae_all_iff.mpr (fun k:Fin (sectorCount j)=>sectorInput_ae j k g)
  filter_upwards [actualL2_coe_sum univ (fun k:Fin (sectorCount j)=>sectorInput j k g),h] with ξ hs hx
  rw [hs]
  simp_rw [hx]
  change ∑ k:Fin (sectorCount j),(sector j k).indicator (fun ξ=>g ξ) ξ=g ξ
  simpa only [Set.indicator] using sector_indicator_sum j ξ (g ξ)

theorem sectorInput_energy (j:ℕ)(g:ActualL2):
    ∑k:Fin (sectorCount j),energy volume (sectorInput j k g)=energy volume g:=by
  have h:=ae_all_iff.mpr (fun k:Fin (sectorCount j)=>sectorInput_ae j k g)
  unfold energy
  rw [←lintegral_finset_sum' univ (fun k _=>((Lp.aestronglyMeasurable (sectorInput j k g)).norm.aemeasurable.pow_const 2).ennreal_ofReal)]
  apply lintegral_congr_ae
  filter_upwards [h] with ξ hx
  obtain ⟨k,hk⟩:=sector_cover j ξ
  rw [←Finset.add_sum_erase _ _ (mem_univ k),hx k,indicator_of_mem hk]
  rw [sum_eq_zero,add_zero]
  intro l hl
  have hn:ξ∉sector j l:=fun hh=>Set.disjoint_left.mp (sector_pairwise j (ne_of_mem_erase hl)) hh hk
  rw [hx l,indicator_of_notMem hn]
  simp

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationLocalList -/
namespace PlanarFourier
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

/-- A genuine local finite list, sorted and extended constantly
after its last member. Index zero is the exact zero radius. This
also handles the empty list without any fictitious nonzero value. -/
def localRadiusIndex (A:Finset ℕ)(n:ℕ):ℕ:=
  if h:A.card>0 then
    if n=0 then 0 else A.orderEmbOfFin rfl ⟨min (n-1) (A.card-1),by omega⟩
  else 0

lemma localRadiusIndex_zero (A:Finset ℕ):localRadiusIndex A 0=0:=by simp [localRadiusIndex]
lemma localRadiusIndex_mono (A:Finset ℕ):Monotone (localRadiusIndex A):=by
  intro m n hmn
  unfold localRadiusIndex
  by_cases hA:A.card>0
  · simp only [dif_pos hA]
    by_cases hm:m=0
    · simp [hm]
    · have hn:n≠0:=by omega
      rw [if_neg hm,if_neg hn]
      apply (A.orderEmbOfFin rfl).monotone
      change min (m-1) (A.card-1) ≤ min (n-1) (A.card-1)
      exact min_le_min (by omega) le_rfl
  · simp [hA]

lemma localRadiusIndex_mem (A:Finset ℕ){n:ℕ}(h:n≠0)(hA:A.Nonempty):
    localRadiusIndex A n∈A:=by
  unfold localRadiusIndex
  rw [dif_pos (card_pos.mpr hA),if_neg h]
  exact A.orderEmbOfFin_mem _ _

lemma localRadiusIndex_surj (A:Finset ℕ){a:ℕ}(ha:a∈A):
    ∃ n:ℕ,0<n∧n≤A.card∧localRadiusIndex A n=a:=by
  have hA:A.card>0:=card_pos.mpr ⟨a,ha⟩
  have hh:a∈Set.range (A.orderEmbOfFin rfl):=by rw [A.range_orderEmbOfFin rfl];exact ha
  obtain ⟨i,hi⟩:=hh
  refine ⟨i.val+1,by omega,by omega,?_⟩
  unfold localRadiusIndex
  rw [dif_pos hA,if_neg (by omega: i.val+1≠0)]
  have he:min (i.val+1-1) (A.card-1)=i.val:=by omega
  apply (congrArg (A.orderEmbOfFin rfl) (Fin.ext he)).trans hi

lemma localRadiusIndex_constant_after (A:Finset ℕ){m n:ℕ}
    (hm:A.card ≤ m)(hn:A.card ≤ n):localRadiusIndex A m=localRadiusIndex A n:=by
  unfold localRadiusIndex
  by_cases hA:A.card>0
  · simp only [dif_pos hA,if_neg (show m≠0 by omega),if_neg (show n≠0 by omega)]
    apply congrArg (A.orderEmbOfFin rfl)
    apply Fin.ext
    change min (m-1) (A.card-1)=min (n-1) (A.card-1)
    have hm₁ : A.card - 1 ≤ m - 1 := by omega
    have hn₁ : A.card - 1 ≤ n - 1 := by omega
    rw [min_eq_right hm₁,min_eq_right hn₁]
  · simp [hA]

lemma localRadiusIndex_mesh {j:ℕ}{A:Finset ℕ}(hA:A⊆meshIndex j)(n:ℕ):
    localRadiusIndex A n∈meshIndex j:=by
  by_cases hn:n=0
  · rw [hn,localRadiusIndex_zero,meshIndex];simp
  · by_cases h:A.Nonempty
    · exact hA (localRadiusIndex_mem A hn h)
    · have hz:A=∅:=not_nonempty_iff_eq_empty.mp h
      simp [hz,localRadiusIndex,meshIndex]

/-- Monotone lists can be compressed to strictly increasing lists
without losing any variation mass. This proves the endpoint
deduplication step used in the original list argument. -/
theorem compress_monotone_path {α:Type*}[LinearOrder α](r:ℝ)(hr:0<r)(F:α→ℂ)
    (l:List α)(hl:l.Pairwise (·≤·)):
    ∃ l':List α,l'.Pairwise (·<·)∧l'.Sublist l∧
       l'.head?=l.head?∧initialJumpMass r F l'=initialJumpMass r F l∧jumpMass r F l'=jumpMass r F l:=by
  induction l using listTwoStepInduction with
  | empty=>exact ⟨[],by simp,by simp,rfl,rfl,rfl⟩
  | singleton u=>exact ⟨[u],by simp,by simp,rfl,rfl,rfl⟩
  | cons_cons u v rest ih₁ ih₂=>
    have htail:= (List.pairwise_cons.mp hl).2
    obtain ⟨L,hL,hSub,hHead,hI,hJ⟩:=ih₂ htail
    have huv:u≤v:=(List.pairwise_cons.mp hl).1 v (by simp)
    cases L with
    | nil=>simp at hHead
    | cons w tail=>
      have hw:w=v:=by simpa only [List.head?_cons,Option.some.injEq] using hHead
      subst w
      by_cases he:u=v
      · subst u
        refine ⟨v::tail,hL,hSub.trans (List.sublist_cons_self _ _),rfl,?_ ,?_⟩
        · simpa [initialJumpMass,jumpMass,Real.zero_rpow hr.ne'] using hI
        · simpa [jumpMass,Real.zero_rpow hr.ne'] using hJ
      · have huv':u<v:=lt_of_le_of_ne huv he
        have hnew:(u::v::tail).Pairwise (·<·):=by
          apply List.pairwise_cons.mpr
          refine ⟨?_,hL⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact huv'
          · exact huv'.trans ((List.pairwise_cons.mp hL).1 z hz)
        refine ⟨u::v::tail,hnew,hSub.cons_cons u,rfl,?_ ,?_⟩
        · simp only [initialJumpMass,jumpMass]
          rw [hJ]
        · simp only [jumpMass]
          rw [hJ]

lemma nondecreasing_list_variation (D:Finset ℝ){r:ℝ}(hr:0<r)(F:ℝ→ℂ)
    (l:List {u:ℝ//u∈D})(hl:l.Pairwise (fun u v=>u.1≤v.1)):
    (jumpMass r (fun u=>F u.1) l)^(2/r)≤finiteVariation0Sq D r F:=by
  obtain ⟨l',hL,hs,hh,hI,hJ⟩:=compress_monotone_path r hr (fun u:{u:ℝ//u∈D}=>F u.1) l hl
  rw [←hJ]
  have hj:jumpMass r (fun u=>F u.1) l' ≤ initialJumpMass r (fun u=>F u.1) l':=by
    cases l' with
    | nil=>rfl
    | cons u rest=>
      change jumpMass r (fun u=>F u.1) (u::rest)≤ENNReal.ofReal (‖F u.1‖^r)+
        jumpMass r (fun u=>F u.1) (u::rest)
      exact le_add_of_nonneg_left (zero_le _)
  exact (ENNReal.rpow_le_rpow hj (by positivity)).trans (le_iSup (fun l:OrderedSubsequence D=>(initialJumpMass r (fun u=>F u.1) l.1)^(2/r)) ⟨l',hL⟩)

lemma adjacent_jump_range (r:ℝ)(F:ℕ→ℂ)(B:ℕ):
    (∑ k∈range B,ENNReal.ofReal (‖F (k+1)-F k‖^r))=
      jumpMass r F (List.range (B+1)):=by
  induction B with
  | zero=>rfl
  | succ B ih=>
    -- Append the final actual increment, preserving initial order.
    have hAppend (l:List ℕ)(a b:ℕ):jumpMass r F (l++[a,b])=
          jumpMass r F (l++[a])+ENNReal.ofReal (‖F b-F a‖^r):=by
      induction l using listTwoStepInduction with
      | empty=>simp [jumpMass]
      | singleton u=>simp [jumpMass,add_zero]
      | cons_cons u v rest ih₁ ih₂=>
        change ENNReal.ofReal (‖F v-F u‖^r)+jumpMass r F ((v::rest)++[a,b])=
          ENNReal.ofReal (‖F v-F u‖^r)+jumpMass r F ((v::rest)++[a])+ENNReal.ofReal (‖F b-F a‖^r)
        rw [ih₂,add_assoc]
    rw [sum_range_succ,ih]
    have hR:List.range (B+1+1)=List.range B++[B,B+1]:=by
      rw [List.range_succ,List.range_succ,List.append_assoc] <;> rfl
    rw [hR,hAppend,←List.range_succ]

lemma monotone_block_rpower_bound (D:Finset ℝ){r:ℝ}(hr:2<r)
    (u:ℕ→ℝ)(hu:Monotone u)(hD:∀n,u n∈D)(F:ℝ→ℂ)(ℓ B:ℕ):
    (∑ k∈range B,ENNReal.ofReal (‖R210.blockInc (fun n=>F (u n)) ℓ k‖^r))^(2/r)
      ≤finiteVariation0Sq D r F:=by
  let w(n:ℕ):{v:ℝ//v∈D}:=⟨u (n*2^ℓ),hD _⟩
  let l:List {v:ℝ//v∈D}:=(List.range (B+1)).map w
  have hl:l.Pairwise (fun a b=>a.1≤b.1):=by
    unfold l
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range (n:=B+1)).imp (fun h=>hu (Nat.mul_le_mul_right _ h.le))
  have he:jumpMass r (fun a=>F a.1) l=∑ k∈range B,ENNReal.ofReal (‖R210.blockInc (fun n=>F (u n)) ℓ k‖^r):=by
    unfold l
    rw [jumpMass_map,←adjacent_jump_range]
    rfl
  rw [←he]
  exact nondecreasing_list_variation D (by linarith) F l hl

/-- At each scale only K genuinely nonzero padded blocks remain:
right endpoints of nonzero blocks are distinct elements of the
original finite local list. -/
theorem local_nonzero_block_card (A:Finset ℕ)(ℓ B:ℕ):
    ((range B).filter (fun k=>localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ))).card≤A.card:=by
  classical
  let U:= (range B).filter (fun k=>localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ))
  change U.card≤A.card
  let f(k:ℕ):ℕ:=localRadiusIndex A ((k+1)*2^ℓ)
  have hInj:Set.InjOn f (U:Set ℕ):=by
    intro k hk l hl he
    have hk0:k∈(range B).filter (fun k=>localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ)):=hk
    have hl0:l∈(range B).filter (fun k=>localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ)):=hl
    have hkl:localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ):=(Finset.mem_filter.mp hk0).2
    have hll:localRadiusIndex A (l*2^ℓ)<localRadiusIndex A ((l+1)*2^ℓ):=(Finset.mem_filter.mp hl0).2
    by_cases hn:k=l
    · exact hn
    exfalso
    rcases lt_or_gt_of_ne hn with h|h
    · have hh:localRadiusIndex A ((k+1)*2^ℓ)≤localRadiusIndex A (l*2^ℓ):=
        localRadiusIndex_mono A (Nat.mul_le_mul_right _ (by omega))
      have hl':localRadiusIndex A (l*2^ℓ)<f l:=hll
      have hle:f l≤localRadiusIndex A (l*2^ℓ):=by rw [←he];exact hh
      exact (not_lt_of_ge hle) hl'
    · have hh:localRadiusIndex A ((l+1)*2^ℓ)≤localRadiusIndex A (k*2^ℓ):=
        localRadiusIndex_mono A (Nat.mul_le_mul_right _ (by omega))
      have hk':localRadiusIndex A (k*2^ℓ)<f k:=hkl
      have hle:f k≤localRadiusIndex A (k*2^ℓ):=by rw [he];exact hh
      exact (not_lt_of_ge hle) hk'
  have hSub:U.image f⊆A:=by
    intro n hn
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hn
    have hk0:k∈(range B).filter (fun k=>localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ)):=hk
    have hh:localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ):=(Finset.mem_filter.mp hk0).2
    have hne:A.Nonempty:=by
      by_cases h:A.Nonempty
      · exact h
      · have he:A=∅:=Finset.not_nonempty_iff_eq_empty.mp h
        simp [he,localRadiusIndex] at hh
    exact localRadiusIndex_mem _ (by positivity) hne
  rw [←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_card hSub

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationBlockEnergy -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

lemma finite_l2_lr_bound {α:Type*}(U:Finset α)(a:α→ℝ)(r:ℝ)(hr:2<r)(ha:∀i∈U,0≤a i):
    ∑ i∈U,(a i)^2≤(U.card:ℝ)^(1-2/r)*(∑ i∈U,(a i)^r)^(2/r):=by
  have hp:1<r/2:=by linarith
  let q:=r/(r-2)
  have hq:0<q:=by unfold q;exact div_pos (by linarith) (by linarith)
  have hpair:(r/2).HolderConjugate q:=by
    apply Real.holderConjugate_iff.mpr
    refine ⟨hp,?_⟩
    unfold q
    field_simp [show r≠0 by linarith,show r-2≠0 by linarith] <;> ring
  have h:=Real.inner_le_Lp_mul_Lq_of_nonneg (s:=U) (f:=fun i=>(a i)^2) (g:=fun _=>1) hpair
    (fun i _=>sq_nonneg _) (fun _ _=>zero_le_one)
  simp only [mul_one,Real.one_rpow,sum_const,nsmul_eq_mul,mul_one] at h
  have he(i:α)(hi:i∈U):((a i)^2)^(r/2)=(a i)^r:=by
    rw [←Real.rpow_natCast,←Real.rpow_mul (ha i hi)]
    congr 1
    ring
  rw [sum_congr rfl he,show 1/(r/2)=2/r by ring,show 1/q=1-2/r by unfold q;field_simp [show r≠0 by linarith,show r-2≠0 by linarith] <;> ring] at h
  exact h.trans_eq (mul_comm _ _)

lemma mesh_monotone (j:ℕ):Monotone (mesh j):=fun i k h=>
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (meshStep_pos j).le

/-- At a fixed binary block scale the complete sum of actual
ordered block increments is controlled by K^(1−2/r) times the
literal initial variation. Original local lists may be unrelated
between cells; the bound is independent of the cell. -/
theorem actual_local_block_energy {j K:ℕ}{A:Finset ℕ}(hA:A⊆meshIndex j)(hK:A.card≤K)
    (hK0:1≤K){r:ℝ}(hr:2<r)(F:ℝ→ℂ)(ℓ B:ℕ):
    ∑ k∈range B,ENNReal.ofReal (‖R210.blockInc (fun n=>F (mesh j (localRadiusIndex A n))) ℓ k‖^2)
      ≤ENNReal.ofReal ((K:ℝ)^(1-2/r))*finiteVariation0Sq (meshValues j) r F:=by
  classical
  let u(n:ℕ):ℝ:=mesh j (localRadiusIndex A n)
  let a(k:ℕ):ℝ:=‖R210.blockInc (fun n=>F (u n)) ℓ k‖
  let U:Finset ℕ:=(range B).filter (fun k=>localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ))
  have hu:Monotone u:=(mesh_monotone j).comp (localRadiusIndex_mono A)
  have hD(n:ℕ):u n∈meshValues j:=Finset.mem_image_of_mem _ (localRadiusIndex_mesh hA n)
  have hCard:U.card≤K:=(local_nonzero_block_card A ℓ B).trans hK
  have hz(k:ℕ)(hk:k∈range B)(hU:k∉U):a k=0:=by
    have hnot:¬localRadiusIndex A (k*2^ℓ)<localRadiusIndex A ((k+1)*2^ℓ):=
      fun hc=>hU (mem_filter.mpr ⟨hk,hc⟩)
    have hle:=localRadiusIndex_mono A (Nat.mul_le_mul_right (2^ℓ) (Nat.le_succ k))
    have he:localRadiusIndex A (k*2^ℓ)=localRadiusIndex A ((k+1)*2^ℓ):=le_antisymm hle (le_of_not_gt hnot)
    simp [a,R210.blockInc,u,he]
  have hsum:(∑ k∈range B,ENNReal.ofReal ((a k)^2))=
      ∑ k∈U,ENNReal.ofReal ((a k)^2):=by
    symm
    apply sum_subset (filter_subset _ _)
    intro k hk hU
    rw [hz k hk hU,zero_pow (by decide:2≠0),ENNReal.ofReal_zero]
  have hVar:=monotone_block_rpower_bound (meshValues j) hr u hu hD F ℓ B
  have hp:0≤1-2/r:=by have h:2/r≤1:=(div_le_one (by linarith)).2 hr.le;linarith
  calc
    _=∑k∈U,ENNReal.ofReal ((a k)^2):=hsum
    _≤ENNReal.ofReal ((U.card:ℝ)^(1-2/r)*(∑k∈U,(a k)^r)^(2/r)):=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (finite_l2_lr_bound U a r hr (fun _ _=>norm_nonneg _))
    _≤_:=by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ←ENNReal.ofReal_rpow_of_nonneg (sum_nonneg (fun k _=>Real.rpow_nonneg (norm_nonneg _) _)) (by positivity),
        ENNReal.ofReal_sum_of_nonneg (fun k _=>Real.rpow_nonneg (norm_nonneg _) _)]
      apply mul_le_mul'
      · exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hCard) hp)
      · exact (ENNReal.rpow_le_rpow (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>zero_le _)) (by positivity)).trans hVar

end
end PlanarFourier


/- Exact recovered source body: PlanarFourier.VariationBlockPairing -/
namespace PlanarFourier
open R210.Actual MeasureTheory Set Finset
open scoped Classical ENNReal BigOperators FourierTransform RealInnerProductSpace
noncomputable section

def Pvector (g:ActualL2)(u:ℝ):ActualL2:=T (bandSymbol 1 (1+u)) (FT.symm g)

lemma Pvector_ae (g:ActualL2)(u:ℝ): Pvector g u=ᵐ[volume]P g u:=(bandInv_ae g 1 (1+u)).symm

lemma Pvector_fourier (g:ActualL2)(u:ℝ):
    FT (Pvector g u)=frequency (bandSymbol 1 (1+u)) g:=by
  unfold Pvector
  rw [T_fourier,FT.apply_symm_apply]

lemma Pvector_add (g h:ActualL2)(u:ℝ):Pvector (g+h) u=Pvector g u+Pvector h u:=by
  unfold Pvector
  rw [map_add,T_add]

lemma Pvector_zero (u:ℝ):Pvector (0:ActualL2) u=0:=by
  have h:=Pvector_add 0 0 u
  rw [zero_add] at h
  exact (add_left_cancel (show Pvector 0 u+0=Pvector 0 u+Pvector 0 u by simpa only [add_zero] using h)).symm

lemma Pvector_sum {ι:Type*}(s:Finset ι)(g:ι→ActualL2)(u:ℝ):
    Pvector (∑ i∈s,g i) u=∑ i∈s,Pvector (g i) u:=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [Pvector_zero]
  | @insert i s hi ih=>simp only [sum_insert hi,Pvector_add,ih]

lemma P_sector_sum_ae (j:ℕ)(g:ActualL2)(u:ℝ):
    (fun x:E=>∑ k:Fin (sectorCount j),P (sectorInput j k g) u x)=ᵐ[volume]P g u:=by
  have h:=ae_all_iff.mpr (fun k:Fin (sectorCount j)=>Pvector_ae (sectorInput j k g) u)
  filter_upwards [h,Pvector_ae g u,
      actualL2_coe_sum univ (fun k:Fin (sectorCount j)=>Pvector (sectorInput j k g) u)] with x hx hg hsum
  have he:∑ k:Fin (sectorCount j),Pvector (sectorInput j k g) u=Pvector g u:=by
    rw [←Pvector_sum,sectorInput_sum]
  calc
    _=∑ k:Fin (sectorCount j),Pvector (sectorInput j k g) u x:=sum_congr rfl (fun k _=>(hx k).symm)
    _=(∑ k:Fin (sectorCount j),Pvector (sectorInput j k g) u) x:=hsum.symm
    _=_:=by rw [he,hg]

/-- Actual block increment in physical L² for every pair of endpoints. -/
def actualBlockVector (j:ℕ)(A:Finset ℕ)(g:ActualL2)(ℓ b:ℕ):ActualL2:=
  Pvector g (mesh j (localRadiusIndex A ((b+1)*2^ℓ)))-
  Pvector g (mesh j (localRadiusIndex A (b*2^ℓ)))

lemma actualBlockVector_ae (j:ℕ)(A:Finset ℕ)(g:ActualL2)(ℓ b:ℕ):
    actualBlockVector j A g ℓ b=ᵐ[volume]fun x:E=>
      R210.blockInc (fun n=>P g (mesh j (localRadiusIndex A n)) x) ℓ b:=by
  unfold actualBlockVector
  filter_upwards [Lp.coeFn_sub (Pvector g (mesh j (localRadiusIndex A ((b+1)*2^ℓ))))
      (Pvector g (mesh j (localRadiusIndex A (b*2^ℓ)))),
      Pvector_ae g (mesh j (localRadiusIndex A ((b+1)*2^ℓ))),
      Pvector_ae g (mesh j (localRadiusIndex A (b*2^ℓ)))] with x h h1 h2
  simpa [R210.blockInc,Pi.sub_apply,h1,h2] using h

lemma block_fourier_supported {j:ℕ}{k:Fin (sectorCount j)}{g:ActualL2}
    (hg:sectorSupported j k g)(A:Finset ℕ)(ℓ b:ℕ):
    ∀ᵐ ξ∂(volume:Measure E),ξ∉annulus∩sector j k→FT (actualBlockVector j A g ℓ b) ξ=0:=by
  unfold actualBlockVector
  simp only [map_sub,Pvector_fourier]
  filter_upwards [hg,
       Lp.coeFn_sub (frequency (bandSymbol 1 (1+mesh j (localRadiusIndex A ((b+1)*2^ℓ)))) g)
         (frequency (bandSymbol 1 (1+mesh j (localRadiusIndex A (b*2^ℓ)))) g),
       frequency_ae (bandSymbol 1 (1+mesh j (localRadiusIndex A ((b+1)*2^ℓ)))) g,
       frequency_ae (bandSymbol 1 (1+mesh j (localRadiusIndex A (b*2^ℓ)))) g] with ξ h hsub h1 h2
  intro hz
  rw [hsub,Pi.sub_apply,h1,h2,h hz]
  ring

/-- True spectral insertion in the block pairing: the angular multiplier
is exactly one on the Fourier support of the selected block. -/
lemma actual_angular_block_pairing {j:ℕ}{k:Fin (sectorCount j)}{g:ActualL2}
    (hg:sectorSupported j k g)(A:Finset ℕ)(ℓ b:ℕ)(h:ActualL2):
    inner ℂ h (actualBlockVector j A g ℓ b)=
    inner ℂ (angularProject j k h) (actualBlockVector j A g ℓ b):=by
  rw [←FT.inner_map_map h,←FT.inner_map_map (angularProject j k h)]
  rw [angularProject,T_fourier]
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [block_fourier_supported hg A ℓ b,frequency_ae (angularSymbol j k) (FT h)] with ξ hSupp hM
  by_cases hs:ξ∈annulus∩sector j k
  · rw [hM]
    have he:angularSymbol j k ξ=1:=by
      change ((angularProjectionSymbol (gridSide j) (centerAngle j k) ξ:ℝ):ℂ)=1
      rw [angularProjection_sector_one hs]
      norm_num
    rw [he,one_mul]
  · rw [hSupp hs,inner_zero_right,inner_zero_right]

end
end PlanarFourier

