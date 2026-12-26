import GridSqrt.ConditionalGrid
import GridSqrt.Ballot
import Mathlib.Data.Fintype.EquivFin

/-! Actual finite arrival ranks on the true coordinate, plus their
CDF. Draft only, no claim of compiler validation. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory ProbabilityTheory Set Filter Finset Real
open scoped ENNReal BigOperators

def rankCount {m : ℕ} (n j H : ℕ) (w : CoordRaw m) : ℕ :=
  ((range H).filter (fun k=>rawCapture (side n (j+k+1)) w≠2)).card

theorem rankCount_le {m : ℕ} (n j H : ℕ) (w : CoordRaw m) :
    rankCount n j H w≤H := by
  unfold rankCount
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

def rankFin {m : ℕ} (n j H : ℕ) (w : CoordRaw m) : Fin (H+1) :=
  ⟨rankCount n j H w,by have h := rankCount_le n j H w;omega⟩

theorem rankCount_measurable (n m j H : ℕ) : Measurable (@rankCount m n j H) := by
  have he : (@rankCount m n j H)=fun w=>∑ k∈range H,
      if rawCapture (side n (j+k+1)) w≠2 then (1:ℕ) else 0 := by
    funext w
    unfold rankCount
    rw [←Finset.sum_filter,Finset.sum_const]
    simp
  rw [he]
  apply Finset.measurable_sum
  intro k _
  exact Measurable.ite ((rawCapture_measurable m (side n (j+k+1)))
    (measurableSet_singleton 2)).compl measurable_const measurable_const

theorem rankFin_measurable (n m j H : ℕ) : Measurable (@rankFin m n j H) := by
  let f (k : ℕ) : Fin (H+1) := if hk : k<H+1 then ⟨k,hk⟩ else 0
  have hm : Measurable f := measurable_of_countable _
  have he : (@rankFin m n j H)=f ∘ (@rankCount m n j H) := by
    funext w
    unfold rankFin f Function.comp
    dsimp only
    rw [dif_pos (by have h := rankCount_le n j H w;omega)]
  rw [he]
  exact hm.comp (rankCount_measurable n m j H)

/-- The true capture count along the nested sides can never lose a
double, provided all sides are below twice the actual spacing. -/
theorem rawDouble_persist {n m j h k : ℕ} (hn : 0<n) (hm : 4≤m)
    (hhk : h≤k) (hjk : j+k≤lastScale n m) (w : CoordRaw m)
    (hspacing : 1≤rawSpacing w)
    (hdouble : rawCapture (side n (j+h)) w=2) :
    rawCapture (side n (j+k)) w=2 := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hx : (j+h:ℕ)≤j+k := Nat.add_le_add_left hhk _
  have hp : (j+h:ℕ)≤j+k := hx
  have hside : side n (j+h)≤side n (j+k) := by
    unfold side
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (div_le_div_of_nonneg_right (by exact_mod_cast hp) hn'.le)
  have hge := capture_mono (m:=m) (d:=rawSpacing w) (x:=rawCenter w) hside
  have hlt := side_lt_two hn hm hjk
  have hcap := capture_le_two (m:=m) (d:=rawSpacing w) (x:=rawCenter w)
    (b:=side n (j+k)) (by linarith) (by linarith)
  change rawCapture (side n (j+h)) w≤rawCapture (side n (j+k)) w at hge
  change rawCapture (side n (j+k)) w≤2 at hcap
  omega

/-- On the actual support, the rank obtained by counting all false
steps has precisely the desired CDF through every prefix. -/
theorem rankFin_lt_iff {n m j H h : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjH : j+H≤lastScale n m) (hh : 1≤h) (hhH : h≤H)
    (w : CoordRaw m) (hspacing : 1≤rawSpacing w) :
    (rankFin n j H w).val<h ↔ rawCapture (side n (j+h)) w=2 := by
  change rankCount n j H w<h ↔ _
  let S := (range H).filter (fun k=>rawCapture (side n (j+k+1)) w≠2)
  change S.card<h ↔ _
  constructor
  · intro hcard
    by_contra hfalse
    have hsub : range h⊆S := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      refine mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩
      intro htrue
      apply hfalse
      apply rawDouble_persist hn hm (j:=j) (h:=k+1) (k:=h)
        (by omega) (by omega) w hspacing
      simpa [Nat.add_assoc] using htrue
    have he := Finset.card_le_card hsub
    rw [Finset.card_range] at he
    omega
  · intro htrue
    have hsub : S⊆range (h-1) := by
      intro k hk
      obtain ⟨hk,hfalse⟩ := Finset.mem_filter.mp hk
      apply Finset.mem_range.mpr
      by_contra! hge
      apply hfalse
      have hk' := Finset.mem_range.mp hk
      have hpres := rawDouble_persist hn hm (j:=j) (h:=h) (k:=k+1)
        (by omega) (by omega) w hspacing htrue
      simpa [Nat.add_assoc] using hpres
    have he := Finset.card_le_card hsub
    rw [Finset.card_range] at he
    omega

/-- Explicit finite law from any genuine finite-valued measurable
random variable, with total mass verified by its disjoint fibers. -/
def finiteLaw_of_measure {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω→α}
    (hX : Measurable X) : FinLaw α where
  mass x := μ.real (X ⁻¹' {x})
  nonneg _ := measureReal_nonneg
  total := by
    rw [sum_measureReal_preimage_singleton Finset.univ
      (fun x _=>hX (measurableSet_singleton x)),Finset.coe_univ,
      Set.preimage_univ,probReal_univ]

theorem finiteLaw_of_measure_prob {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : Ω→α} (hX : Measurable X)
    (E : α→Prop) :
    (finiteLaw_of_measure μ hX).prob E=μ.real {w | E (X w)} := by
  rw [FinLaw.prob_eq_sum]
  change (∑ x∈Finset.univ.filter E,μ.real (X ⁻¹' {x}))=_
  rw [sum_measureReal_preimage_singleton _ (fun x _=>hX (measurableSet_singleton x))]
  congr 1
  ext w
  simp


universe u v
/-- Independent selected coordinates have precisely the finite tensor
law, reindexed by a genuine bijection of the selected labels. -/
theorem selected_rank_tensor {ι : Type u} [Fintype ι]
    {Ω : Type v} [MeasurableSpace Ω] {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : ι→Measure Ω) [∀ i,IsProbabilityMeasure (μ i)]
    (S : Finset ι) {N : ℕ} (e : S≃Fin N)
    (X : Ω→α) (hX : Measurable X) (P : FinLaw α)
    (hP : ∀ i∈S,∀ a,(μ i).real (X ⁻¹' {a})=P.mass a)
    (E : (Fin N→α)→Prop) :
    (Measure.pi μ).real {w | E (fun k=>X (w (e.symm k).val))} =
      (P.tensor N).prob E := by
  let Y (w : ι→Ω) (k : Fin N) := X (w (e.symm k).val)
  have hY : Measurable Y := measurable_pi_iff.2 (fun k=>hX.comp (measurable_pi_apply _))
  have hmass (z : Fin N→α) :
      (Measure.pi μ).real (Y ⁻¹' {z})=(P.tensor N).mass z := by
    let B (i : ι) : Set Ω := if hi : i∈S then X ⁻¹' {z (e ⟨i,hi⟩)} else Set.univ
    have he : Y ⁻¹' {z}=Set.univ.pi B := by
      ext w
      constructor
      · intro hw i _
        change Y w=z at hw
        unfold B
        by_cases hi : i∈S
        · rw [dif_pos hi]
          have h := congrFun hw (e ⟨i,hi⟩)
          simpa [Y] using h
        · simp [hi]
      · intro hw
        change Y w=z
        funext k
        have h := hw (e.symm k).val (Set.mem_univ _)
        unfold B at h
        rw [dif_pos (e.symm k).property] at h
        simpa [Y] using h
    rw [he,Measure.real,Measure.pi_pi,ENNReal.toReal_prod]
    have hB (i : ι) (hi : i∉S) : ((μ i) (B i)).toReal=1 := by
      simp [B,hi]
    have he' : ∏ i : ι,((μ i) (B i)).toReal=
        ∏ i∈S,((μ i) (B i)).toReal := by
      symm
      exact Finset.prod_subset (Finset.subset_univ S) (fun i _ hi=>hB i hi)
    rw [he']
    rw [Finset.prod_subtype S (fun i=>Iff.rfl) (fun i=>((μ i) (B i)).toReal)]
    change (∏ i : S,((μ i.val) (B i.val)).toReal)=∏ k:Fin N,P.mass (z k)
    apply Fintype.prod_equiv e
    intro i
    change (μ i.val).real (B i.val)=_
    unfold B
    rw [dif_pos i.property]
    exact hP i.val i.property _
  change (Measure.pi μ).real {w | E (Y w)}=_
  rw [←finiteLaw_of_measure_prob (Measure.pi μ) hY E,FinLaw.prob_eq_sum,
    FinLaw.prob_eq_sum]
  exact Finset.sum_congr rfl (fun z _=>hmass z)

/-- A convenient genuine single-conditioned coordinate distribution. -/
def singleConditioned (n m j : ℕ) : Measure (CoordRaw m) :=
  cond (coordLaw m (side n j)) (oldDouble m (pAt n j))ᶜ

theorem singleConditioned_probability {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) (hp : 0<pAt n j) :
    IsProbabilityMeasure (singleConditioned n m j) := by
  letI : IsProbabilityMeasure (coordLaw m (side n j)) :=
    coordLaw_probability hm (side_pos _ _)
  unfold singleConditioned
  apply cond_isProbabilityMeasure
  have hpP := pAt_le_P hn hm hj
  have hp1 := hpP.trans_lt (P_lt_one hm)
  have he := oldSingle_real hm hp.le hpP
  intro hzero
  change coordLaw m ((2:ℝ)^(pAt n j)) (oldDouble m (pAt n j))ᶜ=0 at hzero
  rw [Measure.real,hzero,ENNReal.toReal_zero] at he
  linarith

def actualArrivalLaw (n m j H : ℕ) [IsProbabilityMeasure (singleConditioned n m j)] :
    FinLaw (Fin (H+1)) :=
  finiteLaw_of_measure (singleConditioned n m j) (rankFin_measurable n m j H)

theorem actualArrival_CDF {n m j H h : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjH : j+H≤lastScale n m) (hp : 0<pAt n j) (hh : 1≤h) (hhH : h≤H)
    [IsProbabilityMeasure (singleConditioned n m j)] :
    arrivalCDF (actualArrivalLaw n m j H) h =
      F (pAt n j) (pAt n h)/(1-pAt n j) := by
  have hj : j≤lastScale n m := by omega
  have hAE : ∀ᵐ w ∂singleConditioned n m j,1≤rawSpacing w := by
    have h := coord_ae_support hm (side n j) (side_pos _ _)
    have h' := h.mono (fun w hw=>powTwo_one_le hw.1.1)
    exact cond_absolutelyContinuous.ae_le h'
  unfold arrivalCDF actualArrivalLaw
  rw [finiteLaw_of_measure_prob]
  have he : {w : CoordRaw m | (rankFin n j H w).val<h} =ᵐ[singleConditioned n m j]
      oldDouble m (pAt n (j+h)) := by
    filter_upwards [hAE] with w hw
    exact rankFin_lt_iff hn hm hjH hh hhH w hw
  rw [measureReal_congr he,pAt_add]
  exact conditional_single_future (p:=pAt n j) (u:=pAt n h) hm hp.le (pAt_nonneg _ _)
    (by rw [←pAt_add]; exact pAt_le_P hn hm (by omega))


/-- Auxiliary Option-rank law transported by the exact rank-preserving
bijection to Fin(H+1), with infinity represented by rank H. -/
def optionRankEquiv (H : ℕ) : Fin (H+1)≃Option (Fin H) :=
  finSuccEquiv' (Fin.last H)

theorem optionRankEquiv_rank {H : ℕ} (k : Fin (H+1)) :
    rankOf (optionRankEquiv H k)=k.val := by
  by_cases hk : k=Fin.last H
  · subst k; simp [optionRankEquiv,rankOf]
  · rw [optionRankEquiv,finSuccEquiv'_last_apply hk]
    rfl

def auxFinLaw (H : ℕ) (r : ℝ) (hr : 0≤r) (hHr : (H:ℝ)*r≤1) :
    FinLaw (Fin (H+1)) where
  mass k := (auxArrival H r hr hHr).mass (optionRankEquiv H k)
  nonneg k := (auxArrival H r hr hHr).nonneg _
  total := by
    calc
      _ = ∑ a : Option (Fin H),(auxArrival H r hr hHr).mass a :=
        Fintype.sum_equiv (optionRankEquiv H) _ _ (fun _=>rfl)
      _ = 1 := (auxArrival H r hr hHr).total

theorem auxFinLaw_mass {H : ℕ} {r : ℝ} (hr : 0≤r) (hHr : (H:ℝ)*r≤1)
    (k : Fin (H+1)) :
    (auxFinLaw H r hr hHr).mass k=
      if k.val<H then r else 1-(H:ℝ)*r := by
  have he := optionRankEquiv_rank k
  cases h : optionRankEquiv H k with
  | none =>
    rw [h] at he
    change H=k.val at he
    simp [auxFinLaw,h,auxArrival,←he]
  | some a =>
    rw [h] at he
    change a.val=k.val at he
    have hk : k.val<H := he ▸ a.isLt
    simp [auxFinLaw,h,auxArrival,hk]

theorem auxFinLaw_cdf {H h : ℕ} {r : ℝ} (hr : 0≤r) (hHr : (H:ℝ)*r≤1)
    (hh : h≤H) :
    arrivalCDF (auxFinLaw H r hr hHr) h=(h:ℝ)*r := by
  unfold arrivalCDF FinLaw.prob FinLaw.avg
  dsimp only
  calc
    _ = ∑ k : Fin (H+1),if k.val<h then r else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.val<h
      · rw [auxFinLaw_mass,if_pos (hk.trans_le hh)]
        simp [hk]
      · simp [hk]
    _ = _ := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      congr 1
      have he : (Finset.univ.filter (fun k : Fin (H+1)=>k.val<h)).card=h := by
        rw [Fin.card_filter_val_lt,min_eq_right (by omega)]
      exact_mod_cast he

theorem rankPrefix_eq {N H : ℕ} (w : Fin N→Fin (H+1)) (h : ℕ) :
    arrivalPrefix (fun i=>optionRankEquiv H (w i)) h=(prefixCount w h:ℤ) := by
  unfold arrivalPrefix prefixCount
  simp_rw [optionRankEquiv_rank]
  rw [←Finset.sum_filter,Finset.sum_const]
  simp

theorem auxFin_ballot_lower {N H : ℕ} {r : ℝ} (hH : 0<H)
    (hr : 0≤r) (hHr : (H:ℝ)*r≤1) :
    1-(N:ℝ)*r≤((auxFinLaw H r hr hHr).tensor N).prob strictBallot := by
  have h := auxiliary_ballot_lower (N:=N) hH hr hHr
  let e : (Fin N→Fin (H+1))≃(Fin N→Option (Fin H)) :=
    { toFun := fun w i=>optionRankEquiv H (w i)
      invFun := fun w i=>(optionRankEquiv H).symm (w i)
      left_inv := by intro w;funext i;exact (optionRankEquiv H).symm_apply_apply _
      right_inv := by intro w;funext i;exact (optionRankEquiv H).apply_symm_apply _ }
  have he : ((auxFinLaw H r hr hHr).tensor N).prob strictBallot=
      ((auxArrival H r hr hHr).tensor N).prob optionBallot := by
    unfold FinLaw.prob FinLaw.avg FinLaw.tensor
    apply Fintype.sum_equiv e
    intro w
    have he' : strictBallot w↔optionBallot (e w) := by
      have hprefix (k : ℕ) : arrivalPrefix (e w) k=(prefixCount w k:ℤ) :=
        rankPrefix_eq w k
      unfold strictBallot optionBallot
      constructor
      · intro hh k hk hkH
        rw [hprefix]
        exact_mod_cast hh k hk hkH
      · intro hh k hk hkH
        have hp := hh k hk hkH
        rw [hprefix] at hp
        exact_mod_cast hp
    dsimp only
    by_cases hb : strictBallot w
    · have hb' := he'.mp hb
      rw [if_pos hb,if_pos hb']
      rfl
    · have hb' : ¬optionBallot (e w) := fun h=>hb (he'.mpr h)
      rw [if_neg hb,if_neg hb',mul_zero,mul_zero]

  rw [he]
  exact h


/-- For each true conditioned grid, the distribution of all new
arrivals through H is the selected finite tensor law, not merely its
one-time marginal binomial distributions. -/
theorem shortEvent_eq_finiteLaw {n m j H : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjH : j+H≤lastScale n m) (hp : 0<pAt n j)
    (D : Finset (Fin n)) (hD : D.card=j)
    [IsProbabilityMeasure (singleConditioned n m j)] :
    (conditionedLaw n m j D).real (shortEvent j H) =
      ((actualArrivalLaw n m j H).tensor (n-j)).prob strictBallot := by
  have hj : j≤lastScale n m := by omega
  let S := Finset.univ \ D
  have hS : S.card=n-j := by
    unfold S
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D),
      Finset.card_univ,Fintype.card_fin,hD]
  let e := Finset.equivFinOfCardEq hS
  let Y (w : RawGrid n m) (k : Fin (n-j)) := rankFin n j H (w (e.symm k).val)
  let μ := conditionedLaw n m j D
  letI : IsProbabilityMeasure μ := conditioned_grid_probability hn hm hj hp D
  letI (i : Fin n) := conditionedFactor_probability hn hm hj hp D i
  have hdist : μ.real {w | strictBallot (Y w)} =
      ((actualArrivalLaw n m j H).tensor (n-j)).prob strictBallot := by
    change (conditionedLaw n m j D).real _=_
    rw [conditioned_grid_product hn hm hj hp D]
    apply selected_rank_tensor (conditionedFactor n m j D) S e
      (rankFin n j H) (rankFin_measurable n m j H) _
    intro i hi a
    have hi' : i∉D := (Finset.mem_sdiff.mp hi).2
    unfold conditionedFactor
    rw [if_neg hi']
    rfl
  have hs : ∀ᵐ w ∂μ,∀ i,1≤rawSpacing (w i) := by
    have hprod := conditioned_grid_product hn hm hj hp D
    change ∀ᵐ w ∂conditionedLaw n m j D,_
    rw [hprod]
    apply eventually_all.2
    intro i
    have hAE : ∀ᵐ w ∂coordLaw m (side n j),1≤rawSpacing w :=
      (coord_ae_support hm (side n j) (side_pos _ _)).mono
        (fun w hw=>powTwo_one_le hw.1.1)
    have hAE' : ∀ᵐ w ∂conditionedFactor n m j D i,1≤rawSpacing w := by
      unfold conditionedFactor
      exact cond_absolutelyContinuous.ae_le hAE
    exact (Measure.tendsto_eval_ae_ae (μ:=conditionedFactor n m j D)
      (i:=i)).eventually hAE' 
  have hpat := conditioned_pattern_ae hn hm hj hp D
  have he : shortEvent (n:=n) (m:=m) j H =ᵐ[μ] {w | strictBallot (Y w)} := by
    filter_upwards [hs,hpat] with w hw hD'
    have hcount (h : ℕ) (hh : 1≤h) (hhH : h≤H) :
        newCount j h w=prefixCount (Y w) h := by
      unfold newCount
      rw [hD']
      have he' : doubleCoords (j+h) w \ D=
        S.filter (fun i=>rawCapture (side n (j+h)) (w i)=2) := by
        ext i
        simp [doubleCoords,S,and_comm,and_assoc,and_left_comm]
      rw [he']
      have hsum : (S.filter (fun i=>rawCapture (side n (j+h)) (w i)=2)).card =
        ∑ i∈S, if rawCapture (side n (j+h)) (w i)=2 then (1:ℕ) else 0 := by
        rw [←Finset.sum_filter,Finset.sum_const]
        simp
      rw [hsum,Finset.sum_subtype S (fun i=>Iff.rfl)
        (fun i=>if rawCapture (side n (j+h)) (w i)=2 then (1:ℕ) else 0)]
      unfold prefixCount
      have hsum2 : (Finset.univ.filter (fun k : Fin (n-j)=>(Y w k).val<h)).card=
        ∑ k : Fin (n-j),if (Y w k).val<h then (1:ℕ) else 0 := by
        rw [←Finset.sum_filter,Finset.sum_const]
        simp
      rw [hsum2]
      apply Fintype.sum_equiv e
      intro i
      have hiff := rankFin_lt_iff hn hm hjH hh hhH (w i.val) (hw i.val)
      simp only [Y,Equiv.symm_apply_apply]
      by_cases hdbl : rawCapture (side n (j+h)) (w i.val)=2
      · have hlt := hiff.mpr hdbl
        simp [hdbl,hlt]
      · have hlt : ¬(rankFin n j H (w i.val)).val<h := fun h=>hdbl (hiff.mp h)
        simp [hdbl,hlt]
    change (∀ h,1≤h→h≤H→newCount j h w<h) ↔ _
    unfold strictBallot
    constructor
    · intro hgood h hh hhH
      rw [←hcount h hh hhH]
      exact hgood h hh hhH
    · intro hgood h hh hhH
      rw [hcount h hh hhH]
      exact hgood h hh hhH
  exact (measureReal_congr he).trans hdist

def shortGamma (n j H : ℕ) : ℝ := gamma0 (pAt n j)+2*pAt n H

/-- Explicit actual finite short-range bound with all horizon and
auxiliary law positivity conditions stated. The following asymptotic
receiver proves those conditions uniformly on the original compact I. -/
theorem short_range_finite {n m j H : ℕ} (hn : 0<n) (hm : 4≤m)
    (hjH : j+H≤lastScale n m) (hp : 0<pAt n j) (hH : 0<H)
    (hGamma : shortGamma n j H<1)
    (haux : (H:ℝ)*(shortGamma n j H/((n-j:ℕ):ℝ))≤1)
    (D : Finset (Fin n)) (hD : D.card=j) :
    1-shortGamma n j H≤(conditionedLaw n m j D).real (shortEvent j H) := by
  have hj : j≤lastScale n m := by omega
  have hpP := pAt_le_P hn hm hj
  have hp1 := hpP.trans_lt (P_lt_one hm)
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hjnR : (j:ℝ)<n := by simpa only [one_mul] using (div_lt_iff₀ hnr).mp (by simpa [pAt] using hp1 : (j:ℝ)/n<1)
  have hjn : j<n := by exact_mod_cast hjnR
  letI := singleConditioned_probability hn hm hj hp
  let A := actualArrivalLaw n m j H
  let r := shortGamma n j H/((n-j:ℕ):ℝ)
  have hpos : (0:ℝ)<((n-j:ℕ):ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hjn)
  have hg : 0≤shortGamma n j H := by
    unfold shortGamma gamma0; positivity [ell_pos, pAt_nonneg n j, pAt_nonneg n H]
  have hr : 0≤r := div_nonneg hg hpos.le
  let Q := auxFinLaw H r hr haux
  have hCdf (h : ℕ) : arrivalCDF A h≤arrivalCDF Q h := by
    by_cases hhH : h≤H
    · by_cases hh0 : h=0
      · subst h; simp [arrivalCDF,FinLaw.prob_eq_sum]
      · have hh : 1≤h := by omega
        rw [actualArrival_CDF hn hm hjH hp hh hhH,auxFinLaw_cdf hr haux hhH]
        have hu : 0≤pAt n h := pAt_nonneg _ _
        have hpu : pAt n j+pAt n h≤P m := by rw [←pAt_add];exact pAt_le_P hn hm (by omega)
        have hu1 : pAt n h≤1 := by linarith [P_lt_one hm]
        have hF := (abs_le.mp (F_quadratic hp.le hp1.le hu hu1)).2
        have huH : pAt n h≤pAt n H := by
          unfold pAt
          exact div_le_div_of_nonneg_right (by exact_mod_cast hhH) hnr.le
        have hF' : F (pAt n j) (pAt n h) ≤ shortGamma n j H*pAt n h := by
          unfold shortGamma
          nlinarith [mul_le_mul_of_nonneg_right huH hu]
        have he : ((n-j:ℕ):ℝ)=(n:ℝ)*(1-pAt n j) := by
          rw [Nat.cast_sub hjn.le]
          unfold pAt
          field_simp [hnr.ne'] <;> ring
        have hden : 0<1-pAt n j := sub_pos.mpr hp1
        apply (div_le_iff₀ hden).mpr
        have hcancel : (h:ℝ)*r*(1-pAt n j)=shortGamma n j H*pAt n h := by
          unfold r
          rw [he,show pAt n h=(h:ℝ)/(n:ℝ) from rfl]
          field_simp [hnr.ne',hden.ne'] <;> ring
        rw [hcancel]
        exact hF'
    · have he (w : Fin (H+1)) : w.val<h := by omega
      simp [arrivalCDF,FinLaw.prob_eq_sum,he,FinLaw.total]
  have hd := strictBallot_domination A Q hCdf (n-j)
  have hlow := auxFin_ballot_lower (N:=n-j) hH hr haux
  have he : ((n-j:ℕ):ℝ)*r=shortGamma n j H := by
    unfold r; field_simp [hpos.ne']
  rw [he] at hlow
  rw [shortEvent_eq_finiteLaw hn hm hjH hp D hD]
  exact hlow.trans hd

end GridSqrt
