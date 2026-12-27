import PlanarFourier.OSTFrequencyModelAssembly
import PlanarFourier.VariationStatement
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.GetD
import PlanarFourier.OSTSpectralBlockBounds
import Mathlib.Data.Complex.BigOperators

set_option maxRecDepth 4096

/- Canonical consolidated source component: PlanarFourier.OSTDualAllCutoffs -/



namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal Topology SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 1600000

lemma flat_integrand_integrable (h:𝓢(ℝ,ℂ))(x:ℝ):
    Integrable (fun u=>PlanarFourier.cis2pi (u*x)*h u) volume:=by
  refine h.integrable.norm.mono' ((cis_continuous.comp (by fun_prop)).mul h.continuous).aestronglyMeasurable
    (Eventually.of_forall (fun u=>?_))
  simp [norm_mul,PlanarFourier.cis2pi_norm]

lemma flat_joint_measurable (h:𝓢(ℝ,ℂ)):
    Measurable (fun p:ℝ×ℝ=>PlanarFourier.flatIntegral h p.1 p.2):=by
  let F:((ℝ×ℝ)×ℝ)→ℂ:=fun z=>
    (Iic z.1.1).indicator (fun s=>PlanarFourier.cis2pi (s*z.1.2)*h s) z.2
  have he:F=(fun z:(ℝ×ℝ)×ℝ=>if z.2≤z.1.1
      then PlanarFourier.cis2pi (z.2*z.1.2)*h z.2 else 0):=by
    funext z
    unfold F
    by_cases hz:z.2≤z.1.1 <;> simp [hz]
  have hF:StronglyMeasurable F:=by
    rw [he]
    exact (Measurable.ite (measurableSet_le measurable_snd (measurable_fst.fst))
      ((cis_continuous.comp (by fun_prop)).measurable.mul (h.continuous.measurable.comp measurable_snd))
      measurable_const).stronglyMeasurable
  have H:StronglyMeasurable (fun p:ℝ×ℝ=>∫u,F (p,u) ∂(volume:Measure ℝ)):=
    hF.integral_prod_right'
  unfold PlanarFourier.flatIntegral
  simp_rw [←integral_indicator measurableSet_Iic]
  exact H.measurable

/- Typed composition through the actual measurable two-variable primitive.
This avoids unconstrained product metavariables in the large final finite
selection proof. -/
set_option maxHeartbeats 8000000 in
lemma flat_along_measurable (h:𝓢(ℝ,ℂ))(v:ℝ→ℝ)(hv:Measurable v):
    Measurable (fun x:ℝ=>PlanarFourier.flatIntegral h (v x) x):=by
  let J:ℝ×ℝ→ℂ:=fun p=>PlanarFourier.flatIntegral h p.1 p.2
  let V:ℝ→ℝ×ℝ:=fun x=>(v x,x)
  have hJ:Measurable J:=flat_joint_measurable h
  have hV:Measurable V:=hv.prodMk measurable_id
  change Measurable (J ∘ V)
  exact hJ.comp hV

lemma volume_ae_not_cutoff (t:ℝ):∀ᵐ u ∂(volume:Measure ℝ),u≠t:=by
  rw [ae_iff]
  have h:{u:ℝ|¬(u≠t)}={t}:=by ext u;simp
  rw [h]
  exact measure_singleton t

lemma flat_cutoff_continuous_seq (h:𝓢(ℝ,ℂ))(x:ℝ){v:ℕ→ℝ}{t:ℝ}
    (hv:Tendsto v atTop (𝓝 t)):
    Tendsto (fun n=>PlanarFourier.flatIntegral h (v n) x) atTop
      (𝓝 (PlanarFourier.flatIntegral h t x)):=by
  unfold PlanarFourier.flatIntegral
  simp_rw [←integral_indicator measurableSet_Iic]
  apply tendsto_integral_of_dominated_convergence (bound:=fun u=>‖h u‖)
  · intro n
    exact ((flat_integrand_integrable h x).indicator measurableSet_Iic).aestronglyMeasurable
  · exact h.integrable.norm
  · intro n
    exact Eventually.of_forall (fun u=>by
      by_cases hu:u≤v n <;> simp [hu,Set.indicator_of_mem,Set.indicator_of_notMem,norm_mul,PlanarFourier.cis2pi_norm,norm_nonneg])
  · filter_upwards [volume_ae_not_cutoff t] with u hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have H:∀ᶠn in atTop,u<v n:= (tendsto_order.mp hv).1 u hlt
      apply tendsto_const_nhds.congr'
      filter_upwards [H] with n hn
      simp [Set.indicator_of_mem (show u∈Iic t from hlt.le),
        Set.indicator_of_mem (show u∈Iic (v n) from hn.le)]
    · have H:∀ᶠn in atTop,v n<u:= (tendsto_order.mp hv).2 u hgt
      apply tendsto_const_nhds.congr'
      filter_upwards [H] with n hn
      simp [Set.indicator_of_notMem (show u∉Iic t from not_le_of_gt hgt),
        Set.indicator_of_notMem (show u∉Iic (v n) from not_le_of_gt hn)]

lemma flat_interval_diff (h:𝓢(ℝ,ℂ))(x:ℝ){a b:ℝ}(hab:a<b):
    (∫u in Ioo a b,PlanarFourier.cis2pi (u*x)*h u)=
      PlanarFourier.flatIntegral h b x-PlanarFourier.flatIntegral h a x:=by
  unfold PlanarFourier.flatIntegral
  simp_rw [←integral_indicator measurableSet_Iic,←integral_indicator measurableSet_Ioo]
  rw [←integral_sub ((flat_integrand_integrable h x).indicator measurableSet_Iic)
    ((flat_integrand_integrable h x).indicator measurableSet_Iic)]
  apply integral_congr_ae
  filter_upwards [volume_ae_not_cutoff b] with u hne
  by_cases hu:u≤a
  · have hb:u≤b:=hu.trans hab.le
    simp [Set.indicator_of_notMem (show u∉Ioo a b from fun h=>not_lt_of_ge hu h.1),
      Set.indicator_of_mem (show u∈Iic a from hu),Set.indicator_of_mem (show u∈Iic b from hb)]
  · have ha:a<u:=lt_of_not_ge hu
    by_cases hb:u<b
    · simp [Set.indicator_of_mem (show u∈Ioo a b from ⟨ha,hb⟩),
        Set.indicator_of_notMem (show u∉Iic a from hu),Set.indicator_of_mem (show u∈Iic b from hb.le)]
    · have hb':b<u:=lt_of_le_of_ne (le_of_not_gt hb) (Ne.symm hne)
      simp [Set.indicator_of_notMem (show u∉Ioo a b from fun h=>hb h.2),
        Set.indicator_of_notMem (show u∉Iic a from hu),Set.indicator_of_notMem (show u∉Iic b from not_le_of_gt hb')]

lemma dualFourierOutput_eq_jumps (h:𝓢(ℝ,ℂ)){N:ℕ}(ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ)
    (x:ℝ)(hm:StrictMono (fun i=>ξ i x)):
    dualFourierOutput h ξ a x=
      ∑i:Fin N,a i x*(PlanarFourier.flatIntegral h (ξ i.succ x) x-
        PlanarFourier.flatIntegral h (ξ i.castSucc x) x):=by
  unfold dualFourierOutput
  exact Finset.sum_congr rfl (fun i _=>by rw [flat_interval_diff h x (hm (Fin.castSucc_lt_succ i))])

lemma dualFourierOutput_measurable (h:𝓢(ℝ,ℂ)){N:ℕ}
    {ξ:Fin (N+1)→ℝ→ℝ}{a:Fin N→ℝ→ℂ}(hξ:∀i,Measurable (ξ i))
    (ha:∀i,Measurable (a i))(hm:∀x,StrictMono (fun i=>ξ i x)):
    Measurable (dualFourierOutput h ξ a):=by
  have he:dualFourierOutput h ξ a=fun x=>∑i:Fin N,a i x*
      (PlanarFourier.flatIntegral h (ξ i.succ x) x-PlanarFourier.flatIntegral h (ξ i.castSucc x) x):=
    funext (fun x=>dualFourierOutput_eq_jumps h ξ a x (hm x))
  rw [he]
  exact Finset.measurable_sum _ (fun i _=>(ha i).mul
    ((flat_along_measurable h (ξ i.succ) (hξ i.succ)).sub
      (flat_along_measurable h (ξ i.castSucc) (hξ i.castSucc))))

/-- The actual arbitrary real cutoffs follow by simultaneously rounding
    all of them to a strictly ordered off-grid sequence. -/
theorem actual_dual_from_model {q r:ℝ}(hmodel:ActualFullModelL2 q r):
    ∃ C:ℝ,0<C∧∀h:𝓢(ℝ,ℂ),∀{N:ℕ}
    (ξ:Fin (N+1)→ℝ→ℝ)(a:Fin N→ℝ→ℂ),
      (∀i,Measurable (ξ i))→(∀i,Measurable (a i))→(∀x,StrictMono (fun i=>ξ i x))→
      (∀x,∑i:Fin N,‖a i x‖^q≤1)→
      (∫⁻x,ENNReal.ofReal (‖dualFourierOutput h ξ a x‖^2))≤ENNReal.ofReal (C^2*‖spectralInput h‖^2):=by
  obtain ⟨C,hC,H⟩:=actual_dual_offgrid_from_model hmodel
  refine ⟨C,hC,?_⟩
  intro h N ξ a hξ ha hm hb
  let F:=fun n=>dualFourierOutput h (roundedCutoffs n ξ) a
  have hmr:∀n x,StrictMono (fun i=>roundedCutoffs n ξ i x):=fun n x=>roundedCutoffs_strict n (hm x)
  refine fatou_complex_sq (f:=F) (fun n=>dualFourierOutput_measurable h (roundedCutoffs_measurable n hξ) ha (hmr n))
    (fun x=>?_) (fun n=>H h (roundedCutoffs n ξ) a (roundedCutoffs_measurable n hξ) ha (hmr n) hb
      (fun x i=>roundedCutoffs_offDyadic n ξ i x))
  have he:(fun n=>F n x)=fun n=>∑i:Fin N,a i x*
      (PlanarFourier.flatIntegral h (roundedCutoffs n ξ i.succ x) x-
      PlanarFourier.flatIntegral h (roundedCutoffs n ξ i.castSucc x) x):=
    funext (fun n=>dualFourierOutput_eq_jumps h _ a x (hmr n x))
  rw [he,dualFourierOutput_eq_jumps h ξ a x (hm x)]
  exact tendsto_finset_sum _ (fun i _=>tendsto_const_nhds.mul
    ((flat_cutoff_continuous_seq h x (roundedCutoffs_tendsto ξ i.succ x)).sub
      (flat_cutoff_continuous_seq h x (roundedCutoffs_tendsto ξ i.castSucc x))))

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTFiniteDualSelection -/



namespace PlanarFourier.OST
open MeasureTheory Set Finset List
open scoped Classical ENNReal Topology SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 1900000

/-- All strictly ordered lists from one finite cutoff set are genuinely finite,
    as a subtype of the finite nodup list collection. -/
instance finiteOrderedSubsequence (D:Finset ℝ):Fintype (PlanarFourier.OrderedSubsequence D):=by
  let f:PlanarFourier.OrderedSubsequence D→{l:List {x:ℝ//x∈D}//l.Nodup}:=
    fun l=>⟨l.1,l.2.imp (fun {a b} hlt=>fun he=>by simpa [he] using hlt)⟩
  refine Fintype.ofInjective f ?_
  intro l k h
  apply Subtype.ext
  exact congrArg (fun u:{l:List {x:ℝ//x∈D}//l.Nodup}=>u.1) h

def candidateList {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D):List ℝ:=
  l.1.map Subtype.val
lemma candidateList_sorted {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D):
    (candidateList l).Pairwise (·<·):=by
  unfold candidateList
  rw [List.pairwise_map]
  exact l.2
lemma candidateList_length {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D):
    (candidateList l).length≤D.card:=by
  have hN:l.1.Nodup:=l.2.imp (fun {a b} hlt=>fun he=>by simpa [he] using hlt)
  simpa [candidateList] using hN.length_le_card
lemma candidateList_mem {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D){v:ℝ}
    (hv:v∈candidateList l):v∈D:=by
  obtain ⟨u,_,rfl⟩:=List.mem_map.mp hv
  exact u.2

/-- One common upper bound provides dummy strictly increasing cutoffs.
    They receive zero dual coefficients, including the edge leaving the list. -/
def dummyBase (D:Finset ℝ):ℝ:=1+∑ t∈D,|t|
lemma member_lt_dummyBase {D:Finset ℝ}{t:ℝ}(ht:t∈D):t<dummyBase D:=by
  have H:|t|≤∑ u∈D,|u|:=Finset.single_le_sum (fun _ _=>abs_nonneg _) ht
  unfold dummyBase
  linarith [le_abs_self t]
def paddedCutoff {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D)(i:Fin (D.card+1)):ℝ:=
  if i.val<(candidateList l).length then (candidateList l).getD i.val 0
  else dummyBase D+(i.val:ℝ)

def activeJump {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D)(h:𝓢(ℝ,ℂ))(i:Fin D.card)(x:ℝ):ℂ:=
  if i.val+1<(candidateList l).length then
    PlanarFourier.flatIntegral h (paddedCutoff l i.succ) x-
      PlanarFourier.flatIntegral h (paddedCutoff l i.castSucc) x else 0

lemma paddedCutoff_strict {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D):
    StrictMono (paddedCutoff l):=by
  intro i j hij
  unfold paddedCutoff
  split_ifs with hi hj hj
  · rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
    exact List.pairwise_iff_getElem.mp (candidateList_sorted l) _ _ hi hj hij
  · have hmem:(candidateList l).getD i.val 0∈D:=by
      apply candidateList_mem l
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem _
    have H:=member_lt_dummyBase hmem
    have hJ:0≤(j.val:ℝ):=by positivity
    linarith
  · have hij':i.val<j.val:=hij
    exact (hi (hij'.trans hj)).elim
  · have H:(i.val:ℝ)<j.val:=by exact_mod_cast hij
    linarith

lemma activeJump_measurable {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D)(h:𝓢(ℝ,ℂ))(i:Fin D.card):
    Measurable (activeJump l h i):=by
  unfold activeJump
  split_ifs
  · exact (flat_along_measurable h (fun _=>paddedCutoff l i.succ) measurable_const).sub
      (flat_along_measurable h (fun _=>paddedCutoff l i.castSucc) measurable_const)
  · exact measurable_const

/-- Genuine two-tail recursion on lists for the pinned 4.20 library.
This local recursor is independent of later sectorial estimates. -/
@[elab_as_elim] theorem ost_list_two_step_induction {α:Type*} {motive:List α→Prop}
    (empty:motive []) (singleton:∀u,motive [u])
    (cons_cons:∀u v rest,motive rest→motive (v::rest)→motive (u::v::rest))
    (l:List α):motive l:=by
  cases l with
  | nil=>exact empty
  | cons u rest=>
    cases rest with
    | nil=>exact singleton u
    | cons v rest=>
      exact cons_cons u v rest
        (ost_list_two_step_induction empty singleton cons_cons rest)
        (ost_list_two_step_induction empty singleton cons_cons (v::rest))
termination_by l.length

lemma jumpMass_map_real {D:Finset ℝ}(l:List {x:ℝ//x∈D})(r:ℝ)(F:ℝ→ℂ):
    PlanarFourier.jumpMass r (fun u=>F u.1) l=
      PlanarFourier.jumpMass r F (l.map Subtype.val):=by
  induction l using ost_list_two_step_induction with
  | empty=>rfl
  | singleton u=>rfl
  | cons_cons u v rest h1 h2=>
    simp only [PlanarFourier.jumpMass,List.map_cons]
    rw [h2] <;> rfl

lemma jumpMass_range (r:ℝ)(F:ℝ→ℂ)(l:List ℝ):
    PlanarFourier.jumpMass r F l=
      ∑i∈Finset.range (l.length-1),ENNReal.ofReal (‖F (l.getD (i+1) 0)-F (l.getD i 0)‖^r):=by
  induction l using ost_list_two_step_induction with
  | empty=>simp [PlanarFourier.jumpMass]
  | singleton u=>simp [PlanarFourier.jumpMass]
  | cons_cons u v rest h1 h2=>
    rw [PlanarFourier.jumpMass,h2]
    simp only [List.length_cons,Nat.add_sub_cancel]
    rw [Finset.sum_range_succ']
    simp [List.getD_cons_zero,List.getD_cons_succ,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have H:1+(i+1)=(i+1)+1:=by omega
    rw [H]
    simp

/-- The finite padded list represents exactly every actual successive increment,
    no extra jumps from artificial cutoffs. -/
lemma jumpMass_eq_active {D:Finset ℝ}(l:PlanarFourier.OrderedSubsequence D)(h:𝓢(ℝ,ℂ))
    (r:ℝ)(hr:0<r)(x:ℝ):
    PlanarFourier.jumpMass r (fun u=>PlanarFourier.flatIntegral h u.1 x) l.1=
      ENNReal.ofReal (∑i:Fin D.card,‖activeJump l h i x‖^r):=by
  rw [jumpMass_map_real l.1 r (fun v:ℝ=>PlanarFourier.flatIntegral h v x),
    jumpMass_range r (fun v:ℝ=>PlanarFourier.flatIntegral h v x),
    ENNReal.ofReal_sum_of_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)]
  let L:=candidateList l
  change (∑i∈Finset.range (L.length-1),ENNReal.ofReal
    (‖PlanarFourier.flatIntegral h (L.getD (i+1) 0) x-
      PlanarFourier.flatIntegral h (L.getD i 0) x‖^r))=_
  have hLen:L.length≤D.card:=candidateList_length l
  have hL:L.length-1≤D.card:=(Nat.sub_le _ _).trans hLen
  rw [←Finset.sum_filter_add_sum_filter_not (Finset.univ:Finset (Fin D.card))
    (fun i=>i.val+1<L.length)]
  have hz:(∑ i∈(Finset.univ.filter (fun i:Fin D.card=>¬i.val+1<L.length)),
      ENNReal.ofReal (‖activeJump l h i x‖^r))=0:=by
    apply Finset.sum_eq_zero
    intro i hi
    have hin:¬i.val+1<(candidateList l).length:=(Finset.mem_filter.mp hi).2
    simp [activeJump,hin,Real.zero_rpow hr.ne']
  rw [hz,add_zero]
  let e:∀i:ℕ,i∈Finset.range (L.length-1)→Fin D.card:=
    fun i hi=>⟨i,lt_of_lt_of_le (Finset.mem_range.mp hi) hL⟩
  refine Finset.sum_bij e ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _,?_⟩
    change i+1<L.length
    have H:i<L.length-1:=Finset.mem_range.mp hi
    omega
  · intro i hi j hj he
    exact congrArg Fin.val he
  · intro i hi
    have H:i.val+1<L.length:=(Finset.mem_filter.mp hi).2
    refine ⟨i.val,Finset.mem_range.mpr (by omega),?_⟩
    exact Fin.ext rfl
  · intro i hi
    have H:i<L.length-1:=Finset.mem_range.mp hi
    have hI:i+1<L.length:=by omega
    have h0:i<L.length:=by omega
    change i+1<(candidateList l).length at hI
    change i<(candidateList l).length at h0
    simp [e,activeJump,paddedCutoff,Fin.val_succ,Fin.coe_castSucc,hI,h0,L]

/-- Deterministic tie-breaking among finitely many candidate scores.
    No measurable choice theorem is assumed. -/
def selectBest {α:Type*}(W:α→ℝ→ℝ)(default:α):List α→ℝ→α
  | []=>fun _=>default
  | u::rest=>fun x=>if W u x≤W (selectBest W default rest x) x
      then selectBest W default rest x else u

lemma selectBest_dominates {α:Type*}(W:α→ℝ→ℝ)(a:α)(L:List α)(x:ℝ)(u:α)
    (hu:u∈L):W u x≤W (selectBest W a L x) x:=by
  induction L with
  | nil=>simp at hu
  | cons v L ih=>
    simp only [selectBest,List.mem_cons] at hu ⊢
    split_ifs with hv
    · rcases hu with rfl|hu
      · exact hv
      · exact ih hu
    · rcases hu with rfl|hu
      · exact le_rfl
      · exact (ih hu).trans (le_of_lt (lt_of_not_ge hv))

lemma selectBest_score_measurable {α:Type*}(W:α→ℝ→ℝ)
    (hW:∀u,Measurable (W u))(a:α)(L:List α):
    Measurable (fun x=>W (selectBest W a L x) x):=by
  induction L with
  | nil=>exact hW a
  | cons v L ih=>
    simp only [selectBest]
    have he:(fun x=>W (if W v x≤W (selectBest W a L x) x then selectBest W a L x else v) x)=
        fun x=>if W v x≤W (selectBest W a L x) x then W (selectBest W a L x) x else W v x:=by
      funext x; split_ifs <;> rfl
    rw [he]
    exact Measurable.ite (measurableSet_le (hW v) ih) ih (hW v)

lemma selectBest_measurable_comp {α β:Type*}[MeasurableSpace β] (W:α→ℝ→ℝ)
    (hW:∀u,Measurable (W u))(a:α)(L:List α)(G:α→ℝ→β)(hG:∀u,Measurable (G u)):
    Measurable (fun x=>G (selectBest W a L x) x):=by
  induction L with
  | nil=>exact hG a
  | cons v L ih=>
    simp only [selectBest]
    have he:(fun x=>G (if W v x≤W (selectBest W a L x) x then selectBest W a L x else v) x)=
        fun x=>if W v x≤W (selectBest W a L x) x then G (selectBest W a L x) x else G v x:=by
      funext x; split_ifs <;> rfl
    rw [he]
    -- Induct simultaneously for arbitrary measurable observable of the selected index.
    exact Measurable.ite (measurableSet_le (hW v)
      (selectBest_score_measurable W hW a L)) ih (hG v)

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTVariationDual -/


namespace PlanarFourier.OST
open MeasureTheory Set Finset Filter
open scoped Classical ENNReal Topology SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 1800000

def dualMass {N:ℕ}(r:ℝ)(z:Fin N→ℂ):ℝ:=∑i:Fin N,‖z i‖^r
def optimalDual {N:ℕ}(q r:ℝ)(z:Fin N→ℂ)(i:Fin N):ℂ:=
  star (z i)* (↑(‖z i‖^(r-2)):ℂ)/(↑(dualMass r z^(1/q)):ℂ)

lemma dualMass_nonneg {N:ℕ}(r:ℝ)(z:Fin N→ℂ):0≤dualMass r z:=
  Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
lemma optimalDual_norm {N:ℕ}{q r:ℝ}(hr:2<r)(z:Fin N→ℂ)(i:Fin N):
    ‖optimalDual q r z i‖=‖z i‖^(r-1)/dualMass r z^(1/q):=by
  unfold optimalDual
  rw [norm_div,norm_mul,norm_star,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (dualMass_nonneg r z) _)]
  congr 1
  by_cases hz:z i=0
  · simp [hz,Real.zero_rpow (show r-1≠0 by linarith)]
  · rw [show r-1=1+(r-2) from by ring,Real.rpow_add (norm_pos_iff.mpr hz),Real.rpow_one]

lemma optimalDual_budget {N:ℕ}{q r:ℝ}(hqr:r.HolderConjugate q)(hr:2<r)(z:Fin N→ℂ):
    ∑i:Fin N,‖optimalDual q r z i‖^q≤1:=by
  by_cases hz:dualMass r z=0
  · have hq:(0:ℝ)^(1/q)=0:=Real.zero_rpow hqr.symm.one_div_ne_zero
    have hzero:∀i:Fin N,optimalDual q r z i=0:=by
      intro i
      unfold optimalDual
      rw [hz,hq,Complex.ofReal_zero,div_zero]
    simp [hzero,Real.zero_rpow hqr.symm.ne_zero]
  · simp_rw [optimalDual_norm hr,Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (dualMass_nonneg r z) _) q,
      ←Real.rpow_mul (norm_nonneg _),hqr.sub_one_mul_conj,←Real.rpow_mul (dualMass_nonneg r z),
      one_div_mul_cancel hqr.symm.ne_zero,Real.rpow_one]
    rw [←Finset.sum_div]
    change dualMass r z/dualMass r z≤1
    rw [div_self hz]

lemma optimalDual_pairing {N:ℕ}{q r:ℝ}(hqr:r.HolderConjugate q)(hr:2<r)(z:Fin N→ℂ):
    (∑i:Fin N,optimalDual q r z i*z i)=(↑(dualMass r z^(1/r)):ℂ):=by
  by_cases hz:dualMass r z=0
  · have hq:(0:ℝ)^(1/q)=0:=Real.zero_rpow hqr.symm.one_div_ne_zero
    have hr0:(0:ℝ)^(1/r)=0:=Real.zero_rpow hqr.one_div_ne_zero
    have hzero:∀i:Fin N,optimalDual q r z i=0:=by
      intro i
      unfold optimalDual
      rw [hz,hq,Complex.ofReal_zero,div_zero]
    rw [hz,hr0,Complex.ofReal_zero]
    simp [hzero]
  · have hA:0<dualMass r z:=lt_of_le_of_ne (dualMass_nonneg r z) (Ne.symm hz)
    have hi:∀i:Fin N,optimalDual q r z i*z i=
        (↑(‖z i‖^r/dualMass r z^(1/q)):ℂ):=by
      intro i
      unfold optimalDual
      have he:star (z i)*(↑(‖z i‖^(r-2)):ℂ)/(↑(dualMass r z^(1/q)):ℂ)*z i=
          (star (z i)*z i)*(↑(‖z i‖^(r-2)):ℂ)/(↑(dualMass r z^(1/q)):ℂ):=by ring
      rw [he,show star (z i)*z i=(↑‖z i‖:ℂ)^2 from Complex.conj_mul' _,
        ←Complex.ofReal_pow,←Complex.ofReal_mul,←Complex.ofReal_div]
      congr 2
      by_cases hi:z i=0
      · simp [hi,Real.zero_rpow hqr.ne_zero]
      · rw [←Real.rpow_natCast ‖z i‖ 2,←Real.rpow_add (norm_pos_iff.mpr hi)]
        congr 1
        norm_num <;> ring
    simp_rw [hi,←Complex.ofReal_sum,←Finset.sum_div]
    change (↑(dualMass r z/dualMass r z^(1/q)):ℂ)=_
    congr 1
    calc
      dualMass r z/dualMass r z^(1/q)=(dualMass r z)^((1:ℝ)-1/q):=by
        rw [Real.rpow_sub hA,Real.rpow_one]
      _=(dualMass r z)^(1/r):=by
        have H:1/r+1/q=1:=by simpa only [div_one] using hqr.one_div_add_one_div
        have E:(1:ℝ)-1/q=1/r:=by linarith
        rw [E]
lemma optimalDual_zero {N:ℕ}(q r:ℝ)(z:Fin N→ℂ){i:Fin N}(hz:z i=0):
    optimalDual q r z i=0:=by simp [optimalDual,hz]

lemma dualMass_measurable {N:ℕ}{r:ℝ}(hr:0≤r){z:Fin N→ℝ→ℂ}
    (hz:∀i,Measurable (z i)):
    Measurable (fun x=>dualMass r (fun i=>z i x)):=by
  unfold dualMass
  exact Finset.measurable_sum _ (fun i _=>(Real.continuous_rpow_const hr).measurable.comp (hz i).norm)
lemma optimalDual_measurable {N:ℕ}{q r:ℝ}(hqr:r.HolderConjugate q)(hr:2<r)
    {z:Fin N→ℝ→ℂ}(hz:∀i,Measurable (z i))(i:Fin N):
    Measurable (fun x=>optimalDual q r (fun j=>z j x) i):=by
  unfold optimalDual
  exact (((Complex.continuous_conj.measurable.comp (hz i)).mul (Complex.continuous_ofReal.measurable.comp
    ((Real.continuous_rpow_const (by linarith:0≤r-2)).measurable.comp (hz i).norm))).div
      (Complex.continuous_ofReal.measurable.comp ((Real.continuous_rpow_const hqr.symm.one_div_nonneg).measurable.comp
        (dualMass_measurable hqr.nonneg hz))))

lemma spectralInput_energy (h:𝓢(ℝ,ℂ)):
    ENNReal.ofReal (‖spectralInput h‖^2)=PlanarFourier.energy volume h:=by
  unfold spectralInput
  rw [realSchwartz_energy_inner,show (⇑((SchwartzMap.fourierTransformCLE ℂ).symm h):ℝ→ℂ)=
    ⇑(realInverseSchwartz h) from rfl,realSchwartz_inverse_energy]
  unfold PlanarFourier.energy
  exact ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm h.continuous.aestronglyMeasurable).mp (h.memLp 2 volume))
    (Eventually.of_forall (fun _=>sq_nonneg _))

/-- The actual finite variational estimate, with no measurable-selector
    premise, from the complete separated finite time-frequency model. -/
theorem variation_from_actual_full_model
    (H:∀ r:ℝ,2<r→ActualFullModelL2 (Real.conjExponent r) r):
    PlanarFourier.VariationCarlesonInput:=by
  intro r hr
  let q:=Real.conjExponent r
  have hqr:r.HolderConjugate q:=(Real.holderConjugate_iff_eq_conjExponent (by linarith:1<r)).mpr rfl
  obtain ⟨C,hC,HC⟩:=actual_dual_from_model (H r hr)
  refine ⟨C,hC,?_⟩
  intro h D
  let A:=PlanarFourier.OrderedSubsequence D
  let z:=fun (l:A) (i:Fin D.card) x=>activeJump l h i x
  let W:=fun l x=>dualMass r (fun i=>z l i x)
  have hz:∀l i,Measurable (z l i):=fun l i=>activeJump_measurable l h i
  have hW:∀l,Measurable (W l):=fun l=>dualMass_measurable hqr.nonneg (hz l)
  let L:List A:=Finset.univ.toList
  let a0:A:=⟨[],by simp⟩
  let pick:=selectBest W a0 L
  have hmax:∀x l,W l x≤W (pick x) x:=fun x l=>selectBest_dominates W a0 L x l (by simp [L])
  let ξ:=fun i x=>paddedCutoff (pick x) i
  let a:=fun i x=>optimalDual q r (fun j=>z (pick x) j x) i
  have hξ:∀i,Measurable (ξ i):=fun i=>selectBest_measurable_comp W hW a0 L
    (fun l _=>paddedCutoff l i) (fun _=>measurable_const)
  have hm:∀x,StrictMono (fun i=>ξ i x):=fun x=>paddedCutoff_strict (pick x)
  have ha:∀i,Measurable (a i):=fun i=>optimalDual_measurable hqr hr
    (fun j=>selectBest_measurable_comp W hW a0 L (fun l=>z l j) (fun l=>hz l j)) i
  have hb:∀x,∑i:Fin D.card,‖a i x‖^q≤1:=fun x=>optimalDual_budget hqr hr _
  have hDual:=HC h ξ a hξ ha hm hb
  have hPoint:∀x,dualFourierOutput h ξ a x=(↑(W (pick x) x^(1/r)):ℂ):=by
    intro x
    rw [dualFourierOutput_eq_jumps h ξ a x (hm x)]
    rw [←optimalDual_pairing hqr hr (fun i=>z (pick x) i x)]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:i.val+1<(candidateList (pick x)).length
    · simp [z,a,ξ,activeJump,hi]
    · have he:z (pick x) i x=0:=by simp [z,activeJump,hi]
      have hzero:a i x=0:=optimalDual_zero q r (fun j:Fin D.card=>z (pick x) j x) (i:=i) he
      change a i x*(PlanarFourier.flatIntegral h (ξ i.succ x) x-
        PlanarFourier.flatIntegral h (ξ i.castSucc x) x)=a i x*z (pick x) i x
      rw [hzero]
      simp
  have hbound:∀x,PlanarFourier.finiteVariationSq D r (fun v=>PlanarFourier.flatIntegral h v x)≤
      ENNReal.ofReal (‖dualFourierOutput h ξ a x‖^2):=by
    intro x
    unfold PlanarFourier.finiteVariationSq
    apply iSup_le
    intro l
    rw [jumpMass_eq_active l h r hqr.pos x]
    change ENNReal.ofReal (W l x)^(2/r)≤_
    have hWl:0≤W l x:=dualMass_nonneg r _
    have hWp:0≤W (pick x) x:=dualMass_nonneg r _
    have h2r:0≤2/r:=div_nonneg (by norm_num) hqr.nonneg
    rw [ENNReal.ofReal_rpow_of_nonneg hWl h2r,hPoint x,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hWp _)]
    have E:((W (pick x) x)^(1/r))^2=(W (pick x) x)^(2/r):=by
      rw [←Real.rpow_natCast ((W (pick x) x)^(1/r)) 2,←Real.rpow_mul hWp]
      congr 1
      norm_num <;> ring
    rw [E]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hWl (hmax x l) h2r)
  refine (lintegral_mono hbound).trans (hDual.trans_eq ?_)
  rw [ENNReal.ofReal_mul (sq_nonneg C),spectralInput_energy]

end
end PlanarFourier.OST

/- Canonical consolidated source component: PlanarFourier.OSTActualVariationReceiver -/

namespace PlanarFourier.OST
noncomputable section

/-- Exact intermediate receiver.  Until the actual separated model is
    applied (not postulated) this is not a completed Carleson theorem. -/
theorem OST_variation_of_separated
    (H:∀ r:ℝ,2<r→ActualSeparatedModelL2 (Real.conjExponent r) r):
    PlanarFourier.VariationCarlesonInput :=
  variation_from_actual_full_model (fun r hr=>full_model_from_separated (H r hr))

end
end PlanarFourier.OST

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.OST.flat_integrand_integrable
#print axioms PlanarFourier.OST.flat_joint_measurable
#print axioms PlanarFourier.OST.flat_along_measurable
#print axioms PlanarFourier.OST.volume_ae_not_cutoff
#print axioms PlanarFourier.OST.flat_cutoff_continuous_seq
#print axioms PlanarFourier.OST.flat_interval_diff
#print axioms PlanarFourier.OST.dualFourierOutput_eq_jumps
#print axioms PlanarFourier.OST.dualFourierOutput_measurable
#print axioms PlanarFourier.OST.actual_dual_from_model
#print axioms PlanarFourier.OST.candidateList_sorted
#print axioms PlanarFourier.OST.candidateList_length
#print axioms PlanarFourier.OST.candidateList_mem
#print axioms PlanarFourier.OST.member_lt_dummyBase
#print axioms PlanarFourier.OST.paddedCutoff_strict
#print axioms PlanarFourier.OST.activeJump_measurable
#print axioms PlanarFourier.OST.ost_list_two_step_induction
#print axioms PlanarFourier.OST.jumpMass_map_real
#print axioms PlanarFourier.OST.jumpMass_range
#print axioms PlanarFourier.OST.jumpMass_eq_active
#print axioms PlanarFourier.OST.selectBest_dominates
#print axioms PlanarFourier.OST.selectBest_score_measurable
#print axioms PlanarFourier.OST.selectBest_measurable_comp
#print axioms PlanarFourier.OST.dualMass_nonneg
#print axioms PlanarFourier.OST.optimalDual_norm
#print axioms PlanarFourier.OST.optimalDual_budget
#print axioms PlanarFourier.OST.optimalDual_pairing
#print axioms PlanarFourier.OST.optimalDual_zero
#print axioms PlanarFourier.OST.dualMass_measurable
#print axioms PlanarFourier.OST.optimalDual_measurable
#print axioms PlanarFourier.OST.spectralInput_energy
#print axioms PlanarFourier.OST.variation_from_actual_full_model
#print axioms PlanarFourier.OST.OST_variation_of_separated
