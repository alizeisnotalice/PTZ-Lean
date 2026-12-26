import R363.ActualChain
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3000000

lemma logWidth_lt_zero_iff {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):
    logWidth C i l<0 ↔ C.r i l<C.s i:=by
  unfold logWidth
  rw [Real.log_neg_iff (div_pos (C.hr_pos i l) (C.hs_pos i)),div_lt_one (C.hs_pos i)]

lemma logWidth_nonneg_iff {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):
    0≤logWidth C i l ↔ C.s i≤C.r i l:=by
  simpa only [not_lt] using not_congr (logWidth_lt_zero_iff C i l)

lemma kRate_nonneg {d:ℕ} (C:BoxChain d) (l:ℝ):0≤kRate C l:=by
  unfold kRate
  apply sum_nonneg
  intro i _
  split_ifs
  · exact le_rfl
  · exact C.ha_nonneg i l

lemma tSum_primitive {d:ℕ} (C:ActualBoxChain d):
    Primitive (tSum C.toChain) (kRate C.toChain):=by
  have H (i:Fin d):Primitive (fun l=>tCoord (C.s i) (C.r i l))
      (fun l=>if 0≤logWidth C i l then logRate C i l else 0):=
    (logWidth_primitive C i).max_zero (logWidth_mono C i) (logRate_nonneg C i)
  have T:=Primitive.sum _ _ H
  have he:(fun l=>∑ i:Fin d,if 0≤logWidth C i l then logRate C i l else 0)=kRate C.toChain:=by
    funext l
    unfold kRate
    apply sum_congr rfl
    intro i _
    change (if 0≤logWidth C i l then logRate C i l else 0)=(if C.r i l<C.s i then 0 else logRate C i l)
    by_cases hi:C.r i l<C.s i
    · simp [hi,not_le.mpr ((logWidth_lt_zero_iff C i l).mpr hi)]
    · simp [hi,(logWidth_nonneg_iff C i l).mpr (le_of_not_gt hi)]
  simpa only [he] using T

lemma pFun_eq_exp_logWidth {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):
    pFun (C.s i) (C.r i l)=Real.exp (min 0 (logWidth C i l))*Real.exp (-max 0 (logWidth C i l)):=by
  by_cases hr:C.r i l<C.s i
  · have h:= (logWidth_lt_zero_iff C i l).mpr hr
    rw [min_eq_right h.le,max_eq_left h.le,neg_zero,Real.exp_zero,mul_one]
    unfold pFun logWidth
    rw [min_eq_right hr.le,max_eq_left hr.le,Real.exp_log (div_pos (C.hr_pos i l) (C.hs_pos i))]
  · have h:= (logWidth_nonneg_iff C i l).mpr (le_of_not_gt hr)
    rw [min_eq_left h,max_eq_right h,Real.exp_zero,one_mul,Real.exp_neg]
    unfold pFun logWidth
    rw [min_eq_left (le_of_not_gt hr),max_eq_right (le_of_not_gt hr),Real.exp_log (div_pos (C.hr_pos i l) (C.hs_pos i)),inv_div]

def pRate {d:ℕ} (C:ActualBoxChain d) (i:Fin d) (l:ℝ):ℝ:=
  sigma C.toChain i l * logRate C i l * pFun (C.s i) (C.r i l)

lemma pFun_primitive {d:ℕ} (C:ActualBoxChain d) (i:Fin d):
    Primitive (fun l=>pFun (C.s i) (C.r i l)) (pRate C i):=by
  have hp:=logWidth_primitive C i
  have hm:=logWidth_mono C i
  have ha:=logRate_nonneg C i
  have hmin:=hp.min_zero hm ha
  have hmax:=hp.max_zero hm ha
  have hExp:Primitive Real.exp Real.exp:=Primitive.of_cont_deriv Real.continuous_exp Real.hasDerivAt_exp
  have hNegExp:Primitive (fun x:ℝ=>Real.exp (-x)) (fun x=>-Real.exp (-x)):=by
    apply Primitive.of_cont_deriv (by fun_prop)
    intro x
    convert ((hasDerivAt_id x).neg.exp) using 1
    simp
  have hM1:Monotone (fun x=>min 0 (logWidth C i x)):=fun u v h=>min_le_min_left _ (hm h)
  have hM2:Monotone (fun x=>max 0 (logWidth C i x)):=fun u v h=>max_le_max_left _ (hm h)
  have hA:=hmin.comp_mono hM1 (fun x=>by split_ifs <;> simp [ha x]) hExp
  have hB:=hmax.comp_mono hM2 (fun x=>by split_ifs <;> simp [ha x]) hNegExp
  have H:=hA.mul hB
  have he:(fun x=>(Real.exp ∘ fun x=>min 0 (logWidth C i x)) x*((fun x:ℝ=>Real.exp (-x)) ∘ fun x=>max 0 (logWidth C i x)) x)=
      (fun x=>pFun (C.s i) (C.r i x)):=by
    funext l;exact (pFun_eq_exp_logWidth C i l).symm
  have hMeas:Measurable (pRate C i):=by
    unfold pRate sigma pFun
    have hS:Measurable (fun l=>if C.r i l<C.s i then (1:ℝ) else -1):=measurable_const.piecewise (measurableSet_lt (C.hr_cont i).measurable measurable_const) measurable_const
    exact (hS.mul hp.meas).mul ((measurable_const.min (C.hr_cont i).measurable).div (measurable_const.max (C.hr_cont i).measurable))
  apply (H.congr_fun he).congr_rate hMeas
  apply Eventually.of_forall
  intro l
  simp only [Function.comp_apply]
  rw [pRate,pFun_eq_exp_logWidth]
  unfold sigma
  change _=(if C.r i l<C.s i then 1 else -1)*logRate C i l*_
  by_cases hh:C.r i l<C.s i
  · have hl:logWidth C i l<0:=(logWidth_lt_zero_iff C i l).mpr hh
    simp [hh,hl,not_le.mpr hl]; ring
  · have hl:0≤logWidth C i l:=(logWidth_nonneg_iff C i l).mpr (le_of_not_gt hh)
    simp [hh,hl,not_lt.mpr hl]

def mixP {d:ℕ} (C:ActualBoxChain d) (l:ℝ) (i:Fin d):ℝ:=pFun (C.s i) (C.r i l)
def mixFactor {d:ℕ} (p:Fin d→ℝ) (J:Finset (Fin d)) (i:Fin d):ℝ:=if i∈J then p i else 1-p i
def otherWeight {d:ℕ} (p:Fin d→ℝ) (J:Finset (Fin d)) (i:Fin d):ℝ:=
  ∏ j∈univ.erase i,mixFactor p J j

lemma piWeight_eq_prod {d:ℕ} (p:Fin d→ℝ) (J:Finset (Fin d)):piWeight p J=∏ i:Fin d,mixFactor p J i:=by
  classical
  unfold mixFactor piWeight
  rw [Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,show ((Finset.univ:Finset (Fin d)).filter (fun i=>i∉J))=Jᶜ from by ext i;simp]

lemma piWeight_primitive {d:ℕ} (C:ActualBoxChain d) (J:Finset (Fin d)):
    Primitive (fun l=>piWeight (mixP C l) J)
      (fun l=>∑ i:Fin d,(if i∈J then pRate C i l else -pRate C i l)*otherWeight (mixP C l) J i):=by
  classical
  have H (i:Fin d):Primitive (fun l=>mixFactor (mixP C l) J i)
      (fun l=>if i∈J then pRate C i l else -pRate C i l):=by
    by_cases hi:i∈J
    · simpa [mixFactor,mixP,hi] using pFun_primitive C i
    · have P:=(Primitive.const 1).add (pFun_primitive C i).neg
      simpa [mixFactor,mixP,hi,sub_eq_add_neg] using P
  have P:=Primitive.finset_prod (Finset.univ:Finset (Fin d)) _ _ (fun i _=>H i)
  simpa only [piWeight_eq_prod,otherWeight] using P

end
end R363
