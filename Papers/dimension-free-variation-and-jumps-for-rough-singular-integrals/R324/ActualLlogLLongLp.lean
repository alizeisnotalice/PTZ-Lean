import R324.ActualLongAngularScale
import R324.ActualLlogLAnnularTailJump
namespace R324
open MeasureTheory Set Filter Finset Real Complex
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {N:ℕ}
def longAngularCost {n:ℕ}(K:Circle→ℂ):Option (Fin n)→ℝ
  | none=>8
  | some i=>(4*(i.val:ℝ)+5)*angularJumpAtomA K i.val
lemma longAngularCost_nonneg {n:ℕ}(K:Circle→ℂ)(i:Option (Fin n)):0≤longAngularCost K i:=by
  cases i with
  | none=>norm_num [longAngularCost]
  | some i=>unfold longAngularCost;have:=angularJumpAtomA_pos K i.val;positivity
def longAngularUnitCost:ℝ:=8+5*(2*(1+(Real.log 2)⁻¹)+64)
lemma longAngularCost_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hMod:orliczModular circleProb K 1≤1)(n:ℕ):
    ∑i:Option (Fin n),longAngularCost K i≤longAngularUnitCost:=by
  rw [Fintype.sum_option]
  change 8+∑i:Fin n,(4*(i.val:ℝ)+5)*angularJumpAtomA K i.val≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>(4*(m:ℝ)+5)*angularJumpAtomA K m)]
  have h:=angularJumpAtom_weighted_sum hmK hK (hMod.trans_lt ENNReal.one_lt_top) n
  have hM:(orliczModular circleProb K 1).toReal≤1:=by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hMod
  have hCoef:0≤2*(1+(Real.log 2)⁻¹):=by have:=Real.log_pos (by norm_num:1<(2:ℝ));positivity
  have hBudget:=h.trans (add_le_add_right (show 2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal≤2*(1+(Real.log 2)⁻¹) from
     (mul_le_mul_of_nonneg_left hM hCoef).trans_eq (mul_one _)) _)
  calc
    _≤8+∑m∈Finset.range n,5*((m+1:ℝ)*angularJumpAtomA K m):=by
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro m hm
      have hm0:0≤(m:ℝ):=by positivity
      have hA:0≤angularJumpAtomA K m:=(angularJumpAtomA_pos K m).le
      nlinarith
    _=8+5*∑m∈Finset.range n,(m+1:ℝ)*angularJumpAtomA K m:=by rw [Finset.mul_sum]
    _≤_:=add_le_add_left (mul_le_mul_of_nonneg_left hBudget (by norm_num)) _
def longLlogLNormMomentC (kind:Fin 3)(p q:ℝ):ℝ≥0∞:=
  pathSumLoss kind p*(ENNReal.ofReal longAngularUnitCost*longAtomNormC kind p q)^p
lemma longLlogLNormMomentC_finite (kind:Fin 3){p q:ℝ}(hp:1<p)(hq:2<q):longLlogLNormMomentC kind p q≠⊤:=by
  unfold longLlogLNormMomentC
  exact ENNReal.mul_ne_top (pathSumLoss_finite kind hp) (ENNReal.rpow_ne_top_of_nonneg (by linarith)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (longAtomNormC_finite kind hp hq)))
lemma actual_angularPiece_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {n:ℕ}(i:Option (Fin n))(kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:BoundedData volume f){p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun k=>annularTail (angularPiece K i) S (l k) f x))^p)≤
      (ENNReal.ofReal (longAngularCost K i)*longAtomNormC kind p q)^p*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  cases i with
  | none=>
    have hmE:=angularLowBand_measurable hmK
    have h:=actual_longAtom_scaled_Lp (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
      (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num) (angularJumpLow_cost_bounds hmK hK).1
      (angularJumpLow_cost_bounds hmK hK).2 kind S l hl hf hp hq hlam
    simpa [angularPiece,longAngularCost] using h
  | some i=>
    have hmE:=angularDyadicBand_measurable hmK i.val
    have h:=actual_longAtom_scaled_Lp (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
      (angularAtom_zero hK hmE) (4*i.val+4) (angularJumpAtomA_pos K i.val) (angularJumpAtom_cost_bounds hmK hK i.val).1
      (angularJumpAtom_cost_bounds hmK hK i.val).2 kind S l hl hf hp hq hlam
    refine h.trans_eq ?_
    unfold longAngularCost
    have hh:0≤4*(i.val:ℝ)+5:=by positivity
    rw [ENNReal.ofReal_mul hh,ENNReal.ofReal_add (by positivity:0≤4*(i.val:ℝ)) (by norm_num),
      ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    push_cast
    congr 2
    ring
theorem actual_longLlogL_class_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:FourierFunctionClass f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      longLlogLNormMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  have hB:BoundedData volume f:=⟨hf.continuous.measurable,hf.integrable,hf.bounded.choose,
      le_trans (norm_nonneg (f 0)) (hf.bounded.choose_spec 0),hf.bounded.choose_spec⟩
  let C:=longAtomNormC kind p q
  let J:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^p)
  refine actual_gauge_path_ae_limit volume kind
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (Eventually.of_forall fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x)
    (by linarith) hq hlam _ (fun n=>?_)
  let a:=fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x
  let c:=fun i:Option (Fin n)=>ENNReal.ofReal (longAngularCost K i)*C*J^(1/p)
  have hc:∀i,c i≠⊤:=fun i=>ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (longAtomNormC_finite kind hp hq))
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (boundedData_power_finite hB hp))
  have hm:∀i k,Measurable (fun x=>a i x k):=fun i k=>(hf.annularTail
    (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable
  have hBudget:∀i u,0<u→(∫⁻x,pathNorm kind q u (a i x)^p)≤(c i)^p:=by
    intro i u hu
    unfold a c
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
    exact actual_angularPiece_Lp hmK hK i kind S l hl hB hp hq hu
  have h:=actual_pathSumReceiver_Lp volume a hm kind c hc hp hq hlam hBudget
  have he:∀x i,∑j:Option (Fin n),a j x i=annularTail (angularAtom K (angularCutoff K n)) S (l i) f x:=
    fun x i=>(actual_annularTail_cutoff_eq hmK hK S (l i) n hf x).symm
  simp_rw [he] at h
  refine h.trans ?_
  have hSum:∑i:Option (Fin n),c i≤ENNReal.ofReal longAngularUnitCost*C*J^(1/p):=by
    unfold c
    rw [←Finset.sum_mul,←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun i _=>longAngularCost_nonneg K i)]
    exact mul_le_mul_right' (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (longAngularCost_sum hmK hK hMod n)) _) _
  refine (mul_le_mul_left' (ENNReal.rpow_le_rpow hSum (by linarith:0≤p)) _).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith:0≤p),←ENNReal.rpow_mul,show 1/p*p=1 by field_simp [ne_of_gt (by linarith:0<p)],ENNReal.rpow_one]
  unfold longLlogLNormMomentC C J
  ring

theorem actual_longLlogL_bounded_Lp {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (kind:Fin 3)(S:Finset ℤ)(l:Time N→ℤ)(hl:StrictMono l){f:Plane→ℂ}(hf:BoundedData volume f)
    {p q lam:ℝ}(hp:1<p)(hq:2<q)(hlam:0<lam):
    (∫⁻x,(pathNorm kind q lam (fun i=>annularTail K S (l i) f x))^p)≤
      longLlogLNormMomentC kind p q*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  obtain ⟨hmf,hif,M,hM,hB⟩:=hf
  let g:=inputMollified f
  have hmg:∀n,Measurable (g n):=fun n=>(inputMollifiedSchwartz hmf hB n).continuous.measurable
  have hBg:∀n x,‖g n x‖≤M:=fun n=>inputMollified_bound hmf hB n
  let a:=fun n x i=>annularTail K S (l i) (g n) x
  let b:=fun x i=>annularTail K S (l i) f x
  have hma:∀n i,Measurable (fun x=>a n x i):=fun n i=>annularTail_measurable_actual hmK hK S (l i) (hmg n)
  have hAE:∀ᵐx:Plane ∂volume,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)):=
    ae_all_iff.mpr (fun i=>annularTail_actual_ae_limit hmK hK S (l i) g f hmg hmf hBg (actual_inputMollified_ae_tendsto hmf hB))
  refine actual_gauge_path_ae_limit volume kind a b hma hAE (by linarith) hq hlam _ (fun n=>?_)
  exact (actual_longLlogL_class_Lp hmK hZero hMod kind S l hl
    (fourierFunction_schwartz (inputMollifiedSchwartz hmf hB n)) hp hq hlam).trans
    (mul_le_mul_left' (actual_inputMollified_Lp_contraction hmf n (p:=p) hp.le) _)
end
end R324
