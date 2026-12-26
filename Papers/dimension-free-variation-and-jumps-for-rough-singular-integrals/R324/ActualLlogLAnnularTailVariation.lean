import R324.ActualAnnularTailVariationAtom
import R324.ActualVariationMonotone
import R324.ActualAnnularMonotoneJump
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

theorem actual_angular_cutoff_annularTail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)(n:ℕ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*angularTotalJumpBudget K J)^2):=by
  let w:Option (Fin n)→ℝ:=fun i=>variationScale q*angularPieceJumpBudget K J i
  have hw:∀i,0<w i:=fun i=>mul_pos (variationScale_pos q) (angularPieceJumpBudget_pos K hJ i)
  have hW:0<∑i,w i:=Finset.sum_pos (fun i _=>hw i) ⟨none,Finset.mem_univ _⟩
  have hM:∀i:Option (Fin n),(∫⁻x,(finiteVariationPower (fun k:Time N=>annularTail (angularPiece K i) S (l k) f x) q)^(2/q))≤
      ENNReal.ofReal (w i)^2:=by
    intro i
    rw [←ENNReal.ofReal_pow (hw i).le]
    cases i with
    | none=>
      have hmE:=angularLowBand_measurable hmK
      have h:=actual_annular_tail_variation_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num)
        (angularJumpLow_cost_bounds hmK hK).1 (angularJumpLow_cost_bounds hmK hK).2 S l hl hq hf hJ hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change (variationScale q*offsetSumBudget 0 8 J)^2≤(variationScale q*(7*offsetSumBudget 0 8 J))^2
      nlinarith only [sq_nonneg (variationScale q*offsetSumBudget 0 8 J)]
    | some m=>
      have hmE:=angularDyadicBand_measurable hmK m.1
      have h:=actual_annular_tail_variation_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) (4*m.1+4) (angularJumpAtomA_pos K m.1)
        (angularJumpAtom_cost_bounds hmK hK m.1).1 (angularJumpAtom_cost_bounds hmK hK m.1).2 S l hl hq hf hJ hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change (variationScale q*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2≤
        (variationScale q*(7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J))^2
      nlinarith only [sq_nonneg (variationScale q*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)]
  have h:=actual_finite_weighted_sum_variation_L2 volume
    (fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x)
    (fun i k=>(hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable)
    w hw (show 1≤q by linarith) hW rfl hM
  simp_rw [←actual_annularTail_cutoff_eq hmK hK S _ n hf] at h
  rw [←ENNReal.ofReal_pow hW.le] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hW.le ?_ 2))
  unfold w
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (angularPieceJumpBudget_sum hmK hK hFin hJ n) (variationScale_pos q).le

theorem actual_LlogL_annularTail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*angularTotalJumpBudget K J)^2):=by
  exact actual_finite_variation_L2_ae_limit volume
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (by linarith:0<q)
    (Eventually.of_forall fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x) _
    (fun n=>actual_angular_cutoff_annularTail_variation_L2 hmK hK hFin S n l hl hq hf hJ hBudget)

set_option maxHeartbeats 12000000 in
theorem actual_LlogL_annularTail_variation_L2_monotone {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:Monotone l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*angularTotalJumpBudget K J)^2):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_left (by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)]
    ring
  have h:=actual_LlogL_annularTail_variation_L2 hmK hK hZero hFin S L hL hq hf hJ hBudget
  have he:Monotone e:=fun i j hij=>show (l i-l 0).toNat≤(l j-l 0).toNat from Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hPt:∀x:Plane,finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q≤finiteVariationPower (fun i:Time M=>annularTail K S (L i) f x) q:=by
    intro x
    have hE:(fun i:Time N=>annularTail K S (l i) f x)=(fun i:Time N=>annularTail K S (L (e i)) f x):=funext (fun i=>by rw [hEq i])
    rw [hE]
    let b:Time M→ℂ:=fun i=>annularTail K S (L i) f x
    change finiteVariationPower (fun i=>b (e i)) q≤finiteVariationPower b q
    exact finiteVariationPower_monotone_reindex b e he (by linarith:0<q)
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (show 0≤2/q by positivity))).trans h
end
end R324
