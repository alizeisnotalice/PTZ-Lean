import R324.ActualAngularJumpCost
import R324.ActualAngularTailCutoff
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def angularPieceJumpBudget {n:ℕ}(K:Circle→ℂ)(J:ℝ):Option (Fin n)→ℝ
  | none=>7*offsetSumBudget 0 8 J
  | some m=>7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J
lemma angularPieceJumpBudget_pos {n:ℕ}(K:Circle→ℂ){J:ℝ}(hJ:0<J)(i:Option (Fin n)):
    0<angularPieceJumpBudget K J i:=by
  cases i with
  | none=>unfold angularPieceJumpBudget offsetSumBudget; positivity
  | some m=>
    unfold angularPieceJumpBudget offsetSumBudget
    have h:=angularJumpAtomA_pos K m.1
    positivity

def angularTotalJumpBudget (K:Circle→ℂ)(J:ℝ):ℝ:=
  42000*J*(8*(2+annularGeom.toReal)+(14+annularGeom.toReal)*
    (2*(1+(Real.log 2)⁻¹)*(orliczModular circleProb K 1).toReal+64))

lemma angularPieceJumpBudget_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤){J:ℝ}(hJ:0<J)(n:ℕ):
    ∑i:Option (Fin n),angularPieceJumpBudget K J i≤angularTotalJumpBudget K J:=by
  rw [Fintype.sum_option]
  change 7*offsetSumBudget 0 8 J+
    ∑m:Fin n,7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J≤_
  rw [Fin.sum_univ_eq_sum_range (fun m:ℕ=>7*offsetSumBudget (4*m+4) (angularJumpAtomA K m) J) n]
  have h1:∀m:ℕ,7*offsetSumBudget (4*m+4) (angularJumpAtomA K m) J≤
      (42000*J*(14+annularGeom.toReal))*((m+1:ℝ)*angularJumpAtomA K m):=by
    intro m
    unfold offsetSumBudget
    push_cast
    have hA:=angularJumpAtomA_pos K m
    have hm:0≤(m:ℝ):=by positivity
    have hg:0≤annularGeom.toReal:=ENNReal.toReal_nonneg
    have he:2+3*(4*(m:ℝ)+4)+annularGeom.toReal≤(14+annularGeom.toReal)*(m+1):=by
      nlinarith only [hm,hg,mul_nonneg hm hg]
    calc
      _=(42000*J*angularJumpAtomA K m)*(2+3*(4*(m:ℝ)+4)+annularGeom.toReal):=by ring
      _≤(42000*J*angularJumpAtomA K m)*((14+annularGeom.toReal)*(m+1)):=mul_le_mul_of_nonneg_left he (by positivity)
      _=_:=by ring
  refine (add_le_add_left (Finset.sum_le_sum (fun m _=>h1 m)) _).trans ?_
  rw [←Finset.mul_sum]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (angularJumpAtom_weighted_sum hmK hK hFin n) (by positivity)) _).trans_eq ?_
  unfold angularTotalJumpBudget offsetSumBudget
  push_cast
  ring

theorem actual_angular_cutoff_annularTail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)(n:ℕ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail
      (angularAtom K (angularCutoff K n)) S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  let w:Option (Fin n)→ℝ:=angularPieceJumpBudget K J
  have hw:∀i,0<w i:=angularPieceJumpBudget_pos K hJ
  have hW:0<∑i,w i:=Finset.sum_pos (fun i _=>hw i) ⟨none,Finset.mem_univ _⟩
  have hM:∀i:Option (Fin n),∀u,0<u→ENNReal.ofReal (u^2)*(∫⁻x,
      (finiteJumpCount (fun k:Time N=>annularTail (angularPiece K i) S (l k) f x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w i)^2):=by
    intro i u hu
    cases i with
    | none=>
      have hmE:=angularLowBand_measurable hmK
      have h:=actual_annular_tail_jump_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num)
        (angularJumpLow_cost_bounds hmK hK).1 (angularJumpLow_cost_bounds hmK hK).2 S l hl hf hJ hu hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change 48*(offsetSumBudget 0 8 J)^2≤(7*offsetSumBudget 0 8 J)^2
      nlinarith only [sq_nonneg (offsetSumBudget 0 8 J)]
    | some m=>
      have hmE:=angularDyadicBand_measurable hmK m.1
      have h:=actual_annular_tail_jump_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) (4*m.1+4) (angularJumpAtomA_pos K m.1)
        (angularJumpAtom_cost_bounds hmK hK m.1).1 (angularJumpAtom_cost_bounds hmK hK m.1).2 S l hl hf hJ hu hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change 48*(offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2≤
        (7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2
      nlinarith only [sq_nonneg (offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)]
  have h:=actual_finite_weighted_sum_jump_L2 volume
    (fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x)
    (fun i k=>(hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable)
    w hw hW rfl hlam hM
  simp_rw [←actual_annularTail_cutoff_eq hmK hK S _ n hf] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hW.le (angularPieceJumpBudget_sum hmK hK hFin hJ n) 2) (by norm_num)))

/-- Full genuine planar L² long jump of arbitrary measurable mean-zero
LlogL circle kernel, all finite dyadic annuli and increasing samples;
unit modular at scale 1 need not be bounded by 1, only finite. -/
theorem actual_LlogL_annularTail_jump_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J lam:ℝ}(hJ:0<J)(hlam:0<lam)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i:Time N=>annularTail K S (l i) f x) lam:ℝ≥0∞))≤
      ENNReal.ofReal (48*(angularTotalJumpBudget K J)^2):=by
  exact actual_jump_L2_pointwise_limit volume
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x) hlam _
    (fun n=>actual_angular_cutoff_annularTail_jump_L2 hmK hK hFin S n l hl hf hJ hlam hBudget)
end
end R324
