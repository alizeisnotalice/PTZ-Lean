import Directional.PositiveFactorization
namespace Directional
open MeasureTheory Set Filter Real Finset R324
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {X I:Type*}[MeasurableSpace X][Fintype I]

def seqSup (T:I → (X → ℝ≥0∞) → X → ℝ≥0∞)(f:I → X → ℝ≥0∞)(x:X):ℝ≥0∞:=⨆i,T i (f i) x
def seqSquare (g:I → X → ℝ≥0∞)(x:X):ℝ≥0∞:=(∑i,(g i x)^2)^(1/2:ℝ)
lemma seqSquare_measurable {g:I → X → ℝ≥0∞}(hg:∀i,Measurable (g i)):Measurable (seqSquare g):=
  (Finset.univ.measurable_sum (fun i _=> (hg i).pow_const 2)).pow_const _
lemma seqSquare_finite {g:I → X → ℝ≥0∞}(hg:∀i x,g i x≠⊤)(x:X):seqSquare g x≠⊤:=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.sum_ne_top.mpr (fun i _=> ENNReal.pow_ne_top (hg i x)))
lemma seqSquare_sq (g:I → X → ℝ≥0∞)(x:X):(seqSquare g x)^2=∑i,(g i x)^2:=by
  unfold seqSquare
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num
lemma seqSquare_ge (g:I → X → ℝ≥0∞)(x:X)(i:I):g i x ≤ seqSquare g x:=by
  have h:(g i x)^2 ≤ ∑j,(g j x)^2:=Finset.single_le_sum (f:=fun j:I=>(g j x)^2) (fun _ _=>bot_le) (mem_univ i)
  have h':=(ENNReal.rpow_le_rpow h (by norm_num:0 ≤ (1/2:ℝ)))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul,show (2:ℕ)*(1/2:ℝ)=1 by norm_num,ENNReal.rpow_one] at h'
  exact h'

def seqFactor (g:I → X → ℝ≥0∞)(p:ℝ)(i:I)(x:X):ℝ≥0∞:=
  (g i x)^(2/p)*(seqSquare g x)^(1-2/p)
lemma seqFactor_measurable {g:I → X → ℝ≥0∞}(hg:∀i,Measurable (g i))(p:ℝ)(i:I):
    Measurable (seqFactor g p i):=(hg i).pow_const _ |>.mul ((seqSquare_measurable hg).pow_const _)

lemma seqFactor_identity {g:I → X → ℝ≥0∞}(hg:∀i x,g i x≠⊤){p:ℝ}(hp:0 < p)(hp2:p < 2)(x:X)(i:I):
    g i x=(seqFactor g p i x)^(p/2)*(seqSquare g x)^(1-p/2):=by
  let G:=seqSquare g x
  have hGt:G≠⊤:=seqSquare_finite hg x
  have h:0 < 1-p/2:=by linarith
  by_cases hG:G=0
  · have hi:g i x=0:=le_antisymm ((seqSquare_ge g x i).trans_eq hG) bot_le
    change g i x=((g i x)^(2/p)*G^(1-2/p))^(p/2)*G^(1-p/2)
    rw [hi,hG,ENNReal.zero_rpow_of_pos h,mul_zero]
  change g i x=((g i x)^(2/p)*G^(1-2/p))^(p/2)*G^(1-p/2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show (2/p)*(p/2)=1 by field_simp [hp.ne'],ENNReal.rpow_one,mul_assoc,
    ←ENNReal.rpow_add _ _ hG hGt]
  have he:(1-2/p)*(p/2)+(1-p/2)=0:=by field_simp [hp.ne'] <;> ring
  rw [he,ENNReal.rpow_zero,mul_one]

lemma seqFactor_energy {g:I → X → ℝ≥0∞}(hg:∀i x,g i x≠⊤){p:ℝ}(hp:0 < p)(hp2:p < 2)(x:X):
    (∑i,(seqFactor g p i x)^p)=(seqSquare g x)^p:=by
  let G:=seqSquare g x
  have hGt:G≠⊤:=seqSquare_finite hg x
  by_cases hG:G=0
  · have hi:∀i,g i x=0:=fun i=> le_antisymm ((seqSquare_ge g x i).trans_eq hG) bot_le
    change (∑i,((g i x)^(2/p)*G^(1-2/p))^p)=G^p
    simp [hi,hG,ENNReal.zero_rpow_of_pos hp,ENNReal.zero_rpow_of_pos (show 0 < 2/p by positivity)]
  have he:∀i,(seqFactor g p i x)^p=(g i x)^2*G^(p-2):=by
    intro i
    unfold seqFactor
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      show 2/p*p=2 by field_simp [hp.ne'],show (1-2/p)*p=p-2 by field_simp [hp.ne'] <;> ring]
    rw [←ENNReal.rpow_natCast]
    rfl
  simp_rw [he]
  rw [←Finset.sum_mul,←seqSquare_sq g x]
  change G^2*G^(p-2)=G^p
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_add _ _ hG hGt]
  congr 1
  norm_num <;> ring

lemma seqSquare_dominates_lp {g:I → X → ℝ≥0∞}{p:ℝ}(hp:2 ≤ p)(x:X):
    (∑i,(g i x)^p) ≤ (seqSquare g x)^p:=by
  let G:=seqSquare g x
  have hE:∀i,(g i x)^p=(g i x)^2*(g i x)^(p-2):=by
    intro i
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)]
    congr 1
    norm_num <;> ring
  calc
    _ ≤ ∑i,(g i x)^2*G^(p-2):=Finset.sum_le_sum fun i _=> by
      rw [hE i]
      exact mul_le_mul_left' (ENNReal.rpow_le_rpow (seqSquare_ge g x i) (by linarith)) _
    _=G^2*G^(p-2):=by rw [←Finset.sum_mul,seqSquare_sq]
    _=G^p:=by
      rw [←ENNReal.rpow_natCast,←ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)]
      congr 1
      norm_num <;> ring

lemma seqSup_energy_sum (μ:Measure X)(T:I → (X → ℝ≥0∞) → X → ℝ≥0∞)
    (hm:∀i,PositiveMeasurable (T i))(f:I → X → ℝ≥0∞)(hf:∀i,Measurable (f i))
    {p:ℝ}(hp:0 < p)(B:ℝ≥0∞)
    (hB:∀i,(∫⁻x,T i (f i) x^p ∂μ) ≤ B*(∫⁻x,f i x^p ∂μ)):
    (∫⁻x,seqSup T f x^p ∂μ) ≤ B*(∫⁻x,∑i,f i x^p ∂μ):=by
  have hpw:∀x,(seqSup T f x)^p ≤ ∑i,T i (f i) x^p:=by
    intro x
    unfold seqSup
    rw [ennreal_rpow_isup _ hp]
    exact iSup_le fun i=>Finset.single_le_sum (f:=fun j:I=>T j (f j) x^p) (fun _ _=>bot_le) (mem_univ i)
  refine (lintegral_mono hpw).trans ?_
  rw [lintegral_finset_sum _ (fun i _=> (hm i (hf i)).pow_const _),
    lintegral_finset_sum _ (fun i _=> (hf i).pow_const _),Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _=> hB i)

/-- Source §6 exact low-p nonlinear interpolation: all maxima stay
positive, no linearization or sequence independence assumption. Energy
constants A and B are the actual p-th powers of the scalar norms. -/
theorem positive_sequence_interpolation (μ:Measure X)(T:I → (X → ℝ≥0∞) → X → ℝ≥0∞)
    (U:(X → ℝ≥0∞) → X → ℝ≥0∞)(hm:∀i,PositiveMeasurable (T i))(hmU:PositiveMeasurable U)
    (hMult:∀i,PositiveMultiplicative (T i))(hDom:∀i f x,T i f x ≤ U f x)
    (g:I → X → ℝ≥0∞)(hg:∀i,Measurable (g i))(hgFin:∀i x,g i x≠⊤){p:ℝ}(hp:1 < p)(hp2:p < 2)
    (A B:ℝ≥0∞)
    (hA:∀f:X → ℝ≥0∞,Measurable f → (∫⁻x,U f x^p ∂μ) ≤ A*(∫⁻x,f x^p ∂μ))
    (hB:∀i (f:X → ℝ≥0∞),Measurable f → (∫⁻x,T i f x^p ∂μ) ≤ B*(∫⁻x,f x^p ∂μ)):
    (∫⁻x,(seqSup T g x)^p ∂μ) ≤ B^(p/2)*A^(1-p/2)*(∫⁻x,(seqSquare g x)^p ∂μ):=by
  let a:=p/2
  let b:=1-p/2
  have ha:0 < a:=by unfold a;linarith
  have hb:0 < b:=by unfold b;linarith
  have hab:a+b=1:=by unfold a b;ring
  let G:=seqSquare g
  let V:=seqFactor g p
  let F:=seqSup T V
  have hmG:Measurable G:=seqSquare_measurable hg
  have hmV:∀i,Measurable (V i):=fun i=> seqFactor_measurable hg p i
  have hmF:Measurable F:=Measurable.iSup (fun i=> hm i (hmV i))
  have hPt:∀x,seqSup T g x ≤ (F x)^a*(U G x)^b:=by
    intro x
    unfold seqSup
    apply iSup_le
    intro i
    have he:g i=fun x=> (V i x)^a*(G x)^b:=funext fun x=> seqFactor_identity hgFin (by linarith) hp2 x i
    have h:=hMult i (hmV i) hmG ha hb hab x
    rw [←he] at h
    exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup (fun i=> T i (V i) x) i) ha.le)
      (ENNReal.rpow_le_rpow (hDom i G x) hb.le))
  have hPow:∀x,(seqSup T g x)^p ≤ (F x^p)^a*(U G x^p)^b:=by
    intro x
    refine (ENNReal.rpow_le_rpow (hPt x) (by linarith)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith),←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul,←ENNReal.rpow_mul]
    congr 2  <;>  ring
  let E:=∫⁻x,G x^p ∂μ
  refine (lintegral_mono hPow).trans ?_
  refine (measurableHolder_product μ (hmF.pow_const p) ((hmU hmG).pow_const p) ha hb hab).trans ?_
  have hV:=seqSup_energy_sum μ T hm V hmV (by linarith:0 < p) B (fun i=> hB i (V i) (hmV i))
  have hEq:∀x,∑i,V i x^p=G x^p:=fun x=> seqFactor_energy hgFin (by linarith) hp2 x
  simp_rw [hEq] at hV
  have hG:=hA G hmG
  refine (mul_le_mul' (ENNReal.rpow_le_rpow hV ha.le) (ENNReal.rpow_le_rpow hG hb.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le]
  change B^a*E^a*(A^b*E^b)=B^a*A^b*E
  rw [show B^a*E^a*(A^b*E^b)=B^a*A^b*(E^a*E^b) by ring,
    ←ENNReal.rpow_add_of_nonneg _ _ ha.le hb.le,hab,ENNReal.rpow_one]

end
end Directional
