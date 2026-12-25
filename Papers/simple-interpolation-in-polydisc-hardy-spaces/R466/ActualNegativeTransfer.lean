import R466.ActualPowerReduction
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
universe u

theorem subunit_integer_choice {p:ℝ} (hp:0<p) (hp1:p<1):
    ∃ k:ℕ,0<k∧1≤(k:ℝ)*p∧(k:ℝ)*p≤2:=by
  let k:=⌈1/p⌉₊
  have hK:0<k:=Nat.ceil_pos.mpr (one_div_pos.mpr hp)
  have hL:=Nat.le_ceil (1/p)
  have hU:=Nat.ceil_lt_add_one (one_div_nonneg.mpr hp.le)
  refine ⟨k,hK,?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_right hL hp.le
    rwa [one_div_mul_cancel hp.ne'] at H
  · have H:=mul_lt_mul_of_pos_right hU hp
    rw [add_mul,one_div_mul_cancel hp.ne',one_mul] at H
    exact (H.trans (by linarith)).le

theorem tail_analytic {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    PolydiscAnalytic (fun w:Fin (d+1)→ℂ=>f (Fin.tail w)):=by
  have hTail:Continuous (fun w:Fin (d+1)→ℂ=>Fin.tail w):=continuous_pi (fun j=>continuous_apply j.succ)
  have hmem:∀ w∈polydisc (d+1) 1,Fin.tail w∈polydisc d 1:=fun w hw j=>hw j.succ
  refine ⟨hf.1.comp hTail.continuousOn hmem,?_⟩
  intro w hw j
  cases j using Fin.cases with
  | zero=>
    have he:∀ a:ℂ,Fin.tail (Function.update w 0 a)=Fin.tail w:=by
      intro a
      funext k
      exact Function.update_of_ne (Fin.succ_ne_zero k) _ _
    simp only [he]
    exact differentiableOn_const _
  | succ j=>
    have he:∀ a:ℂ,Fin.tail (Function.update w j.succ a)=Function.update (Fin.tail w) j a:=by
      intro a
      funext k
      by_cases h:k=j
      · subst k; simp [Fin.tail]
      · unfold Fin.tail
        rw [Function.update_of_ne (Fin.succ_inj.not.mpr h),Function.update_of_ne h]
    simp only [he]
    exact hf.2 (Fin.tail w) (hmem w hw) j

theorem hardy_power_integral_tail {d:ℕ} (p:ℝ) (hp:0<p) (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f):
    hardyPowerIntegral (d+1) p (fun w:Fin (d+1)→ℂ=>f (Fin.tail w))=hardyPowerIntegral d p f:=by
  unfold hardyPowerIntegral
  congr 1
  funext R
  let F:(Fin (d+1)→Torus1)→ℝ≥0∞:=fun ξ=>ENNReal.ofReal (‖f (Fin.tail (radialPoint R.val ξ))‖^p)
  have hF:Measurable F:=((radialFunction_continuous _ (tail_analytic f hf) R.val R.2.1.le R.2.2).norm.rpow_const
    (fun _=>Or.inr hp.le)).measurable.ennreal_ofReal
  change (∫⁻ ξ,F ξ ∂torusMeasure (d+1))=_
  unfold torusMeasure
  rw [lintegral_product_split (fun _=>volume) F hF]
  have he:∀ a:Torus1,∀ y:Fin d→Torus1,F (Fin.cons a y)=ENNReal.ofReal (‖f (radialPoint R.val y)‖^p):=by
    intro a y
    unfold F
    congr 3
  simp only [he]
  rw [lintegral_const]
  simp [AddCircle.measure_univ]

def extendZeroNode {d:ℕ} (w:Fin d→ℂ):Fin (d+1)→ℂ:=Fin.cons 0 w

theorem extendZeroNode_mem {d:ℕ} (w:Fin d→ℂ) (hw:w∈polydisc d 1):
    extendZeroNode w∈polydisc (d+1) 1:=cons_mem_polydisc _ (by norm_num) w hw

theorem tail_extendZeroNode {d:ℕ} (w:Fin d→ℂ):Fin.tail (extendZeroNode w)=w:=Fin.tail_cons _ _

theorem extendZeroNode_injective (d:ℕ):Function.Injective (extendZeroNode (d:=d)):=by
  intro a b h
  have he:=congrArg Fin.tail h
  simpa [extendZeroNode] using he

theorem extendZeroNode_weight {d:ℕ} (w:Fin d→ℂ):hardyWeight (extendZeroNode w)=hardyWeight w:=by
  simp [hardyWeight,Fin.prod_univ_succ,extendZeroNode,oneWeight]

/-- Embedding the original nodes by appending one zero coordinate preserves
raw SI, and if it had a Carleson embedding, the original would inherit it. -/
theorem negative_zero_coordinate_transfer {ι:Type u} {d:ℕ} (p:ℝ) (hp:0<p)
    (z:ι→Fin d→ℂ) (hSI:RawSimplyInterpolating p z)
    (hNC:¬AnalyticHardyCarleson p z):
    RawSimplyInterpolating p (fun i=>extendZeroNode (z i))∧¬AnalyticHardyCarleson p (fun i=>extendZeroNode (z i)):=by
  constructor
  · intro b hb
    obtain ⟨f,hf,hinterp⟩:=hSI b hb
    refine ⟨fun w=>f (Fin.tail w),⟨tail_analytic f hf.1,?_⟩,?_⟩
    · rw [hardy_power_integral_tail p hp f hf.1];exact hf.2
    · intro i
      rw [extendZeroNode_weight]; simpa [extendZeroNode] using hinterp i
  · rintro ⟨C,hC,H⟩
    apply hNC
    refine ⟨C,hC,?_⟩
    intro f hf
    have hF:HardyClass p (fun w:Fin (d+1)→ℂ=>f (Fin.tail w)):=⟨tail_analytic f hf.1,by
      rw [hardy_power_integral_tail p hp f hf.1];exact hf.2⟩
    have K:=H _ hF
    rw [hardy_power_integral_tail p hp f hf.1] at K
    simpa only [extendZeroNode_weight,tail_extendZeroNode] using K

/-- The actual negative example property, for a fixed index family. The
external paper is used only as the premise of the transfer theorem below. -/
def ExistsNegativeExample (ι:Type u) (d:ℕ) (p:ℝ):Prop:=
  ∃ z:ι→Fin d→ℂ,(∀ i,z i∈polydisc d 1)∧Function.Injective z∧
    RawSimplyInterpolating p z∧¬AnalyticHardyCarleson p z

theorem negative_example_propagates_dimension {ι:Type u} (p:ℝ) (hp:0<p) {d:ℕ}
    (H:ExistsNegativeExample ι d p):ExistsNegativeExample ι (d+1) p:=by
  obtain ⟨z,hz,hinj,hSI,hNC⟩:=H
  exact ⟨fun i=>extendZeroNode (z i),fun i=>extendZeroNode_mem _ (hz i),
    (extendZeroNode_injective d).comp hinj,negative_zero_coordinate_transfer p hp z hSI hNC⟩

theorem negative_example_all_d_ge_two {ι:Type u} (p:ℝ) (hp:0<p) (d:ℕ) (hd:2≤d)
    (H:ExistsNegativeExample ι 2 p):ExistsNegativeExample ι d p:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero=>exact H
  | succ k ih=>exact negative_example_propagates_dimension p hp ih

/-- Version 3 Remark following Proposition 5.1: the implication from the
external CD bidisc negative construction for 1≤r≤2 to every 0<p≤2, d≥2.
The premise is stated openly and is NOT an axiom or a proved construction. -/
theorem R466_subunit_remark_from_CD {ι:Type u} (p:ℝ) (hp:0<p) (hp2:p≤2) (d:ℕ) (hd:2≤d)
    (hCD:∀ r : ℝ, (1 : ℝ) ≤ r → r ≤ 2 → ExistsNegativeExample ι 2 r):
    ExistsNegativeExample ι d p:=by
  apply negative_example_all_d_ge_two p hp d hd
  by_cases h:p<1
  · obtain ⟨k,hk,hkp1,hkp2⟩:=subunit_integer_choice hp h
    obtain ⟨z,hz,hinj,hSI,hNC⟩:=hCD ((k:ℝ)*p) hkp1 hkp2
    exact ⟨z,hz,hinj,subunit_negative_power_transfer hp k hk z hz hSI hNC⟩
  · exact hCD p (le_of_not_gt h) hp2

end
end R466
