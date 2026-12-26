import R324.GreedyMomentBound
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

lemma greedyApprox_succ (a:Time N→E)(lam:ℝ)(k:ℕ)(hk:k+1≤N):
    greedyApprox a lam ⟨k+1,by omega⟩ =
      if lam<‖a ⟨k+1,by omega⟩-greedyApprox a lam ⟨k,by omega⟩‖ then a ⟨k+1,by omega⟩
      else greedyApprox a lam ⟨k,by omega⟩:=by
  simp only [greedyApprox,greedyIndex,dif_pos hk]
  split_ifs <;> rfl

lemma greedyApprox_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))
    (lam:X→ℝ)(hlam:Measurable lam)(i:Time N):
    Measurable (fun x=>greedyApprox (a x) (lam x) i):=by
  obtain ⟨k,hk⟩:=i
  induction k with
  | zero=>exact ha 0
  | succ k ih=>
    have h:k+1≤N:=by omega
    have hPrev:Measurable (fun x=>greedyApprox (a x) (lam x) ⟨k,by omega⟩):=ih (by omega)
    simp_rw [greedyApprox_succ (hk:=h)]
    exact Measurable.ite (measurableSet_lt hlam ((ha _).sub hPrev).norm) (ha _) hPrev

lemma finiteVariationPower_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(r:ℝ):
    Measurable (fun x=>finiteVariationPower (a x) r):=by
  unfold finiteVariationPower
  let b:Finset (Interval N)→X→ℝ≥0∞:=fun S x=>∑p∈S,ENNReal.ofReal (‖a x p.2-a x p.1‖^r)
  have hb:∀S,Measurable (b S):=fun S=>S.measurable_sum (fun p _=>
    (((ha p.2).sub (ha p.1)).norm.pow_const r).ennreal_ofReal)
  have hm:∀T:Finset (Finset (Interval N)),Measurable (fun x=>T.sup (fun S=>b S x)):=by
    intro T
    induction T using Finset.induction_on with
    | empty=>simpa using (measurable_const:Measurable (fun _:X=>(0:ℝ≥0∞)))
    | @insert S T hS ih=>
      simp_rw [Finset.sup_insert]
      exact (hb S).sup ih
  exact hm _

lemma finiteVariation_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(r:ℝ):
    Measurable (fun x=>finiteVariation (a x) r):=
  (finiteVariationPower_measurable a ha r).pow_const _

lemma finiteVariationPower_ne_top (a:Time N→E)(r:ℝ):finiteVariationPower a r≠⊤:=by
  unfold finiteVariationPower
  apply ne_of_lt
  apply (Finset.sup_lt_iff (by simp : (⊥:ℝ≥0∞)<⊤)).mpr
  intro S hS
  exact ENNReal.sum_lt_top.mpr (fun p _=>ENNReal.ofReal_lt_top)

lemma finiteVariation_ne_top (a:Time N→E){r:ℝ}(hr:0<r):finiteVariation a r≠⊤:=by
  unfold finiteVariation
  exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (finiteVariationPower_ne_top a r)
end
end R324
