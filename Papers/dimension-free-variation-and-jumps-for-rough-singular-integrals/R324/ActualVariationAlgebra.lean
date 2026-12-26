import R324.ActualAdaptiveMoment
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteVariationPower_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictMono e)(q:ℝ):
    finiteVariationPower (fun i=>a (e i)) q≤finiteVariationPower a q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hJ:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:Function.Injective g:=by
    intro p t hpq
    exact Prod.ext (he.injective (congrArg Prod.fst hpq)) (he.injective (congrArg Prod.snd hpq))
  let T:=S.image g
  have hT:DisjointFamily T:=by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1 u hu)
    · intro p hp t ht hpt
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨t',ht',rfl⟩:=Finset.mem_image.mp ht
      have hn:p'≠t':=fun h=>hpt (congrArg g h)
      rcases hJ.2 p' hp' t' ht' hn with h|h
      · exact Or.inl (he.monotone h)
      · exact Or.inr (he.monotone h)
  have h:=finiteVariationPower_ge (a:=a) (r:=q) hT
  rw [Finset.sum_image hg.injOn] at h
  exact h

lemma finiteVariationPower_reverse_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictAnti e)(q:ℝ):
    finiteVariationPower (fun i=>a (e i)) q≤finiteVariationPower a q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hJ:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.2,e p.1)
  have hg:Function.Injective g:=by
    intro p t hpq
    exact Prod.ext (he.injective (congrArg Prod.snd hpq)) (he.injective (congrArg Prod.fst hpq))
  let T:=S.image g
  have hT:DisjointFamily T:=by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1 u hu)
    · intro p hp t ht hpt
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨t',ht',rfl⟩:=Finset.mem_image.mp ht
      have hn:p'≠t':=fun h=>hpt (congrArg g h)
      rcases hJ.2 p' hp' t' ht' hn with h|h
      · exact Or.inr (he.antitone h)
      · exact Or.inl (he.antitone h)
  have h:=finiteVariationPower_ge (a:=a) (r:=q) hT
  rw [Finset.sum_image hg.injOn] at h
  change (∑p∈S,ENNReal.ofReal (‖a (e p.2)-a (e p.1)‖^q))≤finiteVariationPower a q
  have heq:∀p∈S,ENNReal.ofReal (‖a (g p).2-a (g p).1‖^q)=ENNReal.ofReal (‖a (e p.2)-a (e p.1)‖^q):=by intro p hp;change ENNReal.ofReal (‖a (e p.1)-a (e p.2)‖^q)=_;rw [norm_sub_rev]
  rw [Finset.sum_congr rfl heq] at h
  exact h

lemma finiteVariationPower_reverse_eq (a:Time N→E)(q:ℝ):
    finiteVariationPower (fun i=>a i.rev) q=finiteVariationPower a q:=by
  have he:StrictAnti (Fin.rev:Time N→Time N):=fun i j hij=>Fin.rev_lt_rev.mpr hij
  apply le_antisymm (finiteVariationPower_reverse_subsequence a Fin.rev he q)
  have h:=finiteVariationPower_reverse_subsequence (fun i=>a i.rev) Fin.rev he q
  simpa only [Fin.rev_rev] using h

lemma finiteVariationPower_norm_le {F:Type*}[NormedAddCommGroup F](a:Time N→E)(b:Time N→F)
    {q:ℝ}(hq:0≤q)(h:∀i j,‖a j-a i‖≤‖b j-b i‖):
    finiteVariationPower a q≤finiteVariationPower b q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  exact (Finset.sum_le_sum (fun p hp=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (h p.1 p.2) hq))).trans
    (finiteVariationPower_ge (a:=b) (r:=q) (Finset.mem_filter.mp hS).2)

lemma finiteVariationPower_triangle_gate {F G:Type*}[NormedAddCommGroup F][NormedAddCommGroup G]
    (a:Time N→E)(b:Time N→F)(c:Time N→G){q:ℝ}(hq:0≤q)
    (h:∀i j,‖a j-a i‖≤‖b j-b i‖+‖c j-c i‖):
    finiteVariationPower a q≤ENNReal.ofReal ((2:ℝ)^q)*(finiteVariationPower b q+finiteVariationPower c q):=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hD:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  calc
    _≤∑p∈S,ENNReal.ofReal ((2:ℝ)^q)*(ENNReal.ofReal (‖b p.2-b p.1‖^q)+ENNReal.ofReal (‖c p.2-c p.1‖^q)):=by
      apply Finset.sum_le_sum
      intro p hp
      let u:=‖b p.2-b p.1‖
      let v:=‖c p.2-c p.1‖
      have hB:‖a p.2-a p.1‖≤2*max u v:=(h _ _).trans (by linarith [le_max_left u v,le_max_right u v])
      refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hB hq)).trans ?_
      rw [Real.mul_rpow (by norm_num) (le_trans (norm_nonneg _) (le_max_left u v)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      apply mul_le_mul_left'
      rcases le_total u v with huv|hvu
      · rw [max_eq_right huv]; exact le_add_self
      · rw [max_eq_left hvu]; exact le_self_add
    _=_+_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _≤_:=add_le_add (mul_le_mul_left' (finiteVariationPower_ge (a:=b) (r:=q) hD) _)
      (mul_le_mul_left' (finiteVariationPower_ge (a:=c) (r:=q) hD) _) |>.trans_eq (by rw [mul_add];rfl)

lemma finiteVariationSquared_triangle_gate {F G:Type*}[NormedAddCommGroup F][NormedAddCommGroup G]
    (a:Time N→E)(b:Time N→F)(c:Time N→G){q:ℝ}(hq:2≤q)
    (h:∀i j,‖a j-a i‖≤‖b j-b i‖+‖c j-c i‖):
    (finiteVariationPower a q)^(2/q)≤4*((finiteVariationPower b q)^(2/q)+(finiteVariationPower c q)^(2/q)):=by
  have hs:0≤2/q:=by positivity
  have hs1:2/q≤1:=(div_le_one (show 0<q by linarith)).2 hq
  have hR:=ENNReal.rpow_le_rpow (finiteVariationPower_triangle_gate a b c (show 0≤q by linarith) h) hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hs,
    ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show q*(2/q)=2 by field_simp,Real.rpow_two] at hR
  norm_num at hR
  exact hR.trans (mul_le_mul_left' (ENNReal.rpow_add_le_add_rpow _ _ hs hs1) _)
end
end R324
