import R339.CSWZStickyLocalAverage
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def localScalePairs (j:ℕ)(η:ℝ):Finset (ℕ×ℕ):=
  (Finset.range (j+1)×ˢFinset.range (j+1)).filter fun pq=> pq.2 ≤ pq.1∧dyScale pq.1/dyScale pq.2 ≤ (dyScale j)^η

def stickyLocalBad {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(j:ℕ)(σ η:ℝ):Finset (Param (k+m)):=
  (localScalePairs j η).biUnion fun pq=> highFiberSet P θ (dyScale pq.1) (dyScale pq.2)
    (stickyLocalC m*(dyScale pq.2/dyScale pq.1)^σ)

lemma localScalePairs_mem {j:ℕ}{η:ℝ}{pq:ℕ×ℕ}:
    pq∈localScalePairs j η↔pq.1 ≤ j∧pq.2 ≤ j∧pq.2 ≤ pq.1∧dyScale pq.1/dyScale pq.2 ≤ (dyScale j)^η:=by
  unfold localScalePairs
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range,Nat.lt_succ_iff]
  tauto
lemma localScalePairs_card (j:ℕ)(η:ℝ):(localScalePairs j η).card ≤ (j+1)^2:=by
  unfold localScalePairs
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product,pow_two])

lemma finiteMass_biUnion_le {I X:Type*}(F:Finset I)(P:Finset X)(μ:X → ℝ)(hμ:∀p∈P,0 ≤ μ p)(Q:I → Finset X)(hQ:∀i∈F,Q i⊆P):
    finiteMass (F.biUnion Q) μ ≤ ∑i∈F,finiteMass (Q i) μ:=by
  have hSub:F.biUnion Q⊆P:=by intro p hp;obtain ⟨i,hi,hp⟩:=Finset.mem_biUnion.mp hp;exact hQ i hi hp
  rw [finiteMass_indicator P _ μ hSub]
  have hEq:(∑i∈F,finiteMass (Q i) μ)=∑p∈P,∑i∈F,(if p∈Q i then (1:ℝ) else 0)*μ p:=by
    calc
      _=∑i∈F,∑p∈P,(if p∈Q i then (1:ℝ) else 0)*μ p:=Finset.sum_congr rfl fun i hi=> finiteMass_indicator P _ μ (hQ i hi)
      _=_:=Finset.sum_comm
  rw [hEq]
  apply Finset.sum_le_sum
  intro p hp
  by_cases h:p∈F.biUnion Q
  · rw [if_pos h,one_mul]
    obtain ⟨i,hi,hpi⟩:=Finset.mem_biUnion.mp h
    have H:((if p∈Q i then (1:ℝ) else 0)*μ p) ≤ ∑j∈F,(if p∈Q j then (1:ℝ) else 0)*μ p:=
      Finset.single_le_sum (f:=fun j=> (if p∈Q j then (1:ℝ) else 0)*μ p) (fun j hj=> mul_nonneg (by split <;> norm_num) (hμ p hp)) hi
    simpa [hpi] using H
  · rw [if_neg h,zero_mul]
    exact Finset.sum_nonneg fun i hi=> mul_nonneg (by split  <;>  norm_num) (hμ p hp)

lemma dyScale_quadratic_decay {ε:ℝ}(hε:0 < ε):
    Tendsto (fun j:ℕ=> ((j:ℝ)+1)^2*(dyScale j)^ε) atTop (𝓝 0):=by
  have hLog:=Real.log_pos (by norm_num:1 < (2:ℝ))
  have h0:0 < ε*Real.log 2:=mul_pos hε hLog
  have h2:Tendsto (fun j:ℕ=> (j:ℝ)^2*Real.exp (-(ε*Real.log 2)*(j:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_two] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (ε*Real.log 2) h0).comp tendsto_natCast_atTop_atTop
  have h1:Tendsto (fun j:ℕ=> (j:ℝ)*Real.exp (-(ε*Real.log 2)*(j:ℝ))) atTop (𝓝 0):=by
    simpa only [Function.comp_def,Real.rpow_one] using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ε*Real.log 2) h0).comp tendsto_natCast_atTop_atTop
  have h3:=dyScale_pos_power_zero hε
  have H:=(h2.add (h1.const_mul 2)).add h3
  convert H using 1
  · funext j
    dsimp
    simp_rw [dyScale_pow_exp]
    ring
  · norm_num

/-- Actual local high multiplicity sets globally small on average
from an inductive global estimate; all scale unions and dimension
constants are summed, then absorbed by true asymptotic decay. -/
theorem sticky_local_bad_eventually {k m:ℕ}{s t σ e η b a:ℝ}(ht:0 ≤ t)(hσ:0 ≤ σ)(hσm:σ ≤ m)
    (he:0 < e)(hη:0 < η)(hb:0 ≤ b)(ha:0 < a)(h:a < η*e-b)
    (J0:ℕ)(H:∀j ≥ J0,StickyAverageAt k m j s t σ e):
    ∃J:ℕ,∀j ≥ J,∀(P:Finset (Param (k+m)))(μ:Param (k+m) → ℝ),
      (∀x∈P,x∈unitCube (k+m)) → FiniteStickyRegular P μ (dyScale j) t ((dyScale j)^(-b)) → 
    ∀{I:Type}(center:I → Param (k*m))(cells:I → Set (Param (k*m)))(F:Finset I)(ν:I → ℝ),
      F.Nonempty → (∀i∈F,0 ≤ ν i) → (∑i∈F,ν i=1) → 
      (∀i∈F,∀i',|center i i'| ≤ 1) → (∀i∈F,(cells i).Nonempty) → 
      (∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j) → 
      WeightedIndexedLiteralSpread j cells F ν s ((dyScale j)^(-b)) → 
      (∑i∈F,ν i*finiteMass (stickyLocalBad P (center i) j σ η) μ) ≤ (dyScale j)^a:=by
  obtain ⟨J1,H1⟩:=sticky_local_pair_eventually ht hσ hσm he hη hb (by linarith) J0 H
  let K:=stickyWindowK m
  have hTail:∀ᶠ j:ℕ in atTop,K^t*(((j:ℝ)+1)^2*(dyScale j)^(η*e-b-a)) < 1:=
    ((dyScale_quadratic_decay (by linarith:0 < η*e-b-a)).const_mul (K^t)).eventually (gt_mem_nhds (by simp:K^t*0 < 1))
  obtain ⟨J2,H2⟩:=eventually_atTop.mp hTail
  refine ⟨max J1 J2,?_⟩
  intro j hj P μ hBox hReg I center cells F ν hF hν hMass hCenter hCells hCell hSpread
  let δ:=dyScale j
  let U:=localScalePairs j η
  let Q:=fun (i:I)(pq:ℕ×ℕ)=> highFiberSet P (center i) (dyScale pq.1) (dyScale pq.2) (stickyLocalC m*(dyScale pq.2/dyScale pq.1)^σ)
  have hBound:∀pq∈U,∑i∈F,ν i*finiteMass (Q i pq) μ ≤ K^t*δ^(η*e-b):=by
    intro pq hpq
    obtain ⟨hp,hq,hqp,hRatio⟩:=localScalePairs_mem.mp hpq
    exact H1 j (by omega:J1 ≤ j) pq.1 pq.2 hqp hp hRatio P μ hBox hReg center cells F ν hF hν hMass hCenter hCells hCell hSpread
  have hSum:(∑i∈F,ν i*finiteMass (stickyLocalBad P (center i) j σ η) μ) ≤ (U.card:ℝ)*(K^t*δ^(η*e-b)):=by
    calc
      _ ≤ ∑i∈F,ν i*(∑pq∈U,finiteMass (Q i pq) μ):=by
        apply Finset.sum_le_sum
        intro i hi
        have HB:=finiteMass_biUnion_le U P μ hReg.1 (Q i) (fun pq hpq p hp=>(highFiberSet_mem.mp hp).1)
        have hDE:(fun x y:Param (k+m)=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param (k+m))) := Subsingleton.elim _ _
        rw [hDE] at HB
        change ν i*finiteMass (U.biUnion (Q i)) μ≤_
        exact mul_le_mul_of_nonneg_left HB (hν i hi)
      _=∑pq∈U,∑i∈F,ν i*finiteMass (Q i pq) μ:=by simp_rw [Finset.mul_sum];exact Finset.sum_comm
      _ ≤ ∑_pq∈U,K^t*δ^(η*e-b):=Finset.sum_le_sum hBound
      _=_:=by simp
  have hCard:(U.card:ℝ) ≤ ((j:ℝ)+1)^2:=by exact_mod_cast localScalePairs_card j η
  calc
    _ ≤ ((j:ℝ)+1)^2*(K^t*δ^(η*e-b)):=hSum.trans (mul_le_mul_of_nonneg_right hCard (mul_nonneg (Real.rpow_nonneg (by unfold K stickyWindowK stickyWindowL;positivity) _) (Real.rpow_nonneg (dyScale_pos j).le _)))
    _=(K^t*(((j:ℝ)+1)^2*δ^(η*e-b-a)))*δ^a:=by
      have hE:δ^(η*e-b-a)*δ^a=δ^(η*e-b):=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring
      rw [←hE]
      ring
    _ ≤ _:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (H2 j (by omega:J2 ≤ j)).le (Real.rpow_nonneg (dyScale_pos j).le _)

end
end R339.CSWZ
