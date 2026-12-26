import R339.CSWZDifferenceRegular
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

lemma energy_diff_square {G:Type*}[AddCommGroup G](B:Finset G):
    Finset.addEnergy B B=∑x∈B-B,(diffRep B x).card^2:=by
  rw [addEnergy_diff_sum]
  let f:=fun p:G×G=>p.1-p.2
  have h:∀p∈B×ˢB,f p∈B-B:=fun p hp=>Finset.mem_sub.mpr ⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show (∑p∈(B×ˢB).filter (fun p=>f p=x),(diffRep B (p.1-p.2)).card)=∑p∈(B×ˢB).filter (fun p=>f p=x),(diffRep B x).card by apply Finset.sum_congr rfl;intro p hp;have H:p.1-p.2=x:=(Finset.mem_filter.mp hp).2;rw [H]]
  rw [Finset.sum_const,show ((B×ˢB).filter fun p=>f p=x).card=(diffRep B x).card from diff_fiber_exact B x,pow_two,nsmul_eq_mul]
  rfl

/-- Large regular difference class with limited growth forces true
symmetric energy. Quantitative exact receiver for Green's
asymmetric BSG iteration. -/
theorem energy_of_regular_growth {G:Type*}[AddCommGroup G](B X:Finset G)(hB:B.Nonempty)(hX:X.Nonempty)
    {c K:ℝ}(hc:0<c)(hK:0<K)(hG:(X.card:ℝ)≤K*(B.card:ℝ))
    (hRep:∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card):
    c^2/K*(B.card:ℝ)^3≤(Finset.addEnergy B B:ℝ):=by
  have hBN:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hXN:0<(X.card:ℝ):=by exact_mod_cast hX.card_pos
  have hSub:X⊆B-B:=by
    intro x hx
    have H:0<(X.card:ℝ)*(diffRep B x).card:=(mul_pos hc (sq_pos_of_pos hBN)).trans_le (hRep x hx)
    have H':0<((diffRep B x).card:ℝ):=pos_of_mul_pos_right H (Nat.cast_nonneg _)
    exact diffRep_mem_diff (Finset.card_pos.mp (by exact_mod_cast H'))
  have hR:∀x∈X,c*(B.card:ℝ)^2/(X.card:ℝ)≤(diffRep B x).card:=by
    intro x hx
    apply (div_le_iff₀ hXN).mpr
    simpa only [mul_comm ((diffRep B x).card:ℝ) (X.card:ℝ)] using hRep x hx
  rw [energy_diff_square,Nat.cast_sum]
  calc
    _≤(X.card:ℝ)*(c*(B.card:ℝ)^2/(X.card:ℝ))^2:=by
      calc
        _=c^2*(B.card:ℝ)^3/K:=by ring
        _≤c^2*(B.card:ℝ)^4/(X.card:ℝ):=by
          rw [div_le_div_iff₀ hK hXN]
          have H:=mul_le_mul_of_nonneg_left hG (show 0≤c^2*(B.card:ℝ)^3 by positivity)
          nlinarith
        _=_:=by field_simp [hXN.ne'];ring
    _=∑x∈X,(c*(B.card:ℝ)^2/(X.card:ℝ))^2:=by simp
    _≤∑x∈X,(((diffRep B x).card^2:ℕ):ℝ):=by
      apply Finset.sum_le_sum
      intro x hx
      push_cast
      exact pow_le_pow_left₀ (by positivity) (hR x hx) _
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _=>Nat.cast_nonneg _

/-- Backward transfer of concentration in a translate through a
regular difference class. Actual pigeonhole over the second summand. -/
theorem regular_backward_translate {G:Type*}[AddCommGroup G](B X H:Finset G)(hB:B.Nonempty)(hX:X.Nonempty)
    {c q:ℝ}(hc:0≤c)(hq:0≤q)(t:G)
    (hRep:∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card)
    (hOverlap:q*(X.card:ℝ)≤((X.filter fun x=>x-t∈H).card:ℝ)):
    ∃u:G,c*q*(B.card:ℝ)≤((B.filter fun x=>x-u∈H).card:ℝ):=by
  let Y:=X.filter fun x=>x-t∈H
  have hXN:0<(X.card:ℝ):=by exact_mod_cast hX.card_pos
  have hBN:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hY:∀y∈Y,c*(B.card:ℝ)^2/(X.card:ℝ)≤(diffRep B y).card:=by
    intro y hy
    apply (div_le_iff₀ hXN).mpr
    simpa only [mul_comm ((diffRep B y).card:ℝ) (X.card:ℝ)] using hRep y (Finset.mem_filter.mp hy).1
  have hCount:c*q*(B.card:ℝ)^2≤(((B×ˢB).filter fun p=>p.1-p.2∈Y).card:ℝ):=by
    rw [diff_subset_sum B Y,Nat.cast_sum]
    calc
      _=(q*(X.card:ℝ))*(c*(B.card:ℝ)^2/(X.card:ℝ)):=by field_simp;ring
      _≤(Y.card:ℝ)*(c*(B.card:ℝ)^2/(X.card:ℝ)):=mul_le_mul_of_nonneg_right hOverlap (by positivity)
      _=∑y∈Y,c*(B.card:ℝ)^2/(X.card:ℝ):=by simp
      _≤_:=Finset.sum_le_sum hY
  let E:=fun x y:G=>x-y∈Y
  have hEdge:((edges B E).card:ℝ)=(((B×ˢB).filter fun p=>p.1-p.2∈Y).card:ℝ):=by
    have H:edges B E=(B×ˢB).filter fun p=>p.1-p.2∈Y:=by ext p;simp [edges,E]
    rw [H]
  rw [←hEdge,edge_sum,Nat.cast_sum] at hCount
  obtain ⟨b,hb,hMax⟩:=Finset.exists_max_image B (fun y=>(neighbors B E y).card) hB
  have hBound:c*q*(B.card:ℝ)^2≤(B.card:ℝ)*(neighbors B E b).card:=
    hCount.trans (show (∑v∈B,((neighbors B E v).card:ℝ))≤(B.card:ℝ)*(neighbors B E b).card by
      calc
        _≤∑v∈B,((neighbors B E b).card:ℝ):=Finset.sum_le_sum fun v hv=>by exact_mod_cast hMax v hv
        _=_:=by simp)
  have hSub:neighbors B E b⊆B.filter (fun x=>x-(t+b)∈H):=by
    intro x hx
    have hN:∀E:G→G→Prop,∀x b, x∈neighbors B E b→x∈B∧E x b:=fun E x b h=>Finset.mem_filter.mp h
    obtain ⟨hxB,hxY⟩:=hN E x b hx
    have hM:(x-b)-t∈H:=(Finset.mem_filter.mp hxY).2
    exact Finset.mem_filter.mpr ⟨hxB,by convert hM using 1;abel⟩
  refine ⟨t+b,?_⟩
  apply le_of_mul_le_mul_right _ hBN
  nlinarith [hBound.trans (mul_le_mul_of_nonneg_left (show ((neighbors B E b).card:ℝ)≤((B.filter fun x=>x-(t+b)∈H).card:ℝ) by exact_mod_cast Finset.card_le_card hSub) hBN.le)]
end
end R339.CSWZ
