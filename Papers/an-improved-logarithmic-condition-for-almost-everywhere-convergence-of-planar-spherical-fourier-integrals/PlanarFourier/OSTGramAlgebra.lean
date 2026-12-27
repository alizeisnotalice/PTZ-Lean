import PlanarFourier.OSTEnergyWeightSum
import PlanarFourier.OSTFiniteGram
namespace PlanarFourier.OST
open Finset MeasureTheory Complex
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

lemma same_scale_gram_bound {ι:Type*}(A:Finset ι)(s:ι→ℝ)(c:ι→ℝ)(G:ι→ι→ℝ)(K:ℝ)
    (hc:∀ i,0≤c i)(hG:∀ i j,0≤G i j)(hSym:∀ i j,G i j=G j i)
    (hRow:∀ i∈A,∑ j∈A.filter (fun j=>s j=s i),G i j≤K):
    ∑ i∈A,∑ j∈A.filter (fun j=>s j=s i),c i*c j*G i j≤K*(∑ i∈A,(c i)^2):=by
  classical
  have hSwap : (∑ i∈A,∑ j∈A.filter (fun j=>s j=s i),(c j)^2*G i j)=
      ∑ i∈A,∑ j∈A.filter (fun j=>s j=s i),(c i)^2*G i j:=by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro i hi
    apply sum_congr rfl;intro j hj
    by_cases he:s j=s i
    · simp [he,hSym i j]
    · simp [he,Ne.symm he]
  calc
    _≤∑ i∈A,∑ j∈A.filter (fun j=>s j=s i),((c i)^2+(c j)^2)/2*G i j:=by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (c i-c j)]) (hG _ _)
    _=∑ i∈A,∑ j∈A.filter (fun j=>s j=s i),(c i)^2*G i j:=by
      have he (i j:ι):((c i)^2+(c j)^2)/2*G i j=((c i)^2*G i j+(c j)^2*G i j)/2:=by ring
      simp_rw [he,←Finset.sum_div,Finset.sum_add_distrib]
      rw [hSwap]
      ring
    _≤_:=by
      simp_rw [←mul_sum]
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_comm K]
      exact mul_le_mul_of_nonneg_left (hRow i hi) (sq_nonneg _)

lemma gram_partition_by_scale {ι:Type*}(A:Finset ι)(s:ι→ℝ)(d:ι→ι→ℝ)
    (hSym:∀ i j,d i j=d j i):
    (∑ i∈A,∑ j∈A,d i j)=
      (∑ i∈A,∑ j∈A.filter (fun j=>s j=s i),d i j)+
      2*(∑ i∈A,∑ j∈A.filter (fun j=>s j<s i),d i j):=by
  classical
  have he (i:ι) : (∑ j∈A,d i j)=
      (∑ j∈A.filter (fun j=>s j=s i),d i j)+
      (∑ j∈A.filter (fun j=>s j<s i),d i j)+
      (∑ j∈A.filter (fun j=>s i<s j),d i j):=by
    simp_rw [Finset.sum_filter,←Finset.sum_add_distrib]
    apply sum_congr rfl;intro j hj
    rcases lt_trichotomy (s j) (s i) with h|h|h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [h]
    · simp [h,ne_of_gt h,not_lt_of_ge h.le]
  simp_rw [he,sum_add_distrib]
  have hswap : (∑ i∈A,∑ j∈A.filter (fun j=>s i<s j),d i j)=
      ∑ i∈A,∑ j∈A.filter (fun j=>s j<s i),d i j:=by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp_rw [hSym]
  rw [hswap]
  ring

lemma forestCores_sum {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(h:EnergyForest S M c e B)(f:MultiTile ρ→ℝ):
    ∑ P∈forestCores B,f P=(B.map (fun a=>∑ P∈a.core,f P)).sum:=by
  induction B with
  | nil=>simp [forestCores]
  | cons a B ih=>
    have htail : EnergyForest S M c e B:=⟨fun b hb=>h.1 b (List.mem_cons_of_mem _ hb),(List.pairwise_cons.mp h.2).2⟩
    have hd:Disjoint a.core (forestCores B):=by
      apply Finset.disjoint_left.mpr
      intro P hp hq
      obtain ⟨b,hb,hPb⟩:=(mem_forestCores B P).mp hq
      have hrel:Disjoint a.removed b.removed:=((List.pairwise_cons.mp h.2).1 b hb).2.1
      exact Finset.disjoint_left.mp hrel
        ((h.1 a List.mem_cons_self).2.2.1 hp)
        ((h.1 b (List.mem_cons_of_mem _ hb)).2.2.1 hPb)
    change (∑ P∈a.core∪forestCores B,f P)=(∑ P∈a.core,f P)+(B.map (fun a=>∑ P∈a.core,f P)).sum
    rw [sum_union hd,ih htail]

lemma forestCore_energy_upper {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(h:EnergyForest S M c e B)
    (hE:energyBound S M c e)(hc:∀ P,0≤c P)
    {a:ForestStep (MultiTile ρ) TreeTop}(ha:a∈B):
    ∑ P∈a.core,c P≤e^2*a.top.len:=by
  have hdata:=h.1 a ha
  have hs:a.core⊆lTree S a.top:=by
    intro P hP
    exact mem_lTree.mpr ⟨hdata.2.2.2.1 (hdata.2.2.1 hP),hdata.2.2.2.2.2.1 P hP⟩
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _=>hc _)).trans (hE _ hdata.1)

end
end PlanarFourier.OST
