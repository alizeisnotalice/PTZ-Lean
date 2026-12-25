import R411.ChanDoubleSample
import R411.ChanCuttingVC
import R411.ChanSampleVertices
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def chanPatternCap (n k N:ℕ) : ℕ := ((n+1)*(2*N+1)^n)^(2*k)

theorem chanPool_simplex_bound {n k N:ℕ} {H:Type} [Fintype H]
    (a:H→DVec n) (A:Finset (Finset H)) (hA:A⊆chanSimplexCrossFamily (k:=k) a)
    (x y:Fin N→H) :
    (A.image (chanPoolPattern x y)).card ≤ chanPatternCap n k N := by
  let L (p:Fin N×Bool) := if p.2 then y p.1 else x p.1
  have hs : A.image (chanPoolPattern x y) ⊆ chanSimplexCrossFamily (k:=k) (a ∘ L) := by
    intro S hS
    obtain ⟨R,hR,rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp (hA hR)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,z,?_⟩
    rw [←hz]
    ext p
    simp [chanSimplexSignCross,chanPoolPattern,L,Function.comp_def]
  have H := (Finset.card_le_card hs).trans (chanSimplexCrossFamily_card (k:=k) (a ∘ L))
  have hC : (∑ j∈Finset.range (n+1), (Fintype.card (Fin N×Bool)).choose j) ≤ (n+1)*(2*N+1)^n := by
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,mul_comm N 2]
    have H := Finset.sum_le_sum (s:=Finset.range (n+1)) (g:=fun _=>(2*N+1)^n) (fun j hj=>
      (Nat.choose_le_pow (2*N) j).trans ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
        (Nat.pow_le_pow_right (by omega : 0<2*N+1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))))
    simpa [nsmul_eq_mul] using H
  exact H.trans (Nat.pow_le_pow_left hC _)

def chanHeavySimplexFamily {n k:ℕ} {H:Type} [Fintype H] (a:H→DVec n) (r:ℝ) :
    Finset (Finset H) :=
  (chanSimplexCrossFamily (k:=k) a).filter (fun S=>(Fintype.card H:ℝ)/r ≤ S.card)

/-- A common unweighted finite sample hits every heavy simplex crossing pattern
and has at most twice the expected vertex count. The proof is actual finite
counting/Markov, on the same sample space as the double-sampling net. -/
theorem chanUniform_net_vertex {d k N m:ℕ} {H:Type} [Fintype H] [Nonempty H]
    (a:H→DVec d) (c:H→ℝ) (C : Set (DVec d)) (r:ℝ) (hr:0<r)
    (hdN:d ≤ N) (hN:4*r ≤ N) (hm:(m:ℝ) ≤ (N:ℝ)/(4*r)) (hmN:m ≤ N)
    (hGrowth:8*chanPatternCap (d+1) k N ≤ 2^m) :
    ∃ x:Fin N→H, (∀ z:Fin k→DVec (d+1),
      (Fintype.card H:ℝ)/r ≤ (chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z).card →
      ∃ i,x i∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) z) ∧
      chanSampleVertexWeight a c C x ≤ 2*((N:ℝ)/(Fintype.card H:ℝ))^d*chanVertexWeight a c C (fun _=>1) := by
  classical
  let af (h:H) := actualChartFrequency (c h) (a h)
  let A := chanHeavySimplexFamily (k:=k) af r
  let Bad:=chanBadFirst N A
  let Good:Finset (Fin N→H):=Finset.univ\Bad
  let K:ℝ := (Fintype.card H:ℝ)^N
  let V:=chanVertexWeight a c C (fun _=>1)
  let E:=((N:ℝ)/(Fintype.card H:ℝ))^d * V
  have hK:0<K := by dsimp[K];positivity
  have hV:0 ≤ V := chanVertexWeight_nonneg _ _ _ _ (fun _=>by norm_num)
  have hE:0 ≤ E := by dsimp[E];positivity
  have hcard:4*Bad.card ≤ Fintype.card (Fin N→H) :=
    chanDoubleSample_net N m (chanPatternCap (d+1) k N) A r hr
      (fun R hR=>(Finset.mem_filter.mp hR).2) hN hm hmN
      (fun x y=>chanPool_simplex_bound af A (Finset.filter_subset _ _) x y) hGrowth
  have hGood:(1/2:ℝ)*K ≤ (Good.card:ℝ) := by
    have hcard' : 4*Bad.card ≤ (Fintype.card H)^N := by simpa using hcard
    have Hc : (4:ℝ)*(Bad.card:ℝ) ≤ K := by
      dsimp [K]
      exact_mod_cast hcard'
    have hsub:Bad.card ≤ (Finset.univ : Finset (Fin N→H)).card := Finset.card_le_card (Finset.subset_univ _)
    rw [show Good=Finset.univ\Bad from rfl,Finset.card_sdiff (Finset.subset_univ Bad),Nat.cast_sub hsub,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    change (1/2:ℝ)*K ≤ _
    linarith
  have hM : (∑ x:Fin N→H,chanSampleVertexWeight a c C x) ≤ K*E := by
    apply (chanSampleVertexWeight_moment a c C).trans_eq
    dsimp[K,E,V]
    rw [div_pow]
    have he:(Fintype.card H:ℝ)^N=(Fintype.card H:ℝ)^(N-d)*(Fintype.card H:ℝ)^d := by
      rw [←pow_add,Nat.sub_add_cancel hdN]
    rw [he]
    field_simp [(show (Fintype.card H:ℝ)≠0 by positivity)]
    ring
  have hExists : ∃ x∈Good,chanSampleVertexWeight a c C x ≤ 2*E := by
    by_cases hEx : ∃ x∈Good,chanSampleVertexWeight a c C x ≤ 2*E
    · exact hEx
    exfalso
    have hFail : ∀ i ∈ Good, 2*E < chanSampleVertexWeight a c C i := fun i hi => lt_of_not_ge (fun he => hEx ⟨i,hi,he⟩)
    have hGne:Good.Nonempty := Finset.card_pos.mp (by
      have H':0<(Good.card:ℝ) := lt_of_lt_of_le (by positivity : 0<(1/2:ℝ)*K) hGood;exact_mod_cast H')
    have Hlt : (Good.card:ℝ)*(2*E)<∑ x∈Good,chanSampleVertexWeight a c C x := by
      rw [←nsmul_eq_mul,←Finset.sum_const]
      exact Finset.sum_lt_sum_of_nonempty hGne hFail
    have Hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Good)
      (fun x _ _=>chanSampleVertexWeight_nonneg a c C x)
    have hle := mul_le_mul_of_nonneg_right hGood (show 0 ≤ 2*E by positivity)
    nlinarith only [Hlt,Hle.trans hM,hle]
  obtain ⟨x,hx,hxV⟩ := hExists
  refine ⟨x,?_,by simpa [E,V,mul_assoc] using hxV⟩
  intro z hz
  let R := chanSimplexSignCross af z
  have hR:R∈A := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,rfl⟩,hz⟩
  by_cases he : ∃ i,x i∈R
  · exact he
  exfalso
  have hMiss : chanMisses R x := fun i hi => he ⟨i,hi⟩
  have hxB:x∈Bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,R,hR,hMiss⟩
  exact (Finset.mem_sdiff.mp hx).2 hxB
end
end R411
