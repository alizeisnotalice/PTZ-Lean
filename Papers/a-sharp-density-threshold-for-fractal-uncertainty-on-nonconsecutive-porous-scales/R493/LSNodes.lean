import Mathlib
open Set MeasureTheory
open scoped BigOperators
open scoped ENNReal
noncomputable section
namespace R493.LS
set_option maxHeartbeats 1200000

/-- Greedy packing by deleted intervals. No regularity assumption on the set. -/
theorem separated_finset (S : Set ℝ) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (hS : (2*h)*n < volume.real S) :
    ∃ F : Finset ℝ, F.card=n ∧ (∀ x∈F,x∈S) ∧
      ∀ x∈F, ∀ y∈F, x≠y → h≤|x-y| := by
  classical
  induction n with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    have hn : (2*h)*(n:ℝ) < volume.real S := lt_of_le_of_lt (by push_cast; nlinarith) hS
    obtain ⟨F,hF,hsub,hsep⟩ := ih hn
    let U := ⋃ x ∈ F, Ioo (x-h) (x+h)
    have hUf : volume U ≠ ⊤ := by
      apply ne_of_lt
      apply (measure_biUnion_finset_le F _).trans_lt
      exact ENNReal.sum_lt_top.mpr fun _ _ => lt_top_iff_ne_top.mpr (Real.volume_Ioo.trans_ne ENNReal.ofReal_ne_top)
    have hU : volume.real U ≤ (2*h)*n := by
      apply (measureReal_biUnion_finset_le F _).trans
      simp_rw [Real.volume_real_Ioo,show ∀ x:ℝ, x+h-(x-h)=2*h from fun _=>by ring,
        max_eq_left (by positivity : 0≤2*h),Finset.sum_const, nsmul_eq_mul, hF]
      ring_nf
      rfl
    have hns : ¬ S ⊆ U := fun hs => not_lt_of_ge ((measureReal_mono hs hUf).trans hU) hn
    obtain ⟨x,hx,hxU⟩ := Set.not_subset.mp hns
    have hf (y:ℝ) (hy:y∈F) : h≤|x-y| := by
      apply le_of_not_gt
      intro hc
      apply hxU
      exact mem_iUnion₂.mpr ⟨y,hy,by
        have ht := abs_lt.mp hc
        exact ⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
    have hxF : x∉F := fun hx' => by have := hf x hx'; simp at this; linarith
    refine ⟨insert x F,by simp [Finset.card_insert_of_notMem hxF,hF],?_,?_⟩
    · intro z hz; rcases Finset.mem_insert.mp hz with rfl|hz; exact hx; exact hsub z hz
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hu'|hu'
      · subst u
        rcases Finset.mem_insert.mp hv with hv'|hv'
        · exact (huv hv'.symm).elim
        · exact hf v hv'
      · rcases Finset.mem_insert.mp hv with hv'|hv'
        · subst v
          rw [abs_sub_comm]; exact hf u hu'
        · exact hsep u hu' v hv' huv

/-- Sort the packing; consecutive gaps yield integer-multiple distance. -/
theorem index_gap {n:ℕ} {u:Fin n→ℝ} {h:ℝ} (hmon:StrictMono u)
    (hsep:∀ i j, i≠j→h≤|u i-u j|) :
    ∀ i j : Fin n, h*|(j.val:ℝ)-(i.val:ℝ)| ≤ |u j-u i| := by
  have forward : ∀ i j:Fin n, i≤j→h*((j.val:ℝ)-(i.val:ℝ))≤u j-u i := by
    intro i j hij
    generalize hj : j.val = J at *
    induction J using Nat.strong_induction_on generalizing j with
    | h J ih =>
      by_cases he : i=j
      · subst j; rw [←hj]; simp
      · have hh' : i.val<j.val := lt_of_le_of_ne hij (fun e=>he (Fin.ext e))
        let p : Fin n := ⟨J-1,by omega⟩
        have hpj : p<j := by change J-1<j.val; omega
        have hip : i≤p := by change i.val≤J-1; omega
        have hprev := ih (J-1) (by omega) p hip rfl
        have hgap := hsep j p (ne_of_gt hpj)
        rw [abs_of_pos (sub_pos.mpr (hmon hpj))] at hgap
        have hp : (p.val:ℝ)+1=(j.val:ℝ) := by
          exact_mod_cast (show p.val+1=j.val by change J-1+1=j.val; omega)
        change (↑(J-1):ℝ)+1=(j.val:ℝ) at hp
        calc
          _ = h*((J-1:ℕ):ℝ) - h*(i.val:ℝ)+h := by
            have hp' : (J:ℝ) = ((J-1:ℕ):ℝ)+1 := by
              exact_mod_cast (show J=(J-1)+1 by omega)
            conv_lhs => rw [hp']
            ring
          _ ≤ u j-u i := by linarith [hprev,hgap]
  intro i j
  by_cases hij : i ≤ j
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (show i.val ≤ j.val from hij))),abs_of_nonneg (sub_nonneg.mpr (hmon.monotone hij))]
    exact forward i j hij
  · have hji : j ≤ i := le_of_lt (lt_of_not_ge hij)
    rw [abs_sub_comm (j.val:ℝ) (i.val:ℝ),abs_sub_comm (u j) (u i)]
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (show j.val ≤ i.val from hji))),abs_of_nonneg (sub_nonneg.mpr (hmon.monotone hji))]
    exact forward j i hji

theorem separated_nodes (S : Set ℝ) (h : ℝ) (hh : 0 < h) (n : ℕ)
    (hS : (2*h)*n < volume.real S) :
    ∃ u : Fin n→ℝ, StrictMono u ∧ (∀ i,u i∈S) ∧
      (∀ i j : Fin n, h*|(j.val:ℝ)-(i.val:ℝ)| ≤ |u j-u i|) := by
  obtain ⟨F,hF,hsub,hsep⟩ := separated_finset S h hh n hS
  let u := F.orderEmbOfFin hF
  have hu : ∀ i, u i∈F := Finset.orderEmbOfFin_mem F hF
  exact ⟨u,u.strictMono,fun i=>hsub _ (hu i),index_gap u.strictMono
    (fun i j hij=>hsep _ (hu i) _ (hu j) (fun h=>hij (u.injective h)))⟩
end R493.LS
