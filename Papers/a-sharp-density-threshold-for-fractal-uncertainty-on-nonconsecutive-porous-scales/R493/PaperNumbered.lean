import R493.PaperSurvival
namespace R493
open Set Metric MeasureTheory Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- Literal all-cell sentence of Lemma 3.1; constants independent of S,f.
The chain has arbitrary separated offsets and actual exponential cost. -/
theorem paper_weighted_all_cells (d : ℕ) (hd : 1≤d) (ν r : ℝ)
    (hν : 0<ν) (hν':ν<1/4) (hr:0<r) :
    ∃ C Cs δ : ℝ,0<C ∧ 1≤Cs ∧ 0<δ ∧ δ<1/16 ∧
      ∀ J : ℕ,0 < J → chainRadius (1+Real.sqrt d) (1+δ/2) J≤r →
      ∃ m : ℕ,0 < m ∧
      ∀ (F S : Set (DVec d)) (u : ℕ→ℕ),m≤u 0 →
      (∀ j,j+1<J→u j+m≤u (j+1)) →
      (∀ j<J,LinePorous S ν ((2:ℝ)^(u j))) →
      ∀ f : ActualL2 d,FreqSupport f S →
      ∀ z : LatticeIndex d→DVec d,(∀ k,Metric.ball (z k) r⊆latticeCell k) →
      let E := actualChainCost (1+Real.sqrt d) (1+δ/2) u J
      weightedMass F 1 f/(4*Cs^2*(Real.exp (C*E))^2)≤
        ∫ x in holeUnion univ z r,weightedDensity F 1 f x := by
  obtain ⟨C,Cs,δ,hC,hCs,hδ,hδ',H⟩:=exact_weighted_partial d hd ν r hν hν' hr
  refine ⟨C,Cs,δ,hC,hCs,hδ,hδ',?_⟩
  have hCs' : 0<Cs:=by linarith
  intro J hJ hrJ
  let ε:=1/(2*Cs)
  have he:0<ε:=by dsimp [ε];positivity
  have he':ε<1:=by dsimp [ε];apply (div_lt_iff₀ (by positivity)).mpr;linarith
  obtain ⟨m,hm,h⟩:=H J hJ hrJ ε he he'
  refine ⟨m,hm,?_⟩
  intro F S u hu hsep hP f hf z hz
  have hp:=(h F S u hu hsep hP f hf univ z (fun k _=>hz k)).1
  have hCell:(cellUnion (d:=d) univ)=univ:=by simpa [cellUnion] using (latticeCell_cover (d:=d))
  dsimp only at hp
  rw [hCell,setIntegral_univ] at hp
  change Real.sqrt (weightedMass F 1 f)≤_ at hp
  let P:=Real.exp (C*actualChainCost (1+Real.sqrt d) (1+δ/2) u J)
  let V:=∫ x in holeUnion univ z r,weightedDensity F 1 f x
  exact massSquare_all V (weightedMass F 1 f) Cs P
    (setIntegral_nonneg (holeUnion_measurable univ z r) (fun x _=>weightedDensity_nonneg F (by norm_num) f x))
    (weightedMass_nonneg F (by norm_num) f) hCs' (Real.exp_pos _) hp

lemma paper_first_positive_radius (r0 lam r : ℝ) (hr0:0<r0) (hlam:1<lam) (hr:0<r) :
    ∃ J : ℕ,0<J ∧ chainRadius r0 lam J≤r ∧
      ∀ k : ℕ, 0 < k → k < J → r < chainRadius r0 lam k := by
  have h:=chainRadius_exists r0 lam r hr0 hlam hr
  refine ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,?_⟩
  intro k hk hkJ
  exact lt_of_not_ge (fun hle=>not_le_of_gt hkJ (Nat.find_min' h ⟨hk,hle⟩))

lemma positive_nat_ceiling (N L : ℕ) (hN:0<N) (hL:0<L) :
    ⌈(N:ℝ)/(L:ℝ)⌉₊ = (N-1)/L+1 := by
  let q:ℕ := (N-1)/L
  have hlow: q*L≤N-1:=Nat.div_mul_le_self _ _
  have hhigh: N-1<(q+1)*L := by
    apply (Nat.div_lt_iff_lt_mul hL).mp
    change q<q+1
    omega
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hlowr:(q:ℝ)*(L:ℝ)<N:=by exact_mod_cast (show q*L<N by omega)
  have hhighr:(N:ℝ)≤((q+1:ℕ):ℝ)*L:=by exact_mod_cast (show N≤(q+1)*L by omega)
  have H:=Nat.ceil_le.mpr ((div_le_iff₀ hLr).mpr hhighr)
  apply le_antisymm H
  by_contra! hlt
  have hle:⌈(N:ℝ)/L⌉₊ ≤ q:=by omega
  have hle' : ((⌈(N:ℝ)/L⌉₊:ℕ):ℝ) ≤ q := by exact_mod_cast hle
  have hh := (Nat.le_ceil ((N:ℝ)/L)).trans hle'
  exact (not_lt_of_ge hh) ((lt_div_iff₀ hLr).mpr hlowr)

/-- Literal real-valued version of the finite-window counting statement. -/
theorem paper_window_count (A B : Finset ℕ) (N K L : ℕ)
    (hN : 0<N) (hL:0<L) (hA:A⊆Finset.range N) (hB:B⊆Finset.range N):
    (A.card:ℝ)+(B.card:ℝ)-N-K*(⌈(N:ℝ)/L⌉₊:ℕ)≤(enoughInWindow A B K L).card := by
  have H:= finiteWindow_count A B N K L hN hL hA hB
  rw [←positive_nat_ceiling N L hN hL] at H
  have H':(A.card:ℝ)+B.card≤N+K*(⌈(N:ℝ)/L⌉₊:ℕ)+(enoughInWindow A B K L).card:=by exact_mod_cast H
  linarith

end
end R493
