import R17.GlobalGridReceiver

namespace R17
open Finset Real Metric Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridLabelMarginal (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (n:I) (x:X d):ℝ:=
  marginals (fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x) u (k+1) n

def gridBadLabelSup (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (q:LatticeIndex d M) (n:I):ℝ:=
  sSup ((gridLabelMarginal s τ z₀ lab Θ ν u k n) '' receiverCube (s k) q)

lemma receiverCube_nonempty {s:ℝ} (hs:0≤s) (q:LatticeIndex d M):
    (receiverCube s q).Nonempty:=⟨gridCenter s q.1,fun i=>by simp;positivity⟩

lemma gridLabelMarginal_bounds (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1) (k:ℕ) (n:I) (x:X d):
    0≤gridLabelMarginal s τ z₀ lab Θ ν u k n x∧gridLabelMarginal s τ z₀ lab Θ ν u k n x≤1:=by
  let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l x
  have hP:∀k,RowStochastic (P k):=fun k=>gridMixedRow_stochastic hτ z₀ lab _ _ _ _
  have hmn:=marginals_nonneg P u hu hP (k+1)
  exact ⟨hmn n,(single_le_sum (fun j _=>hmn j) (Finset.mem_univ n)).trans_eq
    ((marginals_mass P u hP (k+1)).trans hum)⟩

lemma gridBadLabelSup_ge (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M) (n:I)
    {x:X d} (hx:x∈receiverCube (s k) q):
    gridLabelMarginal s τ z₀ lab Θ ν u k n x≤gridBadLabelSup s τ z₀ lab Θ ν u k q n:=by
  unfold gridBadLabelSup
  apply le_csSup
  · refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n y).2
  · exact ⟨x,hx,rfl⟩

lemma grid_active_own_near {s:ℝ} (hs:0<s) (q z:LatticeIndex d M)
    {x:X d} (hx:x∈receiverCube s q) (hz:tensorHat s z.1 x≠0):
    z∈gridNeighborhood 80 q:=by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro i
  have H:=tensorHat_support_coordinate hs hz i
  have Hu:|x i-gridCenter s q.1 i|≤24*s:=hx i
  have H1:|gridCenter s q.1 i-gridCenter s z.1 i|≤25*s:=by
    refine (abs_sub_le _ (x i) _).trans ?_
    rw [abs_sub_comm (gridCenter s q.1 i) (x i)]
    change |x i-gridCenter s z.1 i|<s at H
    linarith only [Hu,H]
  unfold gridCenter at H1
  rw [←mul_sub,abs_mul,abs_of_pos hs] at H1
  have H2:= (mul_le_mul_left hs).mp (show s*|(q.1 i:ℝ)-(z.1 i:ℝ)|≤s*25 by linarith only [H1])
  have H3:|q.1 i-z.1 i|≤(25:ℤ):=by exact_mod_cast H2
  exact H3.trans (by norm_num)

theorem gridBadLabelSup_charge (s:ℕ→ℝ) (hs:∀k,0<s k) {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40)
    (z₀:LatticeIndex d M) (lab:I→X d)
    (a:ℕ→LatticeIndex d M→ℝ) (θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-preferredDirection (a k) (θ k) z‖≤τ/16)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1) (k:ℕ) (q:LatticeIndex d M)
    (hpad:∀x∈receiverCube (s k) q,∀i,|x i|<s k*(M:ℝ)):
    let Θ:=fun l=>preferredDirection (a l) (θ l)
    (∑n∈univ.filter (fun n=>1/4<‖lab n-θ k q‖),gridBadLabelSup s τ z₀ lab Θ ν u k q n)≤
      (Fintype.card I:ℝ)*spatialDefect (a k) (θ k) q/(τ/16)^2:=by
  let Θ:=fun l=>preferredDirection (a l) (θ l)
  let Y:=receiverCube (s k) q
  letI:Nonempty Y:=(receiverCube_nonempty (hs k).le q).to_subtype
  let ζ:=fun (x:Y) n=>gridLabelMarginal s τ z₀ lab Θ ν u k n x
  have hζ:∀x n,0≤ζ x n∧ζ x n≤1:=fun x n=>gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k n x
  have hzero:spatialDefect (a k) (θ k) q≤(τ/16)^2→∀x:Y,∀n,1/4<‖lab n-θ k q‖→ζ x n=0:=by
    intro hE x n hn
    let P:=fun l=>gridMixedRow (s l) τ z₀ lab (Θ l) (ν l) l (x:X d)
    let φ:=fun z=>paddedHat (s k) z₀ z (x:X d)
    have hnear:∀z,φ z≠0→‖Θ k z-θ k q‖≤τ/16:=by
      intro z hz
      have hz':tensorHat (s k) z.1 x≠0:=by
        change paddedHat (s k) z₀ z (x:X d)≠0 at hz
        rwa [paddedHat_eq_interior (hs k) z₀ z (hpad x x.property)] at hz
      have H:=spatialDefect_dominates (a k) (θ k) (grid_active_own_near (hs k) q z x.property hz')
      nlinarith [H.trans hE,norm_nonneg (Θ k z-θ k q)]
    have Hrow:∀j,P k j n=0:=by
      intro j
      unfold P gridMixedRow
      split_ifs
      · exact forcedRow_far_zero hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
      · exact replacementRow_far_zero hτ hτmax lab (Θ k) (ν k) φ (θ k q) hnear (hν k) j n hn
    change rowPush (marginals P u k) (P k) n=0
    exact marginal_far_zero_after_row n Hrow
  have H:=badLabel_sup_charge lab (θ k q) ζ hζ (spatialDefect_nonneg _ _ _) hτ hzero
  refine (le_of_eq ?_).trans H
  apply Finset.sum_congr rfl
  intro n _
  unfold gridBadLabelSup
  congr 1
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,x.property,rfl⟩

end
end R17
