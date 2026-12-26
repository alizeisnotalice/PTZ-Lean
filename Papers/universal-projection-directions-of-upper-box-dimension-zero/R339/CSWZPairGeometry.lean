import R339.CSWZBSGUnitLocalization
import R339.CSWZPairBudgets
import R339.CSWZProjectionBranchSum
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma translated_subset {G:Type*}[AddCommGroup G][DecidableEq G]{P Q:Finset G}(h:P⊆Q)(t:G):
    t+ᵥP⊆t+ᵥQ := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
  exact Finset.mem_vadd_finset.mpr ⟨y,h hy,rfl⟩

lemma untranslate_subset {G:Type*}[AddCommGroup G][DecidableEq G]{P Q:Finset G}{t:G}(h:P⊆t+ᵥQ):
    (-t)+ᵥP⊆Q := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_vadd_finset.mp (h hy)
  simpa [←add_vadd] using hz

lemma translate_untranslate {G:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(t:G):
    t+ᵥ((-t)+ᵥP)=P := by simp [←add_vadd]

lemma log_sum_cover {G:Type*}[AddCommGroup G][DecidableEq G]{P H X H0:Finset G}{t:G}
    (hP:P.Nonempty)(hH:H.Nonempty)(hX:X.Nonempty)(hH0:H0.Nonempty)
    (hPC:P⊆X+H0)(hHC:H⊆t+ᵥH0):
    Real.log (P+H).card ≤ Real.log X.card+Real.log (H0+H0).card := by
  have hSub:P+H⊆(X+H0)+(t+ᵥH0) := add_subset_add hPC hHC
  have hCard: (P+H).card ≤ (X+H0+H0).card := (Finset.card_le_card hSub).trans_eq (translated_sum_card_left (X+H0) H0 t)
  rw [add_assoc] at hCard
  have hMax:(P+H).card ≤ X.card*(H0+H0).card := hCard.trans Finset.card_add_le
  have h := Real.log_le_log (by exact_mod_cast (hP.add hH).card_pos : 0 < ((P+H).card:ℝ)) (by exact_mod_cast hMax :
    ((P+H).card:ℝ) ≤ (X.card:ℝ)*(H0+H0).card)
  rwa [Real.log_mul (by exact_mod_cast hX.card_pos.ne') (by exact_mod_cast (hH0.add hH0).card_pos.ne')] at h

lemma log_sum_both_translated {G:Type*}[AddCommGroup G][DecidableEq G]{P H H0:Finset G}{s t:G}
    (hP:P.Nonempty)(hH:H.Nonempty)(hPC:P⊆s+ᵥH0)(hHC:H⊆t+ᵥH0):
    Real.log (P+H).card ≤ Real.log (H0+H0).card := 
  Real.log_le_log (by exact_mod_cast (hP.add hH).card_pos) (by exact_mod_cast translated_sum_card_mono hPC hHC)

/-- Full deterministic geometry receiver. Hypotheses are
actual retained sets and exact pair count inequalities, not
an assumed inverse or geometric conclusion. The output is
a genuinely centered, translated subset of B and literal
hyperplane intersections at every low-branch scale of A. -/
theorem actual_pair_geometry {d L n:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)
    (b:OrthonormalBasis (Fin d) ℝ E)(hL:4 ≤ L)(hn:0 < n)
    (γ ζ:ℝ)(hγ:0 < γ)(hζ:0 < ζ)(hγζ:γ ≤ ζ/2)
    (hc:pairBlockCost d L ≤ γ*blockLog L)
    (A B H0 X H:Finset (Param d))(hA:A.Nonempty)(hB:B.Nonempty)(hH0:H0.Nonempty)(hX:X.Nonempty)
    (hAg:GridPoints (baseScale L n) A)(hBg:GridPoints (baseScale L n) B)(hHg:GridPoints (baseScale L n) H)
    (hAHalf:∀x∈A,∀i,0 ≤ x i∧x i < 1)(hBCent:∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)
    (hHHalf:∀x∈H,∀i,0 ≤ x i∧x i < 1)
    (tH:Param d)(hHC:H⊆tH+ᵥH0)
    (r S:ℕ→ℕ)(hH:rankTreeData b L n H r S)
    (hHigh:∀i < n,((r i:ℝ)-γ)*blockLog L ≤ Real.log (S i))
    (hA0:(A∩(X+H0)).Nonempty)(hB0:(B∩H0).Nonempty)
    (hAL:Real.log A.card-Real.log (A∩(X+H0)).card ≤ γ*(n:ℝ)*blockLog L)
    (hBL:Real.log B.card-Real.log (B∩H0).card ≤ γ*(n:ℝ)*blockLog L)
    (hHL:Real.log H0.card-Real.log H.card ≤ 2*γ*(n:ℝ)*blockLog L)
    (hD:Real.log (H0+H0).card-Real.log H0.card ≤ γ*(n:ℝ)*blockLog L)
    (hP:Real.log H0.card+Real.log X.card-Real.log A.card ≤ γ*(n:ℝ)*blockLog L):
    ∃A'⊆A,∃B'⊆B,∃t:Param d,A'.Nonempty∧B'.Nonempty∧
      (∃v:Lattice d,t=gridCenter (baseScale L n) v)∧
      (∀x∈t+ᵥB',∀i,0 ≤ x i∧x i < 1)∧
      (∀x∈t+ᵥB',∀i < n,centralAt L i x)∧
      Real.log B.card-Real.log B'.card ≤ (8*γ+10*γ/ζ)*(n:ℝ)*blockLog L∧
      ∃R:ℕ→ℕ,branchData L n A' R∧∀i < n,
        (1-ζ)*(d:ℝ)*blockLog L ≤ Real.log (R i)∨
        ∀u∈cubeParent L i (t+ᵥB'),
          planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥB')) u) := by
  have hLog:0 < blockLog L := blockLog_pos (by omega)
  have hNL:0 ≤ (n:ℝ)*blockLog L := by positivity
  have hHN := cubeUniform_nonempty hH.1
  let A0 := A∩(X+H0)
  let B0 := B∩H0
  have hA0g:GridPoints (baseScale L n) A0 := gridPoint_subset hAg Finset.inter_subset_left
  have hB0g:GridPoints (baseScale L n) B0 := gridPoint_subset hBg Finset.inter_subset_left
  have hA0Half:∀x∈A0,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hAHalf x (Finset.inter_subset_left hx)
  have hB0Cent:∀x∈B0,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := fun x hx=>hBCent x (Finset.inter_subset_left hx)
  obtain ⟨U,hUA0,hU,hULoss⟩ := cube_uniform_extract n A0 hA0 hA0g hA0Half
  have hUn := cubeUniform_nonempty hU
  have hUg := gridPoint_subset hA0g hUA0
  have hUHalf:∀x∈U,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hA0Half x (hUA0 hx)
  obtain ⟨R,hR⟩ := branchData_exists hUg hUHalf hU
  obtain ⟨V,hVB0,t,hVn,hVLoss,ht,hVHalf,hVC⟩ := centralize_unit_interior hL hn B0 hB0 hB0Cent
  let Vt := t+ᵥV
  have hVtn:Vt.Nonempty := hVn.vadd_finset
  have hVtg := grid_translate (gridPoint_subset hB0g hVB0) ht
  have hVtHalf:∀x∈Vt,∀i,0 ≤ x i∧x i < 1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
    simpa [vadd_eq_add,add_comm] using hVHalf y hy
  have hVtCent:∀x∈Vt,∀i < n,centralAt L i x := by
    intro x hx i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
    simpa [vadd_eq_add,add_comm] using hVC y hy i hi
  obtain ⟨W,hWV,m,T,hW,hWLoss⟩ := pack_tree_extract b r Vt hVtn hVtg hVtHalf
  have hWn := cubeUniform_nonempty hW.1.1
  have hWg := gridPoint_subset hVtg hWV
  have hWHalf:∀x∈W,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hVtHalf x (hWV hx)
  have hL0 := pair_block_cost_bounds d L
  have hALoss:Real.log A0.card-Real.log U.card ≤ γ*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_pow hA0 hUn (show 0 < 2*(L*d+1) by positivity) hULoss
    have H':Real.log (2*(L*d+1):ℕ) ≤ γ*blockLog L := hL0.1.trans hc
    have H'' := mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg n)
    nlinarith
  have hVLoss':Real.log B0.card-Real.log Vt.card ≤ γ*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_pow hB0 hVn (show 0 < (4:ℕ)^d by positivity) hVLoss
    rw [Nat.cast_pow,Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    have H' := (mul_le_mul_of_nonneg_left (hL0.2.1.trans hc) (Nat.cast_nonneg n))
    have hEq:Vt.card=V.card := by simp [Vt]
    rw [hEq]
    nlinarith
  have hWLoss':Real.log Vt.card-Real.log W.card ≤ γ*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_pow hVtn hWn (show 0 < 2*(L*d+1)^2 by positivity) hWLoss
    have H' := mul_le_mul_of_nonneg_left (hL0.2.2.1.trans hc) (Nat.cast_nonneg n)
    nlinarith
  have hUC:U⊆X+H0 := hUA0.trans Finset.inter_subset_right
  have hWC:W⊆t+ᵥ H0 := hWV.trans (translated_subset (hVB0.trans Finset.inter_subset_right) t)
  have hUS := log_sum_cover hUn hHN hX hH0 hUC hHC
  have hWS := log_sum_both_translated hWn hHN hWC hHC
  have hLocal := mul_le_mul_of_nonneg_left (hL0.2.2.2.1.trans hc) (Nat.cast_nonneg n)
  have hProjection := actual_projection_branch_sum b W H hWg hHg hHHalf r m T S hW hH
  have hProjBudget:Real.log 2*(∑i∈Finset.range n,(m i:ℝ)) ≤ 4*γ*(n:ℝ)*blockLog L := by
    linarith [hProjection,hHL,hD,hWS,hLocal]
  have hd1:1 ≤ (d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd0
  have hζd:ζ ≤ ζ*(d:ℝ) := by nlinarith
  have hSmall:γ < ζ*(d:ℝ) := by linarith
  let J := (Finset.range n).filter (fun i=>r i=d∧Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hJ := max_branch_bad_count b U H hUg hHg hUHalf r R S hR hH ζ γ hSmall (by omega) hHigh
  change (J.card:ℝ)*(ζ*(d:ℝ)-γ)*blockLog L ≤ _ at hJ
  change Real.log A.card-Real.log A0.card ≤ _ at hAL
  have hBdg:(J.card:ℝ)*(ζ*(d:ℝ)-γ)*blockLog L ≤ 5*γ*(n:ℝ)*blockLog L := by
    linarith [hJ,hUS,hAL,hALoss,hD,hP,hLocal]
  have hGap:ζ*(d:ℝ)/2 ≤ ζ*(d:ℝ)-γ := by linarith
  have hBad:(J.card:ℝ)*(d:ℝ)*blockLog L ≤ (10*γ/ζ)*(n:ℝ)*blockLog L := by
    have HH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGap (Nat.cast_nonneg J.card)) hLog.le
    have H2:(J.card:ℝ)*(d:ℝ)*blockLog L*ζ ≤ 10*γ*(n:ℝ)*blockLog L := by linarith
    have H3:((10*γ/ζ)*(n:ℝ)*blockLog L)*ζ=10*γ*(n:ℝ)*blockLog L := by field_simp [hζ.ne'] <;> ring
    exact (mul_le_mul_right hζ).mp (by rw [H3];exact H2)
  obtain ⟨Z,hZW,hZn,hZLoss,hZPlane⟩ := actual_pack_plane_prune hd hd0 b W hWg hWHalf r m T hW J (Finset.filter_subset _ _)
  have hPlaneCost := mul_le_mul_of_nonneg_left (hL0.2.2.2.2.trans hc) (Nat.cast_nonneg n)
  let B' := (-t)+ᵥZ
  have hB'V:B'⊆V := untranslate_subset (hZW.trans hWV)
  have hB'n:B'.Nonempty := hZn.vadd_finset
  have hB'e:t+ᵥB'=Z := translate_untranslate Z t
  have hB'card:B'.card=Z.card := by simp [B']
  change Real.log B.card-Real.log B0.card ≤ _ at hBL
  refine ⟨U,hUA0.trans Finset.inter_subset_left,B',hB'V.trans (hVB0.trans Finset.inter_subset_left),t,hUn,hB'n,ht,?_,?_,?_,R,hR,?_⟩
  · rw [hB'e];exact fun x hx=>hWHalf x (hZW hx)
  · rw [hB'e];exact fun x hx=>hVtCent x (hWV (hZW hx))
  · rw [hB'card]
    linarith [hBL,hVLoss',hWLoss',hZLoss,hBad,hPlaneCost,hProjBudget]
  · intro i hi
    by_cases hGood:(1-ζ)*(d:ℝ)*blockLog L ≤ Real.log (R i)
    · exact Or.inl hGood
    · apply Or.inr
      rw [hB'e]
      have hr: r i ≤ d := (hH.2 i hi).1
      have hBad':i∈J∨r i < d := by
        by_cases he:r i=d
        · left;exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he,lt_of_not_ge hGood⟩
        · right;omega
      exact hZPlane i hi hBad'
end
end R339.CSWZ
