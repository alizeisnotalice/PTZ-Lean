import R339.CSWZPairSingularScales
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual spread of a weighted finite point set, using the
native normalized-normal singular scales and no assumed
flattening. -/
def pointSpread {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(J:ℕ)(β C:ℝ):Prop := 
  ∀Q⊆P,∀ℓ:ℕ,(∀x∈Q,ℓ ≤ (singularScales (Q:Set (Param d)) x J β).card)→
    ∑x∈Q,w x ≤ C*(2:ℝ)^(-β*(ℓ:ℝ))

lemma actual_branch_low_count {d L n:ℕ}(hL:0 < L)(hd:0 < d)
    (P:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1)
    (R:ℕ→ℕ)(hP:branchData L n P R)(α ζ g:ℝ)(hα:0 ≤ α)(hζ:0 ≤ ζ)(hg:0 < g)
    (hζg:ζ ≤ g)(he:α=(1-2*g)*(d:ℝ))
    (hSize:Real.log P.card ≤ α*(n:ℝ)*blockLog L):
    g*(n:ℝ) ≤ (((Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)).card:ℝ) := by
  let J := (Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  let K := (Finset.range n).filter (fun i=>¬Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hLog:0 < blockLog L := blockLog_pos hL
  have hd':0 < (d:ℝ) := by exact_mod_cast hd
  have hg1:g ≤ 1/2 := by
    have H:0 ≤ (1-2*g)*(d:ℝ) := he ▸ hα
    have H':0 ≤ 1-2*g := nonneg_of_mul_nonneg_left H hd'
    linarith
  have hζ1:ζ ≤ 1/2 := hζg.trans hg1
  have hHigh:(K.card:ℝ)*((1-ζ)*(d:ℝ)*blockLog L) ≤ Real.log P.card := by
    have H:(K.card:ℝ)*((1-ζ)*(d:ℝ)*blockLog L) ≤ ∑i∈K,Real.log (R i) := by
      calc
        _=∑i∈K,(1-ζ)*(d:ℝ)*blockLog L  := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi=>le_of_not_gt ((Finset.mem_filter.mp hi).2)
    have H':(∑i∈K,Real.log (R i)) ≤ ∑i∈Finset.range n,Real.log (R i) := 
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _=>nat_log_nonneg (hP.2 i (Finset.mem_range.mp hi)).1)
    exact H.trans (H'.trans_eq (branchData_log_card hPg hHalf hP).symm)
  have hJK:J.card+K.card=n := by
    simpa [J,K] using (Finset.filter_card_add_filter_neg_card_eq_card (s := Finset.range n)
      (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L))
  have hJKR:(J.card:ℝ)+(K.card:ℝ)=n := by exact_mod_cast hJK
  have hK0:(K.card:ℝ) ≤ n := by exact_mod_cast (show K.card≤n by omega)
  have hR1:(K.card:ℝ)*(1-ζ) ≤ (1-2*g)*(n:ℝ) := by
    apply (mul_le_mul_right (mul_pos hd' hLog)).mp
    rw [he] at hSize
    calc
      _=(K.card:ℝ)*((1-ζ)*d*blockLog L) := by ring
      _ ≤ Real.log P.card := hHigh
      _ ≤ (1-2*g)*(d:ℝ)*n*blockLog L := hSize
      _=_ := by ring
  have hR2:(K.card:ℝ)*ζ ≤ g*(n:ℝ) := by
    calc
      _ ≤ (K.card:ℝ)*g := mul_le_mul_of_nonneg_left hζg (Nat.cast_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hK0 hg.le).trans_eq (mul_comm _ _)
  change g*(n:ℝ) ≤ J.card
  nlinarith

/-- The scalar weighted finite grid flattening theorem at
the exact inverse theorem block scales. This is the central
geometric contradiction in CSWZ I Theorem 3.2, independent
of any unproved matrix projection or rescaling step. -/
theorem actual_central_flattening {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (α β:ℝ)(hα:0 ≤ α)(hαd:α < d)(hβ:0 < β)(Lmin:ℕ):
    ∃L:ℕ,Lmin ≤ L∧12 ≤ L∧∃ε:ℝ,0 < ε∧∃n0:ℕ,∀n ≥ n0,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (baseScale L n) A→GridPoints (baseScale L n) B→
      (∀x∈A,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (A.card:ℝ) ≤ (baseScale L n)^(-α)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      pointSpread B v (L*n) β ((baseScale L n)^(-2*ε))→
      finiteL2 (A+B) (finiteConv A B u v) < (baseScale L n)^ε*finiteL2 A u := by
  have hd':0 < (d:ℝ) := by exact_mod_cast hd0
  let g := ((d:ℝ)-α)/(2*d)
  have hg:0 < g := div_pos (sub_pos.mpr hαd) (by positivity)
  have he:α=(1-2*g)*(d:ℝ) := by unfold g;field_simp [hd'.ne'] <;> ring
  have hg1:g ≤ 1/2 := by
    have H:0 ≤ (1-2*g)*(d:ℝ) := he ▸ hα
    have H':0 ≤ 1-2*g := nonneg_of_mul_nonneg_left H hd'
    linarith
  let ζ := min g (min (β*g/12) (1/4))
  have hζ:0 < ζ := lt_min hg (lt_min (by positivity) (by norm_num))
  have hζg:ζ ≤ g := min_le_left _ _
  have hζs:ζ ≤ β*g/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hζ1:ζ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hTail:∀ᶠ m:ℕ in atTop,dyScale m < β := by
    simpa only [Real.rpow_one] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).eventually (gt_mem_nhds hβ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  let L0 := max Lmin (max 12 (2*M))
  obtain ⟨L,hL0,hL4,ε0,hε0,n0,H⟩ := actual_CSWZ_pair hd hd0 b ζ hζ hζ1 L0
  have hLmin:Lmin ≤ L := (le_max_left _ _).trans hL0
  have hL12:12 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL0)
  have hL:0 < L := by omega
  have hLM:M ≤ L/2 := by
    have H':2*M ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL0)
    omega
  let ε := min ε0 (β*g/24)
  have hε:0 < ε := lt_min hε0 (by positivity)
  have hεa:ε ≤ ε0 := min_le_left _ _
  have hεb:ε ≤ β*g/24 := min_le_right _ _
  refine ⟨L,hLmin,hL12,ε,hε,n0+1,?_⟩
  intro n hn A B hA hB hAg hBg hAH hBH hAc u v hu hv hmu hmv hSpread
  let δ := baseScale L n
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ < 1 := baseScale_lt_one (Nat.mul_pos hL (by omega:0 < n))
  have hLog:0 < blockLog L := blockLog_pos hL
  apply lt_of_not_ge
  intro hConv
  have hFail:δ^ε0*finiteL2 A u ≤ finiteL2 (A+B) (finiteConv A B u v) := 
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hεa) (by unfold finiteL2;positivity)).trans hConv
  obtain ⟨P,hPA,Q,hQB,t,hPn,hQn,huP,hvQ,ht,hQH,hCent,hMass,R,hR,hAlt⟩ := H n (by omega) A B hA hB hAg hBg hAH hBH u v hu hv hmu hmv hFail
  have hPg := gridPoint_subset hAg hPA
  have hPHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hAH x (hPA hx) i).1],by linarith only [(hAH x (hPA hx) i).2]⟩
  have hPsize:(P.card:ℝ) ≤ δ^(-α) := (by exact_mod_cast Finset.card_le_card hPA:(P.card:ℝ) ≤ A.card).trans hAc
  have hPlog := Real.log_le_log (by exact_mod_cast hPn.card_pos : 0 < (P.card:ℝ)) hPsize
  change Real.log P.card ≤ Real.log (dyScale (L*n)^(-α)) at hPlog
  rw [dyScale_pow_exp,Real.log_exp] at hPlog
  have hPlog':Real.log P.card ≤ α*(n:ℝ)*blockLog L := by linarith only [hPlog,nat_block_exp L n α]
  let J := (Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hJ:g*(n:ℝ) ≤ (J.card:ℝ) := actual_branch_low_count hL hd0 P hPg hPHalf R hR α ζ g hα hζ.le hg hζg he hPlog'
  have hPlane:∀i∈J,∀z∈cubeParent L i (t+ᵥQ),
      planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥQ)) z) := by
    intro i hi
    have hi':i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    refine (hAlt i hi').resolve_left ?_
    intro HA
    have Hlog := Real.log_le_log (Real.rpow_pos_of_pos (dyScale_pos L) _) HA
    rw [dyScale_pow_exp,Real.log_exp] at Hlog
    have HJ:Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L := (Finset.mem_filter.mp hi).2
    rw [blockLog_eq] at HJ
    linarith only [Hlog,HJ]
  have hS := low_blocks_singular_count b hL12 Q t J (Finset.filter_subset _ _) β hβ (hM _ hLM).le hCent hPlane
  let ℓ := J.card*(L/2-1)
  have hAll:∀x∈Q,ℓ ≤ (singularScales (Q:Set (Param d)) x (L*n) β).card := fun x hx=>(hS x hx).1
  have hRate:(g*(n:ℝ))*L/3 ≤ (ℓ:ℝ) := by
    have hR:(L:ℝ)/3 ≤ ((L/2-1:ℕ):ℝ) := by
      have H':(L:ℝ) ≤ 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast (show L ≤ 2*(L/2)+1 by omega)
      rw [Nat.cast_sub (by omega:1 ≤ L/2)]
      have hR:(12:ℝ) ≤ L := by exact_mod_cast hL12
      linarith
    calc
      _ ≤ (J.card:ℝ)*L/3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _)) (by norm_num)
      _=(J.card:ℝ)*(L/3) := by ring
      _ ≤ _ := by unfold ℓ;push_cast;exact mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
  have hSM := hSpread Q hQB ℓ hAll
  have hExp:ζ < β*g/3-2*ε := by linarith only [hζs,hεb,mul_pos hβ hg]
  have hFinal:(2:ℝ)^(-β*(ℓ:ℝ)) ≤ δ^(β*g/3) := by
    change (2:ℝ)^(-β*(ℓ:ℝ)) ≤ dyScale (L*n)^(β*g/3)
    rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hRate (mul_nonneg hβ.le (Real.log_nonneg (by norm_num:1 ≤ (2:ℝ))))]
  have hU:δ^ζ ≤ δ^(β*g/3-2*ε) := by
    calc
      _ ≤ ∑x∈Q,v x := hMass
      _ ≤ δ^(-2*ε)*(2:ℝ)^(-β*(ℓ:ℝ)) := hSM
      _ ≤ δ^(-2*ε)*δ^(β*g/3) := mul_le_mul_of_nonneg_left hFinal (Real.rpow_nonneg hδ.le _)
      _=_ := by rw [←Real.rpow_add hδ];congr 1;ring
  exact (Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 hExp).not_le hU
end
end R339.CSWZ
