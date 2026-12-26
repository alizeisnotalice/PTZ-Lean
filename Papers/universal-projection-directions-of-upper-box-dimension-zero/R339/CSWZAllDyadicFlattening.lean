import R339.CSWZAffineSpread
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma pointSpread_mono_constant {d j:ℕ}{P:Finset (Param d)}{u:Param d→ℝ}{β C C':ℝ}
    (h:C ≤ C')(H:pointSpread P u j β C):pointSpread P u j β C' := by
  intro Q hQ ℓ hL
  exact (H Q hQ ℓ hL).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _))

lemma centered_affine_box {d R:ℕ}{a:ℝ}(ha:0 < a)(hR:a*R ≤ 1/6)
    (P:Finset (Param d))(hP:∀x∈P,∀i,|x i| ≤ (R:ℝ)):
    ∀y∈P.image (affineGridMap a (fun _=>(1:ℝ)/2)),∀i,(1:ℝ)/3 ≤ y i∧y i ≤ 2/3 := by
  intro y hy i
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  have H := mul_le_mul_of_nonneg_left (hP x hx i) ha.le
  have H':a*|x i| ≤ 1/6 := H.trans hR
  rw [←abs_of_pos ha,←abs_mul] at H'
  change (1:ℝ)/3 ≤ a*x i+1/2∧a*x i+1/2 ≤ 2/3
  obtain ⟨hlo,hhi⟩ := abs_le.mp H'
  constructor <;> linarith only [hlo,hhi]

lemma dyadic_round_up_blocks (L M j:ℕ)(hL:0 < L):
    let n := j/L+M+1
    let k := L*n-j
    j+k=L*n∧M ≤ k∧k ≤ L*(M+1) := by
  dsimp only
  let q := j/L
  let r := j%L
  have hr:r < L := Nat.mod_lt _ hL
  have hJ:r+L*q=j := Nat.mod_add_div _ _
  have hL1:1 ≤ L := by omega
  have hLM:M ≤ L*M := by simpa using Nat.mul_le_mul_right M hL1
  have hEq:L*(q+M+1)=L*q+L*M+L := by ring
  have H1:j ≤ L*(q+M+1) := by omega
  have hK:L*(q+M+1)-j=L*M+L-r := by omega
  change j+(L*(q+M+1)-j)=L*(q+M+1)∧M ≤ L*(q+M+1)-j∧L*(q+M+1)-j ≤ L*(M+1)
  refine ⟨Nat.add_sub_of_le H1,?_,?_⟩
  · rw [hK]
    omega
  · rw [hK,Nat.mul_succ]
    omega

/-- Genuine scalar weighted-point L² flattening for ALL
dyadic scales and any fixed bounded coordinate box.
Rather than assuming a coarse-grid comparison, map to a
slightly finer inverse-theorem block grid by an EXACT
affine lattice change. Both L² norms stay identical. -/
theorem actual_all_dyadic_flattening {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (R:ℕ)(α β:ℝ)(hα:0 ≤ α)(hαd:α < d)(hβ:0 < β):
    ∃ε:ℝ,0 < ε∧∃J:ℕ,∀j ≥ J,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (dyScale j) A→GridPoints (dyScale j) B→
      (∀x∈A,∀i,|x i| ≤ (R:ℝ))→(∀x∈B,∀i,|x i| ≤ (R:ℝ))→
      (A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      pointSpread B v j β ((dyScale j)^(-2*ε))→
      finiteL2 (A+B) (finiteConv A B u v) < (dyScale j)^ε*finiteL2 A u := by
  obtain ⟨L,hLmin,hL12,ε0,hε0,n0,H⟩ := actual_central_flattening hd hd0 b α β hα hαd hβ 12
  have hL:0 < L := by omega
  have hDecay:Tendsto (fun k:ℕ=>dyScale k*(R:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,zero_mul] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).mul_const (R:ℝ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hDecay.eventually (gt_mem_nhds (by norm_num:0 < (1/6:ℝ))))
  let K := L*(M+1)
  let C:ℝ := (2:ℝ)^(β*(K:ℝ))
  have hTail:∀ᶠ j:ℕ in atTop,C*(dyScale j)^ε0 < 1 := 
    ((dyScale_pos_power_zero hε0).const_mul C).eventually (gt_mem_nhds (by simp:C*0 < 1))
  obtain ⟨J0,hJ0⟩ := eventually_atTop.mp hTail
  let ε := ε0/4
  have hε:0 < ε := by unfold ε;positivity
  refine ⟨ε,hε,max J0 (L*n0)+1,?_⟩
  intro j hj A B hA hB hAg hBg hAB hBB hAc u v hu hv hmu hmv hSpread
  let n := j/L+M+1
  let k := L*n-j
  have hRound := dyadic_round_up_blocks L M j hL
  change j+k=L*n∧M ≤ k∧k ≤ K at hRound
  obtain ⟨hEq,hMk,hkK⟩ := hRound
  have hj0:0 < j := by omega
  have hn:n0 ≤ n := by
    have hN:n0 ≤ j/L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_comm];omega)
    unfold n
    omega
  let δ := dyScale j
  let δ' := baseScale L n
  let a := dyScale k
  let t:Param d := fun _=>1/2
  let f := affineGridMap a t
  let A' := A.image f
  let B' := B.image f
  let u' := affineWeight a t u
  let v' := affineWeight a t v
  have ha:0 < a := dyScale_pos _
  have hδ:0 < δ := dyScale_pos _
  have hδ':0 < δ' := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hScale:δ' ≤ δ := (dyScale_le j (L*n) (by omega))
  have hGridEq:dyScale (j+k)=δ' := by unfold δ' baseScale;rw [hEq]
  have hBox:a*R ≤ 1/6 := (hM k hMk).le
  have hA'n:A'.Nonempty := hA.image _
  have hB'n:B'.Nonempty := hB.image _
  have hA'g:GridPoints δ' A' := by
    rw [←hGridEq]
    exact affine_dyadic_grid_centered A hAg (by omega)
  have hB'g:GridPoints δ' B' := by
    rw [←hGridEq]
    exact affine_dyadic_grid_centered B hBg (by omega)
  have hA'Box:∀x∈A',∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := centered_affine_box ha hBox A hAB
  have hB'Box:∀x∈B',∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := centered_affine_box ha hBox B hBB
  have hA'c:(A'.card:ℝ) ≤ δ'^(-α) := by
    have hEq':A'.card=A.card := Finset.card_image_of_injective _ (affineGridMap_inj ha t)
    rw [hEq']
    exact hAc.trans (Real.rpow_le_rpow_of_nonpos hδ' hScale (by linarith only [hα]))
  have hMu:∑x∈A',u' x=1 := (affine_weight_sum ha t A u).trans hmu
  have hMv:∑x∈B',v' x=1 := (affine_weight_sum ha t B v).trans hmv
  have hSpread':pointSpread B' v' (L*n) β (δ'^(-2*ε0)) := by
    have hS := affine_pointSpread (k := k) B v t β (δ^(-2*ε)) hβ.le (Real.rpow_nonneg hδ.le _) hSpread
    rw [hEq] at hS
    apply pointSpread_mono_constant _ hS
    have hkR:(k:ℝ) ≤ (K:ℝ) := by exact_mod_cast hkK
    have hC:(2:ℝ)^(β*(k:ℝ)) ≤ C := Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hkR hβ.le)
    have hC':C ≤ δ^(-ε0) := by
      rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)]
      exact (hJ0 j (by omega)).le
    calc
      _ ≤ δ^(-2*ε)*C := mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hδ.le _)
      _ ≤ δ^(-2*ε)*δ^(-ε0) := mul_le_mul_of_nonneg_left hC' (Real.rpow_nonneg hδ.le _)
      _=δ^(-2*ε-ε0) := by rw [←Real.rpow_add hδ] <;> congr 1 <;> ring
      _ ≤ δ^(-2*ε0) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0])
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hδ' hScale (by linarith only [hε0])
  have hResult := H n hn A' B' hA'n hB'n hA'g hB'g hA'Box hB'Box hA'c u' v'
    (affine_weight_nonneg ha t A u hu) (affine_weight_nonneg ha t B v hv) hMu hMv hSpread'
  change finiteL2 (A.image f+B.image f) (finiteConv (A.image f) (B.image f) u' v') < δ'^ε0*finiteL2 (A.image f) u' at hResult
  change finiteL2 ((A.image (affineGridMap a t))+(B.image (affineGridMap a t)))
    (finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t)) (affineWeight a t u) (affineWeight a t v))  <  δ'^ε0*finiteL2 (A.image (affineGridMap a t)) (affineWeight a t u) at hResult
  rw [affine_conv_l2_invariant ha,affine_l2_invariant ha] at hResult
  exact hResult.trans_le (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow hδ'.le hScale hε0.le).trans
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith only [hε0]))) (finiteL2_nonneg _ _))
end
end R339.CSWZ
