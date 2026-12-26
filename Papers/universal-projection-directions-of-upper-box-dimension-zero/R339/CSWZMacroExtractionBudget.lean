import R339.CSWZUniformSparseGainAllB
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- The exact loss of uniform extraction is arbitrarily subpower when the
macro block can be fixed after the desired error margin. -/
theorem actual_macro_extract_budget (d:ℕ){a:ℝ}(ha:0 < a):
    ∃B:ℕ,0 < B∧∀n:ℕ,((2*(B*d+1):ℕ):ℝ)^n ≤ (baseScale B n)^(-a):=by
  have H:= (dyScale_linear_decay d ha).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp H
  let B:=J+1
  have hB:0<B:=by unfold B;omega
  have hK:=hJ B (by unfold B;omega)
  have hL:(((2*(B*d+1):ℕ):ℝ))*dyScale B^a≤1:=by
    push_cast
    have hh:(2*((B:ℝ)*(d:ℝ)+1))*dyScale B^a ≤
        2*(2*((d:ℝ)+1)*(B:ℝ)+1)*dyScale B^a:=by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (dyScale_pos B).le _)
      nlinarith only [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) d,mul_nonneg (Nat.cast_nonneg (α:=ℝ) B) (Nat.cast_nonneg (α:=ℝ) d)]
    exact hh.trans hK.le
  have hBpow:(((2*(B*d+1):ℕ):ℝ)) ≤ dyScale B^(-a):=by
    rw [Real.rpow_neg (dyScale_pos B).le,←one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos (dyScale_pos B) a)).mpr hL
  refine ⟨B,hB,fun n=>?_⟩
  have HH:=pow_le_pow_left₀ (show 0≤(((2*(B*d+1):ℕ):ℝ)) by positivity) hBpow n
  refine HH.trans_eq ?_
  unfold baseScale
  rw [Nat.mul_comm B n,dyScale_mul_nat,←Real.rpow_natCast,←Real.rpow_mul (dyScale_pos B).le]
  rw [show -a*(n:ℝ)=(n:ℝ)*(-a) by ring,Real.rpow_mul (dyScale_pos B).le,Real.rpow_natCast]

lemma macro_depth_decomp {B j:ℕ}(hB:0 < B):
    let n:=j/B
    let N:=B*n
    N≤j ∧ j-N<B∧dyScale j=baseScale B n*dyScale (j-N):=by
  dsimp only
  have hN:B*(j/B)≤j:=Nat.mul_div_le j B
  have hGap:j-B*(j/B)=j%B:=by have H:=Nat.mod_add_div j B;omega
  refine ⟨hN,by rw [hGap];exact Nat.mod_lt _ hB,?_⟩
  calc
    dyScale j=dyScale (B*(j/B)+(j-B*(j/B))):=congrArg dyScale (by omega)
    _=_:=dyScale_add_nat _ _

lemma macro_depth_negPower {B j:ℕ}(hB:0 < B){a:ℝ}(ha:0≤a):
    dyScale j^(-a) ≤ (dyScale B)^(-a)*(baseScale B (j/B))^(-a):=by
  obtain ⟨hn,hgap,hEq⟩:=macro_depth_decomp (j:=j) hB
  rw [hEq,Real.mul_rpow (baseScale_pos B _).le (dyScale_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (dyScale_pos B) (dyScale_le _ _ hgap.le) (by linarith)) (Real.rpow_nonneg (baseScale_pos B _).le _)

lemma macro_depth_ratio {B j:ℕ}(hB:0 < B):
    baseScale B (j/B)/dyScale j ≤ (dyScale B)⁻¹:=by
  obtain ⟨hn,hgap,hEq⟩:=macro_depth_decomp (j:=j) hB
  have H:baseScale B (j/B)/dyScale j=(dyScale (j-B*(j/B)))⁻¹:=by rw [hEq];field_simp [(baseScale_pos B _).ne',(dyScale_pos _).ne']
  rw [H]
  exact inv_le_inv₀ (dyScale_pos _) (dyScale_pos B) |>.mpr (dyScale_le _ _ hgap.le)

lemma macro_depth_eventually {B:ℕ}(hB:0<B){f:ℕ→Prop}(hf:∀ᶠ n:ℕ in atTop,f n):
    ∀ᶠ j:ℕ in atTop,f (j/B):=by
  obtain ⟨N,hN⟩:=eventually_atTop.mp hf
  filter_upwards [eventually_ge_atTop (N*B)] with j hj
  exact hN _ ((Nat.le_div_iff_mul_le hB).mpr hj)

lemma baseScale_fixed_budget {B:ℕ}(hB:0<B){C:ℝ}(hC:0≤C){a:ℝ}(ha:0<a):
    ∀ᶠ n:ℕ in atTop,C ≤ (baseScale B n)^(-a):=
  baseScale_subexpBudget hB (subexpBudget_const hC) ha

lemma baseScale_mul_negPower_le {B n:ℕ}{C a b:ℝ}(hC:C≤(baseScale B n)^(-b)):
    C*(baseScale B n)^(-a) ≤ (baseScale B n)^(-(a+b)):=by
  calc
    _≤(baseScale B n)^(-b)*(baseScale B n)^(-a):=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (baseScale_pos B n).le _)
    _=_:=by rw [←Real.rpow_add (baseScale_pos B n)];congr 1;ring

lemma actual_snap_half {d n:ℕ}{p:Param d}(hp:∀i,0≤p i∧p i<1):
    ∀i,0≤snap (dyScale n) p i∧snap (dyScale n) p i<1:=by
  intro i
  have hG:=((gridCell_iff (dyScale_pos n) p (gridIndex (dyScale n) p)).mpr rfl i).1
  exact ⟨(snap_unit (dyScale_pos n) (fun i=>⟨(hp i).1,(hp i).2.le⟩) i).1,hG.trans_lt (hp i).2⟩

lemma actual_gridKT_subset_const {d J:ℕ}{δ t C C':ℝ}{P Q:Finset (Param d)}
    (hδ:0<δ)(hP:GridPoints δ P)(hQ:Q⊆P)(hC:C≤C')
    (H:LiteralGridKatzTao δ t C J P):
    LiteralGridKatzTao δ t C' J Q:=by
  intro i hi v
  have HS:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆P.filter (fun x=>x∈gridCell (dyScale i) v):=by
    intro x hx
    obtain ⟨hx,hc⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hQ hx,hc⟩
  have HH:=H i hi v
  rw [gridPoint_card hδ (gridPoint_subset hP (Finset.filter_subset _ _))] at HH
  rw [gridPoint_card hδ (gridPoint_subset hP ((Finset.filter_subset _ _).trans hQ))]
  exact (show ((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ) by exact_mod_cast Finset.card_le_card HS).trans
    (HH.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _)))

lemma baseScale_card_branch_upper {d B n:ℕ}{U:Finset (Param d)}(hB:0<B)
    (hG:GridPoints (baseScale B n) U)(hUn:U.Nonempty){t:ℝ}
    (H:(U.card:ℝ) ≤ (baseScale B n)^(-t)):
    cubeBranchLog B U n ≤ t*(n:ℝ):=by
  rw [cubeBranchLog_cardExp hB hG hUn,baseScale_macroExp] at H
  have H0:=Real.exp_le_exp.mp H
  apply (le_of_mul_le_mul_left ?_ (macroLog_pos hB))
  nlinarith only [H0]

lemma baseScale_KT_tail_small {d B n:ℕ}{U:Finset (Param d)}(hB:0<B)
    (hG:GridPoints (baseScale B n) U)(hU:CubeUniform B n U){t a:ℝ}
    (H:LiteralGridKatzTao (baseScale B n) t ((baseScale B n)^(-a)) (B*n) U):
    ∀i≤n,cubeBranchLog B U n-cubeBranchLog B U i≤t*((n:ℝ)-(i:ℝ))+a*(n:ℝ):=by
  intro i hi
  have H0:=cubeBranchLog_KT_tail hB hG hU (Real.rpow_pos_of_pos (baseScale_pos B n) _) H i hi
  rw [Real.log_rpow (baseScale_pos B n),baseScale_log,show (-a)*(-(macroLog B)*(n:ℝ))=a*(n:ℝ)*macroLog B by ring,
    mul_div_cancel_right₀ _ (macroLog_pos hB).ne'] at H0
  exact H0
end
end R339.CSWZ
