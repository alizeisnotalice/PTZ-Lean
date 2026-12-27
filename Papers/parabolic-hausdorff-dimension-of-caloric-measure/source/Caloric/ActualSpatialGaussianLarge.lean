import Caloric.ActualSpatialCounting
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Real.Archimedean

/-! Literal large-D Gaussian sum over arbitrary actual chosen locations
in Cantor groups. The shell bound counts actual points, not a uniform
surrogate. A finite telescoping geometric estimate avoids any assumed
infinite-series convergence. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset

lemma shell_exp_half_pow (j:ℕ) : exp (-(j:ℝ)^2)≤(1/2:ℝ)^j := by
  have hj : (j:ℝ)≤(j:ℝ)^2 := by
    exact_mod_cast (show j≤j^2 by nlinarith [Nat.zero_le j])
  have hE : exp (-1)≤1/2 := by
    rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) Real.exp_one_gt_two.le
  calc
    _≤exp (-(j:ℝ)) := exp_le_exp.mpr (by linarith)
    _=(exp (-1))^j := by rw [←Real.exp_nat_mul];congr 1;ring
    _≤_ := pow_le_pow_left₀ (exp_nonneg _) hE _

lemma half_shell_telescopes (n:ℕ) :
    (∑ j∈range n,((j:ℝ)+1)*(1/2:ℝ)^j)≤4 := by
  let F (j:ℕ) := 2*((j:ℝ)+2)*(1/2:ℝ)^j
  have h (j:ℕ) : ((j:ℝ)+1)*(1/2:ℝ)^j=F j-F (j+1) := by
    unfold F
    rw [pow_succ]
    push_cast
    ring
  simp_rw [h]
  have hTel (m:ℕ) : (∑ j∈range m,(F j-F (j+1)))=F 0-F m := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ,ih];ring
  rw [hTel]
  have h0:0≤F n := by unfold F;positivity
  norm_num [F] at *
  linarith

lemma actual_finite_shell_sum_bound (S:Finset ℕ) :
    (∑ j∈S,((j:ℝ)+1)*exp (-(j:ℝ)^2))≤4 := by
  let n:=S.sup id+1
  have hs:S⊆range n := by
    intro j hj
    apply Finset.mem_range.2
    exact Nat.lt_succ_of_le (Finset.le_sup (f:=id) hj)
  calc
    _≤∑ j∈S,((j:ℝ)+1)*(1/2:ℝ)^j := by
      apply sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left (shell_exp_half_pow j) (by positivity)
    _≤_ := (sum_le_sum_of_subset_of_nonneg hs (fun j h1 h2=>by positivity)).trans (half_shell_telescopes n)

lemma shell_count_power {D:ℝ} (hD:1≤D) (j:ℕ) :
    64*(16*√D*((j:ℝ)+1))^(1/8:ℝ)≤128*D^(1/16:ℝ)*((j:ℝ)+1) := by
  have hp:0<D := zero_lt_one.trans_le hD
  have hj:1≤(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
  rw [mul_rpow (by positivity) (by positivity),mul_rpow (by norm_num) (sqrt_nonneg D),sqrt_eq_rpow,
    ←rpow_mul hp.le,show (1/2:ℝ)*(1/8)=1/16 by norm_num]
  have h16 : (16:ℝ)^(1/8:ℝ)≤2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : (8:ℕ)≠0)).mp
    rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤16)]
    norm_num
  have hjp : ((j:ℝ)+1)^(1/8:ℝ)≤(j:ℝ)+1 := by
    exact (rpow_le_rpow_of_exponent_le hj (by norm_num : (1/8:ℝ)≤1)).trans_eq (rpow_one _)
  have hM := mul_le_mul h16 hjp (rpow_nonneg (by positivity) _) (by norm_num : (0:ℝ)≤2)
  nlinarith [mul_le_mul_of_nonneg_left hM (by positivity :0≤64*D^(1/16:ℝ))]

/-- Original Eq.(count), large-D half. `x` is an arbitrary point in
all true rescaled pieces, hence the bound also applies to arbitrary
mixtures by the genuine finite product counting theorem. -/
theorem actual_cantor_gaussian_large {ρ:ℝ} (hρ:0<ρ) (hsmall:ρ≤(1/2:ℝ)^8)
    {k:ℕ} (hk:0<k) (x:(Fin k→Bool)→ℝ)
    (hx:∀ e,x e∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e)
    (y D:ℝ) (hD:1≤D) :
    (∑ e:Fin k→Bool,exp (-|x e-y|^2/(256*D)))≤4096*D^(1/16:ℝ) := by
  classical
  have hp:0<D := zero_lt_one.trans_le hD
  let W := 16*√D
  have hW:0<W := by unfold W;positivity
  let bin (e:Fin k→Bool):ℕ := ⌊|x e-y|/W⌋₊
  let S : Finset ℕ := univ.image bin
  let F (e:Fin k→Bool) := exp (-|x e-y|^2/(256*D))
  have bound (j:ℕ) : (∑ e∈univ.filter (fun e=>bin e=j),F e)≤
      128*D^(1/16:ℝ)*((j:ℝ)+1)*exp (-(j:ℝ)^2) := by
    let A := univ.filter (fun e=>bin e=j)
    let R := W*((j:ℝ)+1)
    have hR:1≤R := by
      have hs:1≤√D := by simpa using sqrt_le_sqrt hD
      unfold R W
      nlinarith [mul_le_mul hs (show (1:ℝ)≤(j:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by norm_num) (by positivity)]
    have hBox : A⊆(univ.filter (fun e=>x e∈Icc (y-R) (y+R)) : Finset (Fin k→Bool)) := by
      intro e he
      have hbin := (mem_filter.1 he).2
      have hh := Nat.lt_floor_add_one (|x e-y|/W)
      change |x e-y|/W<(bin e:ℝ)+1 at hh
      rw [hbin] at hh
      have hDist : |x e-y|≤R := by
        unfold R
        exact (div_lt_iff₀ hW).1 hh |>.le.trans_eq (by ring)
      have hAbs := abs_le.1 hDist
      exact mem_filter.2 ⟨mem_univ e,⟨by linarith [hAbs.1],by linarith [hAbs.2]⟩⟩
    have hCard := (show (A.card:ℝ)≤((univ.filter (fun e=>x e∈Icc (y-R) (y+R))).card:ℝ) by exact_mod_cast Finset.card_le_card hBox).trans
      (actual_spatial_group_count hρ hsmall hk x hx y R hR)
    have hCard' := hCard.trans (shell_count_power hD j)
    have hTerm (e:Fin k→Bool) (he:e∈A) : F e≤exp (-(j:ℝ)^2) := by
      have hbin := (mem_filter.1 he).2
      have h0 : 0≤|x e-y|/W := by positivity
      have hh := Nat.floor_le h0
      change (bin e:ℝ)≤|x e-y|/W at hh
      rw [hbin] at hh
      have hB := (le_div_iff₀ hW).1 hh
      have hSq := pow_le_pow_left₀ (by positivity :0≤(j:ℝ)*W) hB 2
      have hWW:W^2=256*D := by unfold W;rw [mul_pow,sq_sqrt hp.le];ring
      rw [mul_pow,hWW] at hSq
      unfold F
      apply exp_le_exp.mpr
      apply (div_le_iff₀ (by positivity :0<256*D)).2
      nlinarith
    change (∑ e∈A,F e)≤_
    calc
      _≤∑ _e∈A,exp (-(j:ℝ)^2) := sum_le_sum hTerm
      _≤_ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right hCard' (exp_nonneg _)
  change (∑ e∈univ,F e)≤_
  rw [←Finset.sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=bin) (fun e _=>mem_image_of_mem _ (mem_univ e)) F]
  calc
    _≤∑ j∈S,128*D^(1/16:ℝ)*((j:ℝ)+1)*exp (-(j:ℝ)^2) := sum_le_sum (fun j _=>bound j)
    _=128*D^(1/16:ℝ)*(∑ j∈S,((j:ℝ)+1)*exp (-(j:ℝ)^2)) := by rw [mul_sum];apply sum_congr rfl;intro j hj;ring
    _≤128*D^(1/16:ℝ)*4 := mul_le_mul_of_nonneg_left (actual_finite_shell_sum_bound S) (by positivity)
    _≤4096*D^(1/16:ℝ) := by linarith [rpow_nonneg hp.le (1/16:ℝ)]

end Caloric.Actual
