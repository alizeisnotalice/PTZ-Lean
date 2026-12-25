import Gilbert.CoordinateCap
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
set_option maxHeartbeats 800000
/-- Fixed-dimension part of Theorem 1.2. A deterministic two-cell cut in each
coordinate suffices for finiteness, though not for the manuscript's sharp joint constant. -/
theorem equal_mass_log_bound {d n : ℕ} {p : ℝ} (hp : 1/2<p) (hp' : p<1)
    (hn : n ∈ equalMassCounts d p) : Real.log (n:ℝ) ≤ 1+(d:ℝ)^2 := by
  classical
  obtain ⟨h2,q,s,e,u,sc,units,unit,bal,test⟩ := equal_mass_reduction (by linarith) hn
  rw [←sc] at bal ⊢
  let N : ℝ := s.card
  let a := 1-p
  let b := N^(p-1)
  let z := fun i => e i-b • u
  let C := (2:ℝ)^(2*a)-1
  let f := 1-b^2+2*a*b^2
  have N1 : 1≤N := by dsimp [N]; exact_mod_cast (show 1≤s.card by omega)
  have NP : 0<N := lt_of_lt_of_le zero_lt_one N1
  have sp : 0<s.card := by omega
  have A : 0<a := sub_pos.mpr hp'
  have B : 0<b := Real.rpow_pos_of_pos NP _
  have B1 : b≤1 := Real.rpow_le_one_of_one_le_of_nonpos N1 (by dsimp only [a] at A; linarith)
  have vpos : 0≤1-b^2 := by nlinarith [sq_nonneg (1-b),mul_nonneg B.le (sub_nonneg.mpr B1)]
  have fp : 0<f := by dsimp only [f]; nlinarith [mul_pos A (sq_pos_of_pos B)]
  have cpos : 0≤C := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))
  obtain ⟨Z,E,H⟩ := centered_geometry s e u unit (by linarith) hp'.le sp units bal test
  change ∑ i ∈ s,z i=0 at Z
  change (∑ i ∈ s,‖z i‖^2) = N*(1-b^2) at E
  change ∀ i ∈ s, ‖z i‖^2 ≤ f at H
  have cc := coordinate_cap s z Z (C:=N^2*b^2*C) (by positivity) (fun t ht =>
    subset_variance s e u unit hp hp' sp bal test t ht)
  have lc : N*(1-b^2) ≤ (∑ i ∈ s,‖z i‖)*Real.sqrt f := by
    rw [←E,Finset.sum_mul]
    apply Finset.sum_le_sum; intro i hi
    rw [sq]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.le_sqrt (norm_nonneg _) fp.le).mpr (H i hi)
  have lc' := mul_self_le_mul_self (mul_nonneg NP.le vpos) lc
  rw [←sq,←sq,mul_pow,mul_pow,Real.sq_sqrt fp.le] at lc'
  have hh := lc'.trans (mul_le_mul_of_nonneg_right cc fp.le)
  have red : (1-b^2)^2 ≤ f*(d:ℝ)^2*b^2*C := by
    apply (mul_le_mul_left (sq_pos_of_pos NP)).mp
    convert hh using 1 <;> ring
  let U := 1/b^2 - 1
  have rep : U*b^2=1-b^2 := by dsimp only [U]; field_simp
  have fp2 : f=(U+2*a)*b^2 := by dsimp only [f]; rw [add_mul,rep]
  have UU : U^2 ≤ (U+2*a)*(d:ℝ)^2*C := by
    apply (mul_le_mul_right (sq_pos_of_pos (sq_pos_of_pos B))).mp
    rw [←mul_pow,rep]
    rw [fp2] at red
    convert red using 1 <;> ring
  have uk : U≤2*a+(d:ℝ)^2*C := by
    apply le_of_not_gt; intro bad
    have flag : (d:ℝ)^2*C<U-2*a := by linarith only [bad]
    have U0 : 0≤U := by linarith only [bad,A,mul_nonneg (sq_nonneg (d:ℝ)) cpos]
    have neg := mul_lt_mul_of_pos_left flag (show 0<U+2*a by linarith only [U0,A])
    nlinarith only [neg,UU,sq_nonneg a]
  have Cmax : C≤2*a := by
    have h := rpow_one_add_le_one_add_mul_self (s:=(1:ℝ)) (by norm_num) (show 0≤2*a by linarith) (show 2*a≤1 by dsimp only [a]; linarith)
    norm_num only [one_add_one_eq_two,mul_one] at h
    dsimp only [C]; linarith
  have powers : N^(2*a)=1/b^2 := by
    dsimp only [b,a]
    rw [show 2*(1-p)= -((p-1)*2) by ring,Real.rpow_neg NP.le,Real.rpow_mul NP.le,one_div,Real.rpow_two]
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos NP (2*a))
  rw [Real.log_rpow NP,powers] at hlog
  change 2*a*Real.log N ≤ U at hlog
  have hmono := mul_le_mul_of_nonneg_left Cmax (sq_nonneg (d:ℝ))
  apply (mul_le_mul_left (show 0<2*a by linarith)).mp
  change 2*a*Real.log N ≤ 2*a*(1+(d:ℝ)^2)
  nlinarith only [hlog,uk,hmono]

theorem equal_mass_counts_uniformly_bounded (d : ℕ) :
    ∃ M : ℕ, ∀ p ∈ Set.Ioo (1/2:ℝ) 1, ∀ n ∈ equalMassCounts d p, n≤M := by
  refine ⟨⌈Real.exp (1+(d:ℝ)^2)⌉₊,?_⟩
  intro p hp n hn
  have logbound := equal_mass_log_bound hp.1 hp.2 hn
  have h2 := (equal_mass_reduction (by linarith [hp.1] : 0<p) hn).1
  have N : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have h := Real.exp_le_exp.mpr logbound
  rw [Real.exp_log N] at h
  exact_mod_cast h.trans (Nat.le_ceil _)
end GS
