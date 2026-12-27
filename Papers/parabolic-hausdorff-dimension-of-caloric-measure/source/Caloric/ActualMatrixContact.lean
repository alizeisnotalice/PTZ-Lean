import Caloric.ContactJacobian
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-! Spectral positivity and exact AM--GM and exponential contact
Jacobian bounds. These apply to the actual Hessian once its symmetry,
quadratic constraint and physical derivative are proven. Draft. -/
noncomputable section
open scoped BigOperators
namespace Caloric.Actual
open Matrix Finset Real

theorem nonneg_prod_le_arith_power {ι : Type*} [Fintype ι] [Nonempty ι]
    (x : ι→ℝ) (hx : ∀ i,0≤x i) :
    ∏ i,x i≤((∑ i,x i)/(Fintype.card ι:ℝ))^(Fintype.card ι) := by
  let N := Fintype.card ι
  have hN : 0<(N:ℝ) := by exact_mod_cast Fintype.card_pos
  have hsum : (∑ _ : ι,(N:ℝ)⁻¹)=1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    unfold N at *
    exact mul_inv_cancel₀ hN.ne'
  have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : ι=>(N:ℝ)⁻¹) x
    (fun _ _=>inv_nonneg.mpr hN.le) hsum (fun i _=>hx i)
  have hs : ∑ i,(N:ℝ)⁻¹*x i=(∑ i,x i)/(N:ℝ) := by
    rw [←Finset.mul_sum,div_eq_mul_inv,mul_comm]
  rw [hs] at hgm
  have hpow := pow_le_pow_left₀ (Finset.prod_nonneg (fun i _=>
    Real.rpow_nonneg (hx i) _)) hgm N
  have he (i : ι) : (x i ^ ((N:ℝ)⁻¹))^N=x i := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (hx i),inv_mul_cancel₀ hN.ne',Real.rpow_one]
  rw [←Finset.prod_pow] at hpow
  simp_rw [he] at hpow
  exact hpow

/-- Exact determinant product corresponding to the true time factor
and spatial PSD matrix. This adds the intermediate AM--GM bound
required by literal Lemma 3 to the existing block identity. -/
theorem contact_psd_product_bound {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (hC : C.PosSemidef) (c f a : ℝ) (hc : 0≤c) (ha : 0<a)
    (htrace : c+C.trace=(n:ℝ)+1-f/a) :
    0≤c*C.det ∧
      c*C.det≤(1-f/((n+1:ℕ):ℝ)/a)^(n+1) ∧
      (1-f/((n+1:ℕ):ℝ)/a)^(n+1)≤exp (-f/a) := by
  let ev := hC.isHermitian.eigenvalues
  let x : Unit ⊕ Fin n→ℝ := Sum.elim (fun _=>c) ev
  have hx (i : Unit⊕Fin n) : 0≤x i := by
    cases i with
    | inl i => exact hc
    | inr i => exact hC.eigenvalues_nonneg i
  have hprod : ∏ i,x i=c*C.det := by
    rw [Fintype.prod_sum_type,hC.isHermitian.det_eq_prod_eigenvalues]
    simp [x,ev]
  have hsum : ∑ i,x i=c+C.trace := by
    rw [Fintype.sum_sum_type,hC.isHermitian.trace_eq_sum_eigenvalues]
    simp [x,ev]
  have hcard : Fintype.card (Unit⊕Fin n)=n+1 := by simp [Nat.add_comm]
  have hN : 0<((n+1:ℕ):ℝ) := by positivity
  have hgm := nonneg_prod_le_arith_power x hx
  rw [hprod,hsum,hcard,htrace] at hgm
  have he : ((n:ℝ)+1-f/a)/((n+1:ℕ):ℝ)=1-f/((n+1:ℕ):ℝ)/a := by
    push_cast
    field_simp [ha.ne',show (n:ℝ)+1≠0 by positivity]
  rw [he] at hgm
  have hmean : 0≤1-f/((n+1:ℕ):ℝ)/a := by
    rw [←he,←htrace,←hsum]
    exact div_nonneg (Finset.sum_nonneg (fun i _=>hx i)) hN.le
  refine ⟨mul_nonneg hc hC.det_nonneg,hgm,?_⟩
  have hexp : 1-f/((n+1:ℕ):ℝ)/a≤exp (-f/((n+1:ℕ):ℝ)/a) := by
    have hh := Real.add_one_le_exp (-f/((n+1:ℕ):ℝ)/a)
    simpa only [neg_div,sub_eq_add_neg,add_comm] using hh
  refine (pow_le_pow_left₀ hmean hexp (n+1)).trans_eq ?_
  rw [←Real.exp_nat_mul]
  congr 1
  field_simp [hN.ne',ha.ne']

end Caloric.Actual
