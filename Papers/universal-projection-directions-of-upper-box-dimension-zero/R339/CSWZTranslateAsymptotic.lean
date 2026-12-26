import R339.CSWZTranslateSelect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma dyScale_neg_power_atTop {ε:ℝ}(hε:0<ε):Tendsto (fun J:ℕ=>(dyScale J)^(-ε)) atTop atTop:=by
  have hbase:1<(2:ℝ)^ε:=Real.one_lt_rpow (by norm_num) hε
  have he:(fun J:ℕ=>(dyScale J)^(-ε))=fun J:ℕ=>((2:ℝ)^ε)^J:=by
    funext J
    unfold dyScale
    rw [inv_pow,Real.rpow_neg (inv_nonneg.mpr (by positivity)),Real.inv_rpow (by positivity),inv_inv,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),mul_comm,Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast]
  rw [he]
  exact tendsto_pow_atTop_atTop_of_one_lt hbase
lemma dyScale_pos_power_zero {ε:ℝ}(hε:0<ε):Tendsto (fun J:ℕ=>(dyScale J)^ε) atTop (𝓝 0):=by
  simpa [baseScale] using baseScale_positive_power_tendsto (B:=1) (by norm_num) hε

lemma translate_failure_eventually (d:ℕ){t ε:ℝ}(he:0<ε)(hgap:0<(d:ℝ)-t-ε):
    ∀ᶠ J:ℕ in atTop,
      4*(dyScale J)^((d:ℝ)-t-ε)+(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε))<1:=by
  have h1:Tendsto (fun J:ℕ=>4*(dyScale J)^((d:ℝ)-t-ε)) atTop (𝓝 0):=by simpa using (dyScale_pos_power_zero hgap).const_mul 4
  have h2:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((d:ℝ)+1)/ε) 1 (by norm_num)).comp (dyScale_neg_power_atTop he)
  have h2':Tendsto (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))) atTop (𝓝 0):=by simpa [Function.comp_def] using h2.const_mul ((5:ℝ)^d*Real.exp (2*(Real.exp 1-1)))
  have hEq:(fun J:ℕ=>(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε)))=
      (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))):=by
    funext J
    have H:(-ε)*(((d:ℝ)+1)/ε)=-((d:ℝ)+1):=by field_simp [he.ne'];ring
    rw [←Real.rpow_mul (dyScale_pos J).le,H,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,neg_mul,one_mul]
    ring
  rw [←hEq] at h2'
  have H:=h1.add h2'
  rw [add_zero] at H
  exact H.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))

lemma dyScale_inv_nat (J:ℕ):(dyScale J)⁻¹=(2:ℝ)^J:=by unfold dyScale;rw [inv_pow,inv_inv]
lemma dyScale_nat_rpow (J d:ℕ):((2:ℝ)^J)^d=(dyScale J)^(-(d:ℝ)):=by rw [Real.rpow_neg (dyScale_pos J).le,Real.rpow_natCast,←inv_pow,dyScale_inv_nat]
lemma translate_test_card_bound (d J:ℕ):
    ((Finset.univ.product (latticeBox d ((2:ℤ)*(2:ℤ)^J)):Finset (Fin (J+1)×Lattice d)).card:ℝ)≤
      (5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1)):=by
  have hProd:((Finset.univ.product (latticeBox d ((2:ℤ)*(2:ℤ)^J)):Finset (Fin (J+1)×Lattice d)).card)=(Finset.univ:Finset (Fin (J+1))).card*(latticeBox d ((2:ℤ)*(2:ℤ)^J)).card:=Finset.card_product _ _
  rw [hProd,Finset.card_univ,Fintype.card_fin,latticeBox_card (by positivity)]
  have hJ:J+1≤(2:ℕ)^J:=Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num:1<2))
  have hQ:1≤(2:ℕ)^J:=Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hL:(2*((2:ℤ)*(2:ℤ)^J)+1).toNat≤5*(2:ℕ)^J:=by
    have he: (2*((2:ℤ)*(2:ℤ)^J)+1).toNat=4*(2:ℕ)^J+1:=by
      rw [show (2*((2:ℤ)*(2:ℤ)^J)+1)=((4*(2:ℕ)^J+1:ℕ):ℤ) by push_cast;ring]
      exact Int.toNat_natCast _
    rw [he]
    omega
  have H:(J+1)*((2*((2:ℤ)*(2:ℤ)^J)+1).toNat)^d≤(2^J)*((5*2^J)^d):=Nat.mul_le_mul hJ (Nat.pow_le_pow_left hL _)
  refine (show _≤((2:ℝ)^J)*((5*(2:ℝ)^J)^d) by exact_mod_cast H).trans_eq ?_
  rw [mul_pow,show -((d:ℝ)+1)=(-(d:ℝ))+(-1) by ring,Real.rpow_add (dyScale_pos J),←dyScale_nat_rpow J d,Real.rpow_neg_one,dyScale_inv_nat]
  ring
end
end R339.CSWZ
