import R506.Mass
import R506.CompactSchwartz
open MeasureTheory Complex Set Filter Topology
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {d:ℕ} {α:Type*} [Fintype α]
local notation "V" => Spatial d
local notation "π" => Real.pi

def majorPair (a c y:V) : ℝ := Real.exp (-(π/2)*‖y-(a-c)‖^2)

theorem majorPair_integrable (a c:V) : Integrable (majorPair a c) := by
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=(π:ℂ)/2) (by simpa using half_pos Real.pi_pos) 0 (0:V)).norm
  have he : Integrable (fun t:V=>Real.exp (-(π/2)*‖t‖^2)) := by
    convert hg using 2 with t
    simp [Complex.norm_exp,← Complex.ofReal_pow] <;> ring
  exact ((measurePreserving_sub_right (volume : Measure V) (a-c)).integrable_comp_emb
    (MeasurableEquiv.subRight (a-c)).measurableEmbedding).mpr he

theorem majorPair_bound (a b c e x ξ y:V) :
    ‖integrand (packet a b) (packet c e) x ξ y‖ ≤ majorPair a c y := by
  let t:=y-(a-c)
  have hy : y=t+(a-c) := by dsimp [t]; abel
  conv_lhs => rw [hy]
  rw [integrand,shifted_integrand]
  simp only [norm_mul, Complex.norm_exp,envelope, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re,Complex.I_im,Complex.mul_im,zero_mul,mul_zero,add_zero,sub_zero,
    zero_sub, neg_zero, one_mul,mul_one,Complex.div_ofNat_re,Complex.div_ofNat_im, Complex.neg_re,
    Complex.neg_im,← Complex.ofReal_pow]
  change _ ≤ Real.exp (-(π/2)*‖t‖^2)
  have hp : Real.exp (-2*π*‖x-(1/2:ℝ) • (a+c)‖^2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (sq_nonneg _))
  rw [show Complex.re 2 = 2 from rfl, Real.exp_zero,one_mul]
  nlinarith [Real.exp_pos (-(π/2)*‖t‖^2),mul_le_mul_of_nonneg_right hp
    (Real.exp_pos (-(π/2)*‖t‖^2)).le]

def majorSum (l:α→ℝ) (a:α→V) (y:V) : ℝ :=
  ∑ i, ∑ j, |l i*l j| * majorPair (a i) (a j) y

theorem majorSum_integrable (l:α→ℝ) (a:α→V) : Integrable (majorSum l a) :=
  integrable_finset_sum _ (fun i _=> integrable_finset_sum _ (fun j _=>
    (majorPair_integrable (a i) (a j)).const_mul _))

theorem majorSum_bound (l:α→ℝ) (a b:α→V) (x ξ y:V) :
    ‖integrand (packetSum l a b) (packetSum l a b) x ξ y‖ ≤ majorSum l a y := by
  rw [kernel_expand]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro i _
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum; intro j _
  rw [norm_mul,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (majorPair_bound _ _ _ _ _ _ _) (abs_nonneg _)
end PTZ.R506
