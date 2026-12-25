import R506.PacketBounds
import R506.Targets

open MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace BigOperators
noncomputable section
namespace PTZ.R506
variable {d : ℕ}
local notation "V" => Spatial d
local notation "π" => Real.pi

def integrand (f g : V → ℂ) (x ξ y : V) : ℂ :=
  Complex.exp (((-2*π*⟪y,ξ⟫_ℝ : ℝ):ℂ)*Complex.I) *
   f (x+(1/2:ℝ) • y) * conj (g (x-(1/2:ℝ) • y))

theorem packet_integrable_integrand (a b c e x ξ : V) :
    Integrable (integrand (packet a b) (packet c e) x ξ) := by
  rw [← (measurePreserving_add_right (volume : Measure V) (a-c)).integrable_comp_emb
    (MeasurableEquiv.addRight (a-c)).measurableEmbedding]
  change Integrable (fun t : V => Complex.exp (((-2*π*⟪t+(a-c),ξ⟫_ℝ:ℝ):ℂ)*Complex.I) *
    packet a b (x+(1/2:ℝ) • (t+(a-c))) * conj (packet c e (x-(1/2:ℝ) • (t+(a-c)))))
  simp_rw [shifted_integrand]
  apply Integrable.const_mul
  simp_rw [← Complex.exp_add]
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (π:ℂ)/2) (by simpa using half_pos Real.pi_pos)
    (-2*(π:ℂ)*Complex.I) (ξ - (1/2:ℝ) • (b+e))
  convert h using 2 with t
  congr 1; push_cast; rw [real_inner_comm t]; ring

def packetSum {ι : Type*} [Fintype ι] (l : ι → ℝ) (a b : ι → V) (t : V) : ℂ :=
  ∑ i, (l i:ℂ)*packet (a i) (b i) t

theorem kernel_expand {ι : Type*} [Fintype ι] (l : ι → ℝ)
    (a b : ι → V) (x ξ y : V) :
    integrand (packetSum l a b) (packetSum l a b) x ξ y =
    ∑ i, ∑ j, ((l i:ℂ)*(l j:ℂ)) * integrand (packet (a i) (b i)) (packet (a j) (b j)) x ξ y := by
  simp only [integrand,packetSum,map_sum,map_mul,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Finite bilinear expansion for the genuine diagonal Wigner integral. Assumes
no integrability hypothesis on kernels: Gaussian decay is proved. -/
theorem wigner_sum {ι : Type*} [Fintype ι] (l : ι → ℝ) (a b : ι → V) (x ξ : V) :
    wigner (packetSum l a b) (packetSum l a b) x ξ =
    ∑ i, ∑ j, ((l i:ℂ)*(l j:ℂ)) * wigner (packet (a i) (b i)) (packet (a j) (b j)) x ξ := by
  change (∫ y, integrand _ _ x ξ y) = _
  simp_rw [kernel_expand]
  have hg (i j : ι) : Integrable (fun y => ((l i:ℂ)*(l j:ℂ)) *
      integrand (packet (a i) (b i)) (packet (a j) (b j)) x ξ y) :=
    (packet_integrable_integrand _ _ _ _ _ _).const_mul _
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hg i j))]
  apply Finset.sum_congr rfl; intro i _
  rw [integral_finset_sum _ (fun j _ => hg i j)]
  simp only [integral_const_mul]; rfl

/-- Phase-space coordinate projections are continuous; in particular passing
to compact-ball integrals does not require an unproved boundedness witness. -/
theorem continuous_posProj : Continuous (@posProj d) := by
  unfold posProj
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin d => ℝ)).comp
  exact continuous_pi fun _ => continuous_apply _

theorem continuous_freqProj : Continuous (@freqProj d) := by
  unfold freqProj
  apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin d => ℝ)).comp
  exact continuous_pi fun _ => continuous_apply _

end PTZ.R506
