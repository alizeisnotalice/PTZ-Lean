import R506.SignedNumerator
import Mathlib.MeasureTheory.Function.L2Space
open MeasureTheory Complex
open scoped BigOperators
noncomputable section
namespace PTZ.R506
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => Phase d

def pktMass (d:ℕ) : ℝ := (1/2:ℝ)^((d:ℝ)/2)
theorem pktMass_pos (d:ℕ) : 0<pktMass d := Real.rpow_pos_of_pos (by norm_num) _

theorem packet_cont (a b:Spatial d) : Continuous (packet a b) := by
  unfold packet; fun_prop

theorem packet_L2 (a b:Spatial d) : MemLp (packet a b) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ((packet_cont _ _).aestronglyMeasurable)).mpr
  by_contra hn
  have he := packet_mass a b
  rw [integral_undef hn] at he
  exact (ne_of_lt (pktMass_pos d)) he

theorem psi_L2 (m:ι→V) (b:ℝ) (s:Signs ι) : MemLp (psi m b s) 2 volume := by
  apply memLp_finset_sum
  intro i _
  exact (packet_L2 _ _).const_mul _

private theorem sign_sq (s:Signs ι) (i:ι) : sign s i * sign s i = 1 := by
  cases h:s i <;> simp [sign,h]

theorem sign_square_mean (b:ℝ) (i j:Option ι) :
    (∑ s:Signs ι, weight s b i * weight s b j) =
      if i=j then (Fintype.card (Signs ι):ℝ) * (i.elim 1 (fun _=>b^2)) else 0 := by
  cases i with
  | none =>
    cases j with
    | none=>simp [weight]
    | some j=>simp [weight,← Finset.sum_mul,sum_sign]
  | some i =>
    cases j with
    | none=>simp [weight,← Finset.sum_mul,sum_sign]
    | some j=>
      by_cases h:i=j
      · subst j
        simp only [weight,if_pos rfl,Option.elim_some]
        simp_rw [show ∀s:Signs ι, (sign s i*b)*(sign s i*b) = b^2 by
          intro s; rw [show (sign s i*b)*(sign s i*b) = (sign s i * sign s i)*b^2 by ring,sign_sq,one_mul]]
        simp
      · simp only [weight,Option.some.injEq,h,if_false]
        simp_rw [show ∀s:Signs ι, (sign s i*b)*(sign s j*b) = (sign s i*sign s j)*b^2 by intro s; ring,
          ← Finset.sum_mul,sum_sign_pair_of_ne i j h,zero_mul]

theorem norm_sq_finite {α:Type*} [Fintype α] (l:α→ℝ) (v:α→ℂ) :
    ‖∑ i, (l i:ℂ)*v i‖^2 =
    ∑ i, ∑ j, (l i*l j)*( (v i).re*(v j).re + (v i).im*(v j).im) := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,Complex.mul_re,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _; ring

theorem pointwise_mass_mean (b:ℝ) (v:Option ι→ℂ) :
    (∑ s:Signs ι, ‖∑ i, (weight s b i:ℂ)*v i‖^2) =
      (Fintype.card (Signs ι):ℝ)*(‖v none‖^2+ ∑ i, b^2*‖v (some i)‖^2) := by
  simp_rw [norm_sq_finite]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s:=Finset.univ (α:=Signs ι)) (t:=Finset.univ (α:=Option ι)),
    ← Finset.sum_mul,sign_square_mean]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  simp only [Fintype.sum_option,Option.elim_none,Option.elim_some,mul_one,Complex.sq_norm,
    Complex.normSq_apply,Finset.mul_sum,mul_add,mul_assoc]
  ring

theorem integral_mass_mean (m:ι→V) (b:ℝ) :
    (∑ s:Signs ι, mass (psi m b s)) =
      (Fintype.card (Signs ι):ℝ)*pktMass d*(1+(Fintype.card ι:ℝ)*b^2) := by
  have h (s:Signs ι) := (memLp_two_iff_integrable_sq_norm (psi_L2 m b s).1).mp (psi_L2 m b s)
  unfold mass
  rw [← integral_finset_sum _ (fun s _=>h s)]
  change (∫ t:Spatial d, ∑ s:Signs ι, ‖∑ i, (weight s b i:ℂ)*
    packet (posProj (states m i)) (freqProj (states m i)) t‖^2) = _
  simp_rw [pointwise_mass_mean]
  have hp (i:Option ι) := (memLp_two_iff_integrable_sq_norm (packet_L2 (posProj (states m i))
    (freqProj (states m i))).1).mp (packet_L2 (posProj (states m i)) (freqProj (states m i)))
  rw [integral_const_mul,integral_add (hp none) (integrable_finset_sum _ (fun i _=>(hp (some i)).const_mul _)),
    integral_finset_sum _ (fun i _=>(hp (some i)).const_mul _)]
  simp only [integral_const_mul, packet_mass,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pktMass]
  ring
end PTZ.R506
