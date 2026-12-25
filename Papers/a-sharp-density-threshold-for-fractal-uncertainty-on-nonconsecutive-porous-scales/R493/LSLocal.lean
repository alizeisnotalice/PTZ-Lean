import R493.LSRemez
import R493.LSSelect
namespace R493.LS
open Set MeasureTheory Filter Polynomial Finset
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def interpolantFactor (γ:ℝ) (n:ℕ) : ℝ :=
  (n+1:ℝ)*(16*(n+1:ℝ)/γ)^n/n.factorial

def taylorPoly (f:ℝ→ℂ) (n:ℕ) (a b:ℝ) : Polynomial ℂ :=
  ∑ k ∈ range (n+1),
    C (((k.factorial:ℝ)⁻¹:ℝ) • iteratedDerivWithin k f (Icc a b) a) * (X-C (a:ℂ))^k

theorem taylorPoly_deg (f:ℝ→ℂ) (n:ℕ) (a b:ℝ) :
    (taylorPoly f n a b).natDegree≤n := by
  unfold taylorPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C,mul_one]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)

theorem taylorPoly_eval (f:ℝ→ℂ) (n:ℕ) (a b x:ℝ) :
    (taylorPoly f n a b).eval (x:ℂ)=taylorWithinEval f n (Icc a b) a x := by
  rw [taylorPoly,Polynomial.eval_finset_sum,taylor_within_apply]
  apply Finset.sum_congr rfl; intro k hk
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub]
  ring

theorem within_derivative {f:ℝ→ℂ} {a b:ℝ} (hab:a<b)
    (hf:ContDiff ℝ (↑(⊤:ℕ∞)) f) (k:ℕ) {x:ℝ} (hx:x∈Icc a b) :
    iteratedDerivWithin k f (Icc a b) x = iteratedDeriv k f x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDeriv_eq_iteratedFDeriv]
  have hfk : ContDiff ℝ (k:ℕ) f := hf.of_le (by exact_mod_cast (le_top : (k:ℕ∞) ≤ ⊤))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc hab) hfk.contDiffAt hx]

theorem taylorPoly_err {a b : ℝ} (hab:a<b) {f:ℝ→ℂ}
    (hf:ContDiff ℝ (↑(⊤:ℕ∞)) f) (n:ℕ) :
    ∀ x∈Icc a b, ‖f x-(taylorPoly f n a b).eval (x:ℂ)‖ ≤
      Real.sqrt (2/(b-a)*energy (Icc a b) (iteratedDeriv (n+1) f) +
        2*(b-a)*energy (Icc a b) (iteratedDeriv (n+2) f)) *
      (b-a)^(n+1)/n.factorial := by
  let I := Icc a b
  let g := iteratedDeriv (n+1) f
  let D := 2/(b-a)*energy I g+2*(b-a)*energy I (iteratedDeriv (n+2) f)
  have hba : 0<b-a := sub_pos.mpr hab
  have hD : 0≤D := by
    dsimp[D]
    exact add_nonneg (mul_nonneg (by positivity) (energy_nonneg _ _))
      (mul_nonneg (by positivity) (energy_nonneg _ _))
  have hc (x:ℝ) (hx:x∈I) : ‖iteratedDerivWithin (n+1) f I x‖≤Real.sqrt D := by
    rw [within_derivative hab hf (n+1) hx]
    have hnlt (j:ℕ) : (j:WithTop ℕ∞) < (↑(⊤:ℕ∞)) := by
      exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j)
    have hdg : Differentiable ℝ g := hf.differentiable_iteratedDeriv (n+1) (hnlt _)
    have hcg : Continuous (deriv g) := by
      dsimp [g]; rw [←iteratedDeriv_succ]
      exact hf.continuous_iteratedDeriv _ (hnlt _).le
    have H := local_sup_sq hab hdg hcg x hx
    dsimp [g] at H
    rw [←iteratedDeriv_succ] at H
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hD]; exact H)
  intro x hx
  rw [taylorPoly_eval]
  have hfn : ContDiffOn ℝ (n+1:ℕ) f (Icc a b) :=
    (hf.of_le (WithTop.coe_le_coe.mpr (le_top : ((n+1:ℕ):ℕ∞)≤⊤))).contDiffOn
  have hfn' : ContDiffOn ℝ ((n:WithTop ℕ∞)+1) f (Icc a b) := by exact_mod_cast hfn
  apply (taylor_mean_remainder_bound hab.le hfn' hx hc).trans
  gcongr
  · exact sub_nonneg.mpr hx.1
  · exact hx.2

/-- On each actual cell, control the whole square-integral using its thick
part and the genuine derivative energies. The coefficient will later be
absorbed globally via Bernstein, without a good/bad cell selection. -/
theorem local_cell_bound {a b γ:ℝ} (hab:a<b) (hγ:0<γ)
    (W:Set ℝ) (hW:MeasurableSet W) (hth:γ*(b-a)≤volume.real (W∩Icc a b))
    (f:ℝ→ℂ) (hf:ContDiff ℝ (↑(⊤:ℕ∞)) f) (n:ℕ) :
    energy (Icc a b) f ≤
      4*(interpolantFactor γ n)^2/γ * energy (W∩Icc a b) f +
      4*(interpolantFactor γ n+1)^2*((b-a)^(n+1)/(n.factorial:ℝ))^2 *
        (energy (Icc a b) (iteratedDeriv (n+1) f) +
         (b-a)^2*energy (Icc a b) (iteratedDeriv (n+2) f)) := by
  let I := Icc a b
  let ℓ := b-a
  let M0 := energy (W∩I) f
  let A := interpolantFactor γ n
  let D := (2/ℓ)*energy I (iteratedDeriv (n+1) f)+2*ℓ*energy I (iteratedDeriv (n+2) f)
  let T := Real.sqrt D * ℓ^(n+1)/(n.factorial:ℝ)
  let h := γ*ℓ/(8*((n+1:ℕ):ℝ))
  have hℓ : 0<ℓ := sub_pos.mpr hab
  have hM0 : 0≤M0 := energy_nonneg _ _
  have hD : 0≤D := by dsimp[D]; exact add_nonneg (mul_nonneg (by positivity)
    (energy_nonneg _ _)) (mul_nonneg (by positivity) (energy_nonneg _ _))
  have hA : 0≤A := by dsimp[A,interpolantFactor]; positivity
  have hT : 0≤T := by dsimp[T]; positivity
  have hh : 0<h := by dsimp[h]; positivity
  have hfac : (((n+1:ℕ):ℝ))*((2*ℓ/h)^n/(n.factorial:ℝ))=A := by
    dsimp[A,h,interpolantFactor]
    have he : 2*ℓ/(γ*ℓ/(8*(↑(n+1):ℝ))) = 16*(n+1:ℝ)/γ := by push_cast; field_simp; ring
    rw [he]; push_cast; ring
  let P := taylorPoly f n a b
  have he (x:ℝ) (hx:x∈I) : ‖f x-P.eval (x:ℂ)‖≤T := taylorPoly_err hab hf n x hx
  suffices H : ∀ M>M0, energy I f ≤ 4*A^2/γ*M+
      4*(A+1)^2*(ℓ^(n+1)/(n.factorial:ℝ))^2*(energy I (iteratedDeriv (n+1) f)+
      ℓ^2*energy I (iteratedDeriv (n+2) f)) by
    let B := 4*A^2/γ
    let C := 4*(A+1)^2*(ℓ^(n+1)/(n.factorial:ℝ))^2*(energy I (iteratedDeriv (n+1) f)+
      ℓ^2*energy I (iteratedDeriv (n+2) f))
    change energy I f≤B*M0+C
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ht := H (M0+ε/(B+1)) (lt_add_of_pos_right _ (div_pos hε (by dsimp[B]; positivity)))
    have hB : 0≤B := by dsimp[B]; positivity
    change energy I f≤B*(M0+ε/(B+1))+C at ht
    apply ht.trans
    have hε' : B*(ε/(B+1))≤ε := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<B+1)]
      nlinarith
    linarith
  intro M hM
  have hMp : 0<M := hM0.trans_lt hM
  obtain ⟨u,hu,huW,huV,huGap⟩ := good_nodes hab hγ hMp W hW hth f hf.continuous hM (n+1) (by omega)
  let V := Real.sqrt (2*M/(γ*ℓ))
  have hV : 0≤V := Real.sqrt_nonneg _
  have hv (i:Fin (n+1)) : ‖P.eval (u i:ℂ)‖≤V+T := by
    have htri : ‖P.eval (u i:ℂ)‖≤‖f (u i)‖+‖f (u i)-P.eval (u i:ℂ)‖ := by
      rw [norm_sub_rev (f (u i)) (P.eval (u i:ℂ)),add_comm]
      calc
        _ = ‖(P.eval (u i:ℂ)-f (u i))+f (u i)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    exact htri.trans (add_le_add (huV i) (he _ (huW i).2))
  have hp (x:ℝ) (hx:x∈I) : ‖P.eval (x:ℂ)‖≤A*(V+T) := by
    have H := poly_bound hab.le hh (add_nonneg hV hT) hu (fun i=>(huW i).2) huGap P
      (taylorPoly_deg f n a b) hv x hx
    rw [hfac] at H
    exact H
  have hpoint (x:ℝ) (hx:x∈I) : ‖f x‖^2≤2*A^2*V^2+2*(A+1)^2*T^2 := by
    have htri : ‖f x‖≤‖f x-P.eval (x:ℂ)‖+‖P.eval (x:ℂ)‖ := by
      calc
        _ = ‖(f x-P.eval (x:ℂ))+P.eval (x:ℂ)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hbound : ‖f x‖≤A*V+(A+1)*T := by linarith [htri.trans (add_le_add (he x hx) (hp x hx))]
    have H := pow_le_pow_left₀ (norm_nonneg (f x)) hbound 2
    nlinarith [sq_nonneg (A*V-(A+1)*T)]
  have hInt : (∫ x in I,‖f x‖^2) ≤ ∫ _ in I, (2*A^2*V^2+2*(A+1)^2*T^2) :=
    setIntegral_mono_on (hf.continuous.norm.pow 2).integrableOn_Icc
      continuous_const.integrableOn_Icc measurableSet_Icc hpoint
  rw [setIntegral_const,Real.volume_real_Icc,max_eq_left hℓ.le,smul_eq_mul] at hInt
  change energy I f≤ℓ*(2*A^2*V^2+2*(A+1)^2*T^2) at hInt
  have hV2 : V^2=2*M/(γ*ℓ) := Real.sq_sqrt (by positivity)
  have hT2 : T^2= D*(ℓ^(n+1)/(n.factorial:ℝ))^2 := by
    dsimp[T]; rw [div_pow,mul_pow,Real.sq_sqrt hD,div_pow]; ring
  rw [hV2,hT2] at hInt
  apply hInt.trans_eq
  dsimp[D]
  field_simp
  ring
end
end R493.LS
