import R144.ActualCapacity

/-! Actual signed-charge capacitary embedding for arbitrary finite collections
of level sets. The real part of the true Drury evaluation is used; its
imaginary part follows by multiplication by I. -/
namespace R144.Actual
open Complex Set
open scoped BigOperators InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1200000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def signedWeight (f : DruryHilbert H) (w : Ball H→ℝ) (x : Ball H) : ℝ :=
  if 0≤(druryEval f x).re then w x else -w x

lemma signedWeight_abs (f : DruryHilbert H) (w : Ball H→ℝ) (x : Ball H) (hw : 0≤w x) :
    |signedWeight f w x|=w x := by
  unfold signedWeight
  split_ifs <;> simp [abs_of_nonneg hw]

lemma signedWeight_eval (f : DruryHilbert H) (w : Ball H→ℝ) (x : Ball H) :
    signedWeight f w x*(druryEval f x).re=w x*|(druryEval f x).re| := by
  unfold signedWeight
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]
    ring

lemma atomicInner_eval (S : Finset (Ball H)) (w : Ball H→ℝ) (f : DruryHilbert H) :
    (⟪atomicVector S w,f⟫_ℂ).re = ∑ x∈S,w x*(druryEval f x).re := by
  unfold atomicVector druryEval
  simp only [sum_inner,inner_smul_left,Complex.conj_ofReal,Complex.re_sum,Complex.re_ofReal_mul]

lemma atomicInner_upper {S T : Finset (Ball H)} {w v a b : Ball H→ℝ}
    (ha : ∀ x∈S,|a x|≤w x) (hb : ∀ y∈T,|b y|≤v y) :
    (⟪atomicVector S a,atomicVector T b⟫_ℂ).re≤∑ y∈T,v y*atomicPotential S w y := by
  rw [atomicInner_eval]
  simp_rw [atomicEval]
  unfold atomicPotential
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  have hxy : a x*b y≤w x*v y :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (ha x hx) (hb y hy) (abs_nonneg _) ((abs_nonneg _).trans (ha x hx)))
  calc
    a x*(b y*R x.val y.val) = (a x*b y)*R x.val y.val := by ring
    _ ≤ (w x*v y)*R x.val y.val := mul_le_mul_of_nonneg_right hxy (R_nonneg x.property y.property)
    _ = v y*(w x*R y.val x.val) := by rw [R_symm y.val x.val]; ring

lemma signedEnergy_le {S : Finset (Ball H)} {w : Ball H→ℝ}
    (hw : ∀ x∈S,0≤w x) (f : DruryHilbert H) :
    ‖atomicVector S (signedWeight f w)‖^2≤‖atomicVector S w‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),atomicEnergy S w]
  change (⟪atomicVector S (signedWeight f w),atomicVector S (signedWeight f w)⟫_ℂ).re≤_
  exact atomicInner_upper (fun x hx=>(signedWeight_abs f w x (hw x hx)).le)
    (fun x hx=>(signedWeight_abs f w x (hw x hx)).le)

/-- Exact norm-square expansion with each unordered off-diagonal pair
charged once according to the real order of the level indices. -/
lemma norm_sum_sq_ordered {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J : Finset ℤ) (g : ℤ→V) :
    ‖∑ j∈J,g j‖^2 = (∑ j∈J,‖g j‖^2)+
      2*∑ j∈J,∑ i∈J.filter (·<j),(⟪g i,g j⟫_ℂ).re := by
  classical
  induction J using Finset.induction_on_max with
  | h0 => simp
  | step j J hj ih =>
    have hn : j∉J := fun h=>lt_irrefl _ (hj j h)
    have hfilter : (insert j J).filter (·<j)=J := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl|hx,hh⟩
        · exact (lt_irrefl _ hh).elim
        · exact hx
      · intro hx
        exact ⟨Or.inr hx,hj _ hx⟩
    have hs : ∀ k∈J,(insert j J).filter (·<k)=J.filter (·<k) := by
      intro k hk
      rw [Finset.filter_insert,if_neg (not_lt.mpr (hj k hk).le)]
    rw [Finset.sum_insert hn,norm_add_sq (𝕜:=ℂ),ih,Finset.sum_insert hn,Finset.sum_insert hn,hfilter]
    have hsum : (∑ k∈J,∑ i∈(insert j J).filter (·<k),(⟪g i,g k⟫_ℂ).re) =
        ∑ k∈J,∑ i∈J.filter (·<k),(⟪g i,g k⟫_ℂ).re :=
      Finset.sum_congr rfl (fun k hk=>by rw [hs k hk])
    rw [hsum,inner_sum]
    simp only [RCLike.re_to_complex,Complex.re_sum]
    have he : (∑ i∈J,(⟪g j,g i⟫_ℂ).re) = ∑ i∈J,(⟪g i,g j⟫_ℂ).re :=
      Finset.sum_congr rfl (fun i hi=>inner_re_symm (𝕜:=ℂ) _ _)
    rw [he]
    ring

/-- Genuine Hilbert dyadic vector estimate, using the actual inner products. -/
lemma signed_dyadic_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J : Finset ℤ) (f : V) (g : ℤ→V) (c : ℤ→ℝ)
    (hc : ∀ j∈J,0≤c j)
    (hg : ∀ j∈J,‖g j‖^2≤c j)
    (hcross : ∀ i∈J,∀ j∈J,i<j → (⟪g i,g j⟫_ℂ).re≤1440*c j)
    (hlower : ∀ j∈J,(2:ℝ)^j*c j≤(⟪f,g j⟫_ℂ).re) :
    ∑ j∈J,(4:ℝ)^j*c j≤2881*‖f‖^2 := by
  let G := ∑ j∈J,((2:ℝ)^j:ℂ) • g j
  let S := ∑ j∈J,(4:ℝ)^j*c j
  have hS : 0≤S := Finset.sum_nonneg (fun j hj=>mul_nonneg (by positivity) (hc j hj))
  have hG : ‖G‖^2≤C_dyadic*S := by
    unfold G
    rw [norm_sum_sq_ordered]
    have hdiag : (∑ j∈J,‖((2:ℝ)^j:ℂ) • g j‖^2)≤S := by
      apply Finset.sum_le_sum
      intro j hj
      rw [norm_smul,←Complex.ofReal_zpow,Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_pow]
      have hp : ((2:ℝ)^j)^2=(4:ℝ)^j := by rw [pow_two,←mul_zpow]; norm_num
      rw [hp]
      exact mul_le_mul_of_nonneg_left (hg j hj) (by positivity)
    have hmix : (∑ j∈J,∑ i∈J.filter (·<j),
        (⟪((2:ℝ)^i:ℂ) • g i,((2:ℝ)^j:ℂ) • g j⟫_ℂ).re) ≤
        M_max*(∑ j∈J,(2:ℝ)^j*c j*∑ i∈J.filter (·<j),(2:ℝ)^i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      calc
        _ ≤ ∑ i∈J.filter (·<j),M_max*((2:ℝ)^j*c j*(2:ℝ)^i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := Finset.mem_filter.mp hi
          have hh := hcross i hi'.1 j hj hi'.2
          simp only [←Complex.ofReal_zpow,inner_smul_left,inner_smul_right,Complex.conj_ofReal,Complex.re_ofReal_mul]
          calc
            _ ≤ (2:ℝ)^j*((2:ℝ)^i*(1440*c j)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
            _ = _ := by unfold M_max; ring
        _ = _ := by rw [Finset.mul_sum,Finset.mul_sum]
    have h := norm_G_sq_bound J c hc
    change S+2*M_max*(∑ j∈J,(2:ℝ)^j*c j*∑ i∈J.filter (·<j),(2:ℝ)^i)≤C_dyadic*S at h
    linarith
  have hlow := S_le_re_inner_G J c f g hlower
  have hcs := (Complex.re_le_norm ⟪f,G⟫_ℂ).trans (norm_inner_le_norm f G)
  have hC : 0≤C_dyadic := by rw [C_dyadic_eq]; norm_num
  have hroot : ‖G‖≤Real.sqrt (C_dyadic*S) := (Real.le_sqrt (norm_nonneg _) (mul_nonneg hC hS)).mpr hG
  have hh := S_le_2881_mul_norm_sq hS (norm_nonneg f)
    (hlow.trans (hcs.trans (mul_le_mul_of_nonneg_left hroot (norm_nonneg f))))
  rw [C_dyadic_eq] at hh
  exact hh

/-- The paper's capacitary strong-type inequality for all finite families
of genuine level-set subsets, with the correct numerical coefficient.
Compact-probability capacity equals this hull capacity on compact E. -/
theorem actual_dyadic_capacity (J : Finset ℤ) (f : DruryHilbert H)
    (E : ℤ → Set (Ball H))
    (hE : ∀ j∈J,∀ x∈E j,(2:ℝ)^j≤|(druryEval f x).re|) :
    ∑ j∈J,(4:ℝ)^j*hullCapacity (E j)≤2881*‖f‖^2 := by
  classical
  have happrox : ∀ ε : ℝ,0<ε →
      ∑ j∈J,(4:ℝ)^j*hullCapacity (E j)≤2881*‖f‖^2+ε*∑ j∈J,(4:ℝ)^j := by
    intro ε hε
    have hex : ∀ j : ℤ,∃ (T : Finset (Ball H)) (w : Ball H→ℝ) (c : ℝ),
        (T:Set (Ball H))⊆E j ∧ (∀ z∈T,0≤w z) ∧ 0≤c ∧ hullCapacity (E j)≤c+ε ∧
        atomicMass T w=c ∧ ‖atomicVector T w‖^2=c ∧
        (∀ x : Ball H,atomicPotential T w x≤1440) := by
      intro j
      by_cases hne : (E j).Nonempty
      · obtain ⟨S,T,w,c,hS,hT,hw,hc,hc0,hm,hn,hEq,hmax⟩ :=
          finite_equilibrium_approx hne (show hullCapacity (E j)-ε<hullCapacity (E j) by linarith)
        exact ⟨T,w,c,(show (T:Set (Ball H))⊆(S:Set (Ball H)) from hT).trans hS,hw,hc0.le,by linarith,hm,hn,hmax⟩
      · refine ⟨∅,fun _=>0,0,by simp,by simp,by norm_num,?_,by simp [atomicMass],by simp [atomicVector],by simp [atomicPotential]⟩
        rw [hullCapacity,if_neg hne]
        linarith
    choose T w c hT hw hc hce hm hn hmax using hex
    let g : ℤ → DruryHilbert H := fun j=> atomicVector (T j) (signedWeight f (w j))
    have hg : ∀ j∈J,‖g j‖^2≤c j := fun j hj=>(signedEnergy_le (hw j) f).trans (hn j).le
    have hcross : ∀ i∈J,∀ j∈J,i<j → (⟪g i,g j⟫_ℂ).re≤1440*c j := by
      intro i hi j hj hij
      have hh := atomicInner_upper
        (fun x hx=>(signedWeight_abs f (w i) x (hw i x hx)).le)
        (fun x hx=>(signedWeight_abs f (w j) x (hw j x hx)).le)
      change (⟪g i,g j⟫_ℂ).re≤1440*c j
      refine hh.trans ?_
      calc
        _ ≤ ∑ y∈T j,w j y*1440 :=
          Finset.sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hmax i y) (hw j y hy))
        _ = 1440*atomicMass (T j) (w j) := by rw [atomicMass,Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
        _ = _ := by rw [hm j]
    have hlow : ∀ j∈J,(2:ℝ)^j*c j≤(⟪f,g j⟫_ℂ).re := by
      intro j hj
      rw [show (⟪f,g j⟫_ℂ).re=(⟪g j,f⟫_ℂ).re from inner_re_symm (𝕜:=ℂ) _ _]
      change _≤(⟪atomicVector (T j) (signedWeight f (w j)),f⟫_ℂ).re
      rw [atomicInner_eval]
      simp_rw [signedWeight_eval]
      rw [←hm j,atomicMass,Finset.mul_sum]
      exact Finset.sum_le_sum (fun x hx=>by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hE j hj x (hT j hx)) (hw j x hx))
    have hG := signed_dyadic_bound J f g c (fun j _=>hc j) hg hcross hlow
    calc
      _ ≤ ∑ j∈J,(4:ℝ)^j*(c j+ε) :=
        Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hce j) (by positivity))
      _ = (∑ j∈J,(4:ℝ)^j*c j)+ε*∑ j∈J,(4:ℝ)^j := by
        simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
      _ ≤ _ := add_le_add_right hG _
  let A0 : ℝ := ∑ j∈J,(4:ℝ)^j*hullCapacity (E j)
  let b : ℝ := ∑ j∈J,(4:ℝ)^j
  change A0 ≤ 2881*‖f‖^2
  by_contra hnot
  have hgap : 0 < A0 - 2881*‖f‖^2 := sub_pos.mpr (lt_of_not_ge hnot)
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _=>by positivity)
  let ε := (A0 - 2881*‖f‖^2)/(2*(b+1))
  have hε : 0<ε := div_pos hgap (by positivity)
  have hh := happrox ε hε
  have hsmall : ε*b < A0 - 2881*‖f‖^2 := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity : 0<2*(b+1))]
    nlinarith
  change A0≤2881*‖f‖^2+ε*b at hh
  linarith

end
end R144.Actual
