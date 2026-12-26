import R144.ActualRComparison

namespace R144.Actual
open Complex Set
open scoped BigOperators ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def rAtomicVector (S:Finset (Ball H)) (a:Ball H→ℂ):RealKernelHilbert H:=
  ∑ x∈S,a x•rKernelVector x

lemma rAtomicInner_eval (S:Finset (Ball H)) (a:Ball H→ℂ) (f:RealKernelHilbert H):
    (⟪rAtomicVector S a,f⟫_ℂ).re=∑ x∈S,(conj (a x)*rKernelEval f x).re:=by
  unfold rAtomicVector rKernelEval
  simp [sum_inner,inner_smul_left,Complex.re_sum]

lemma rAtomicInner_upper {S T:Finset (Ball H)} {a b:Ball H→ℂ} {w v:Ball H→ℝ}
    (ha:∀ x∈S,‖a x‖≤w x) (hb:∀ y∈T,‖b y‖≤v y):
    (⟪rAtomicVector S a,rAtomicVector T b⟫_ℂ).re≤
      ∑ y∈T,v y*atomicPotential S w y:=by
  unfold rAtomicVector atomicPotential
  simp only [sum_inner,inner_smul_left,inner_sum,inner_smul_right,rKernelVector_inner,
    Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  apply Finset.sum_le_sum
  intro x hx
  have hR:=R_nonneg x.property y.property
  calc
    _≤‖conj (a x)*(b y*RK x y)‖:=by
      rw [mul_left_comm (b y) (conj (a x))]
      exact Complex.re_le_norm _
    _=‖a x‖*‖b y‖*R x.val y.val:=by
      rw [norm_mul,norm_mul,Complex.norm_conj,RK,Complex.norm_real,Real.norm_of_nonneg hR,mul_assoc]
    _≤w x*v y*R x.val y.val:=mul_le_mul_of_nonneg_right
      (mul_le_mul (ha x hx) (hb y hy) (norm_nonneg _) ((norm_nonneg _).trans (ha x hx))) hR
    _=_:=by rw [R_symm x.val y.val];ring

def rPhase (f:RealKernelHilbert H) (x:Ball H):ℂ:=rKernelEval f x/(‖rKernelEval f x‖:ℂ)

lemma rPhase_norm_le_one (f:RealKernelHilbert H) (x:Ball H):‖rPhase f x‖≤1:=by
  unfold rPhase
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self_le_one _

lemma rPhase_eval (f:RealKernelHilbert H) (x:Ball H):
    (conj (rPhase f x)*rKernelEval f x).re=‖rKernelEval f x‖:=by
  let z:=rKernelEval f x
  change (conj (z/(‖z‖:ℂ))*z).re=‖z‖
  by_cases hz:z=0
  · simp [hz]
  have hnorm:0<‖z‖:=norm_pos_iff.mpr hz
  rw [map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,mul_comm (conj z) z,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    ←Complex.ofReal_div,Complex.ofReal_re]
  field_simp [hnorm.ne'] <;> ring

def phaseWeight (f:RealKernelHilbert H) (w:Ball H→ℝ) (x:Ball H):ℂ:=(w x:ℂ)*rPhase f x

lemma phaseWeight_norm (f:RealKernelHilbert H) {w:Ball H→ℝ} (x:Ball H) (hw:0≤w x):
    ‖phaseWeight f w x‖≤w x:=by
  unfold phaseWeight
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
  have H:=mul_le_mul_of_nonneg_left (rPhase_norm_le_one f x) hw
  simpa using H

lemma phaseWeight_eval (f:RealKernelHilbert H) (w:Ball H→ℝ) (x:Ball H):
    (conj (phaseWeight f w x)*rKernelEval f x).re=w x*‖rKernelEval f x‖:=by
  unfold phaseWeight
  rw [map_mul,Complex.conj_ofReal,mul_assoc,Complex.re_ofReal_mul,rPhase_eval]

lemma rAtomicPhase_energy {S:Finset (Ball H)} {w:Ball H→ℝ} (hw:∀ x∈S,0≤w x)
    (f:RealKernelHilbert H):
    ‖rAtomicVector S (phaseWeight f w)‖^2≤‖atomicVector S w‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),atomicEnergy]
  exact rAtomicInner_upper (fun x hx=>phaseWeight_norm f x (hw x hx))
    (fun x hx=>phaseWeight_norm f x (hw x hx))

theorem actual_r_dyadic_hull (J:Finset ℤ) (f:RealKernelHilbert H)
    (E:ℤ→Set (Ball H)) (hE:∀ j∈J,∀ x∈E j,(2:ℝ)^j≤‖rKernelEval f x‖):
    ∑ j∈J,(4:ℝ)^j*hullCapacity (E j)≤2881*‖f‖^2:=by
  classical
  have happrox:∀ ε:ℝ,0<ε→
      ∑ j∈J,(4:ℝ)^j*hullCapacity (E j)≤2881*‖f‖^2+ε*∑ j∈J,(4:ℝ)^j:=by
    intro ε hε
    have hex:∀ j:ℤ,∃ (T:Finset (Ball H)) (w:Ball H→ℝ) (c:ℝ),
        (T:Set (Ball H))⊆E j ∧ (∀ z∈T,0≤w z) ∧ 0≤c ∧ hullCapacity (E j)≤c+ε ∧
        atomicMass T w=c ∧ ‖atomicVector T w‖^2=c ∧
        (∀ x:Ball H,atomicPotential T w x≤1440):=by
      intro j
      by_cases hne:(E j).Nonempty
      · obtain ⟨S,T,w,c,hS,hT,hw,hc,hc0,hm,hn,hEq,hmax⟩:=
          finite_equilibrium_approx hne (show hullCapacity (E j)-ε<hullCapacity (E j) by linarith)
        exact ⟨T,w,c,(show (T:Set (Ball H))⊆(S:Set (Ball H)) from hT).trans hS,hw,hc0.le,by linarith,hm,hn,hmax⟩
      · refine ⟨∅,fun _=>0,0,by simp,by simp,by norm_num,?_,by simp [atomicMass],by simp [atomicVector],by simp [atomicPotential]⟩
        rw [hullCapacity,if_neg hne]
        linarith
    choose T w c hT hw hc hce hm hn hmax using hex
    let g:ℤ→RealKernelHilbert H:=fun j=>rAtomicVector (T j) (phaseWeight f (w j))
    have hg:∀ j∈J,‖g j‖^2≤c j:=fun j hj=>(rAtomicPhase_energy (hw j) f).trans (hn j).le
    have hcross:∀ i∈J,∀ j∈J,i<j→(⟪g i,g j⟫_ℂ).re≤1440*c j:=by
      intro i hi j hj hij
      have hh:=rAtomicInner_upper
        (fun x hx=>phaseWeight_norm f x (hw i x hx))
        (fun x hx=>phaseWeight_norm f x (hw j x hx))
      refine hh.trans ?_
      calc
        _≤∑ y∈T j,w j y*1440:=
          Finset.sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hmax i y) (hw j y hy))
        _=1440*atomicMass (T j) (w j):=by rw [atomicMass,Finset.mul_sum];exact Finset.sum_congr rfl (fun _ _=>by ring)
        _=_:=by rw [hm j]
    have hlow:∀ j∈J,(2:ℝ)^j*c j≤(⟪f,g j⟫_ℂ).re:=by
      intro j hj
      rw [show (⟪f,g j⟫_ℂ).re=(⟪g j,f⟫_ℂ).re from inner_re_symm (𝕜:=ℂ) _ _]
      change _≤(⟪rAtomicVector (T j) (phaseWeight f (w j)),f⟫_ℂ).re
      rw [rAtomicInner_eval]
      simp_rw [phaseWeight_eval]
      rw [←hm j,atomicMass,Finset.mul_sum]
      exact Finset.sum_le_sum (fun x hx=>by rw [mul_comm];exact mul_le_mul_of_nonneg_left (hE j hj x (hT j hx)) (hw j x hx))
    have hG:=signed_dyadic_bound J f g c (fun j _=>hc j) hg hcross hlow
    calc
      _≤∑ j∈J,(4:ℝ)^j*(c j+ε):=
        Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_left (hce j) (by positivity))
      _=(∑ j∈J,(4:ℝ)^j*c j)+ε*∑ j∈J,(4:ℝ)^j:=by
        simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
      _≤_:=add_le_add_right hG _
  let A:ℝ:=∑ j∈J,(4:ℝ)^j*hullCapacity (E j)
  let B:ℝ:=∑ j∈J,(4:ℝ)^j
  change A≤2881*‖f‖^2
  by_contra hnot
  have hgap:0<A-2881*‖f‖^2:=sub_pos.mpr (lt_of_not_ge hnot)
  have hb:0≤B:=Finset.sum_nonneg (fun _ _=>by positivity)
  let ε:ℝ:=(A-2881*‖f‖^2)/(2*(B+1))
  have hε:0<ε:=div_pos hgap (by positivity)
  have H:=happrox ε hε
  have he:ε*B<A-2881*‖f‖^2:=by
    dsimp [ε]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  change A≤2881*‖f‖^2+ε*B at H
  linarith

variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]

/-- Literal public Proposition 5.1: complex R RKHS, absolute level sets,
arbitrary finite integer family of compact subsets, exact 2881. -/
theorem actual_r_strong_capacity (J:Finset ℤ) (f:RealKernelHilbert H)
    (E:ℤ→Set (Ball H)) (hcompact:∀ j∈J,IsCompact (E j))
    (hE:∀ j∈J,∀ x∈E j,(2:ℝ)^j≤‖rKernelEval f x‖):
    ∑ j∈J,(4:ℝ)^j*probabilityCapacity (E j)≤2881*‖f‖^2:=by
  refine le_trans ?_ (actual_r_dyadic_hull J f E hE)
  apply Finset.sum_le_sum
  intro j hj
  rw [actual_capacity_eq_hull (hcompact j hj)]

end
end R144.Actual
