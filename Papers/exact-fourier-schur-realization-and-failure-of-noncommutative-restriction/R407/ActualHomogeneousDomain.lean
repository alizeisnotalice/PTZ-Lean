import R407.ActualOrbitIso
import R407.ActualFieldEnergy
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
namespace R407
open MeasureTheory Filter Set Matrix Function
open scoped ENNReal Topology
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable {d:ℕ}{Γ:Type*}[Group Γ]

/-- Determinant normalization gives a positive-scale invariant selector.
Using the ordinary selector only on normalized matrices avoids needing
a different measurable transversal at every dilation. -/
def detNormalize (x:RealMat d):RealMat d:=Real.exp (Real.log |Matrix.det x| * (-(1/(d:ℝ)))) • x
lemma detNormalize_measurable :Measurable (detNormalize (d:=d)):=by
  unfold detNormalize
  exact (Real.measurable_exp.comp ((Real.measurable_log.comp (continuous_abs.measurable.comp (continuous_det_mat d).measurable)).mul measurable_const)).smul measurable_id
lemma detNormalize_nonsingular (x:RealMat d)(hx:x∈nonsingular d):detNormalize x∈nonsingular d:=by
  have hdet:Matrix.det x≠0:=hx
  have hc:0 < Real.exp (Real.log |Matrix.det x| * (-(1/(d:ℝ)))):=Real.exp_pos _
  change Matrix.det (detNormalize x)≠0
  unfold detNormalize
  rw [Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero (pow_ne_zero _ hc.ne') hdet
lemma matrixAction_smul (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(g:Γ)(r:ℝ)(x:RealMat d):
    matrixAction ρ g (r•x)=r•matrixAction ρ g x :=by
  ext i j
  change alphaAct (ρ g) (r•x) i j=(r•alphaAct (ρ g) x) i j
  unfold alphaAct
  rw [Matrix.mul_smul]
lemma detNormalize_action (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(g:Γ)(x:RealMat d):
    detNormalize (matrixAction ρ g x)=matrixAction ρ g (detNormalize x):=by
  unfold detNormalize
  rw [matrixAction_det,matrixAction_smul]

lemma detNormalize_smul {r:ℝ}(hr:0<r)(hd:0<d)(x:RealMat d)(hx:x∈nonsingular d):
    detNormalize (r•x)=detNormalize x:=by
  have hd0:0<(d:ℝ):=by exact_mod_cast hd
  have hx0:0 < |Matrix.det x| :=abs_pos.mpr hx
  have hdet:0 < |Matrix.det (r•x)|:=by
    rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_pow,abs_of_pos hr]
    exact mul_pos (pow_pos hr _) hx0
  unfold detNormalize
  rw [←Real.rpow_def_of_pos hdet,←Real.rpow_def_of_pos hx0]
  rw [Matrix.det_smul,Fintype.card_fin,abs_mul,abs_pow,abs_of_pos hr,Real.mul_rpow (pow_nonneg hr.le _) hx0.le,
    ←Real.rpow_natCast,←Real.rpow_mul hr.le]
  have he:(d:ℝ)*(-(1/(d:ℝ)))= -1:=by field_simp
  rw [he,Real.rpow_neg_one,smul_smul]
  congr 1
  field_simp

/-- The arbitrary closed-discrete faithful determinant-one action has
a Borel fundamental domain homogeneous under every positive dilation. -/
theorem homogeneous_matrix_transversal (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(hρ:Injective ρ)
    [DiscreteTopology (Set.range (matRep ρ))](hd:0<d):
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D⊆nonsingular d ∧
      (∀x∈nonsingular d,∃g:Γ,matrixAction ρ g x∈D) ∧
      (∀x∈D,∀g:Γ,matrixAction ρ g x∈D → g = 1) ∧
      (∀r:ℝ,0 < r → ∀ x:RealMat d, r•x∈D ↔ x∈D) :=by
  obtain ⟨E,hE,hEX,hC,hU⟩:=matrix_Borel_transversal ρ hρ
  let D:=nonsingular d∩detNormalize ⁻¹' E
  have hD:MeasurableSet D:=(measurableSet_det_ne d).inter (detNormalize_measurable hE)
  refine ⟨D,hD,inter_subset_left,?_,?_,?_⟩
  · intro x hx
    obtain ⟨g,hg⟩:=hC (detNormalize x) (detNormalize_nonsingular x hx)
    refine ⟨g,⟨?_,?_⟩⟩
    · change Matrix.det (matrixAction ρ g x)≠0
      rw [matrixAction_det];exact hx
    · change detNormalize (matrixAction ρ g x)∈E
      rwa [detNormalize_action]
  · intro x hx g h
    exact hU (detNormalize x) hx.2 g (by rw [←detNormalize_action];exact h.2)
  · intro r hr x
    have hn:(r•x∈nonsingular d)↔x∈nonsingular d:=by
      change Matrix.det (r•x)≠0↔Matrix.det x≠0
      rw [Matrix.det_smul,Fintype.card_fin,mul_ne_zero_iff]
      simp [pow_ne_zero _ hr.ne']
    constructor
    · intro hx
      exact ⟨hn.mp hx.1,by change detNormalize x∈E;rw [←detNormalize_smul hr hd x (hn.mp hx.1)];exact hx.2⟩
    · intro hx
      exact ⟨hn.mpr hx.1,by change detNormalize (r•x)∈E;rw [detNormalize_smul hr hd x hx.1];exact hx.2⟩

/-- Homogeneous actual dual transversal with exact positive measure and
canonical unique orbit disintegration, useful for physical narrowing. -/
theorem homogeneous_dual_domain (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)(hρ:Injective ρ)
    [Countable Γ][DiscreteTopology (Set.range (matRep ρ))](hd:0<d):
    ∃ D:Set (RealMat d),MeasurableSet D ∧ D⊆nonsingular d ∧ 0<(volume:Measure (RealMat d)) D ∧
      (∀x∈nonsingular d,∃! p:D×Γ,realDualAct ρ p.2 p.1.val=x) ∧
      (∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ x,h x ∂volume=∫⁻x in D,∑' g:Γ,h (realDualAct ρ g x) ∂volume) ∧
      (∀r:ℝ,0 < r → ∀ x:RealMat d, r•x∈D ↔ x∈D):=by
  let σ:=dualRep ρ
  letI:=dualRep_discrete ρ
  obtain ⟨D,hD,hDX,hC,hU,hHom⟩:=homogeneous_matrix_transversal σ (dualRep_injective ρ hρ) hd
  have hEq (g:Γ)(x:RealMat d):matrixAction σ g x=realDualAct ρ g x:=dualRep_act_eq ρ g x
  refine ⟨D,hD,hDX,actual_domain_positive σ D hD hDX hC hU,?_,?_,hHom⟩
  · intro x hx
    obtain ⟨g,hg⟩:=hC x hx
    let p:D×Γ:=(⟨matrixAction σ g x,hg⟩,g⁻¹)
    refine ⟨p,?_,?_⟩
    · dsimp [p]
      rw [←hEq,←matrixAction_mul,inv_mul_cancel,matrixAction_one]
    · rintro ⟨y,k⟩ hk
      rw [←hEq] at hk
      have h:=congrArg (matrixAction σ g) hk
      rw [←matrixAction_mul] at h
      have h':g*k=1:=hU y y.property (g*k) (h ▸ hg)
      have hkg:k=g⁻¹:=by
        have hh:=congrArg (fun z:Γ=>g⁻¹*z) h'
        simpa [←mul_assoc] using hh
      apply Prod.ext
      · apply Subtype.ext
        change (y:RealMat d)=matrixAction σ g x
        rwa [h',matrixAction_one] at h
      · exact hkg
  · intro h hh
    simp_rw [←hEq]
    exact actual_domain_disintegrate σ D hD hDX hC hU h hh

end
end R407
