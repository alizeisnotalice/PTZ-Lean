import R163.ActualLinearNormalization

namespace R163.Actual
open Set MvPolynomial Polynomial Ideal RingHom
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Linear Noether normalization, all coefficient rows real. This is the
algebraic statement before the geometric projection and dimension checks. -/
theorem exists_real_linear_integral_inj {n : ℕ} (I : Ideal (CoordRing n)) (hi : I≠⊤) :
    ∃ s≤n, ∃ (g : CoordRing s →ₐ[ℂ] (CoordRing n ⧸ I)) (M : Fin s→RealCoords n),
      Function.Injective g ∧ g.IsIntegral ∧
      ∀ i, g (MvPolynomial.X i)=Ideal.Quotient.mk I (realLinearForm (M i)) := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,Ideal.Quotient.mkₐ ℂ I,fun i=>Fin.elim0 i,?_,
      isIntegral_of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ I),fun i=>Fin.elim0 i⟩
    intro a b hab
    rw [Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq] at hab
    by_contra neq
    have eq := MvPolynomial.eq_C_of_isEmpty (a-b)
    have ne : MvPolynomial.coeff 0 (a-b)≠0 := by
      intro h; apply sub_ne_zero_of_ne neq; rw [eq,h,map_zero]
    obtain ⟨c,_,eqr⟩ := isUnit_iff_exists.mp ne.isUnit
    have hone : c•(a-b)=1 := by
      rw [MvPolynomial.smul_eq_C_mul,eq,←RingHom.map_mul,eqr,MvPolynomial.C_1]
    exact hi ((Ideal.eq_top_iff_one I).mpr (hone ▸ I.smul_of_tower_mem c hab))
  | succ n ih =>
    by_cases hz : I=0
    · have hj := (Ideal.Quotient.mk_bijective_iff_eq_bot I).mpr hz
      refine ⟨n+1,le_rfl,Ideal.Quotient.mkₐ ℂ I,fun i j=>if j=i then 1 else 0,hj.1,
        isIntegral_of_surjective _ hj.2,?_⟩
      intro i
      rw [realLinearForm_basis]
      rfl
    obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hpn
    let f := linearElimStep I c (hc 0)
    let φ := Ideal.kerLiftAlg f
    have hfi : f.IsIntegral := linearElimStep_integral hp hc htop
    haveI := Ideal.Quotient.nontrivial hi
    obtain ⟨s,hs,g,M,hgi,hgint,hM⟩ := ih (RingHom.ker f) (RingHom.ker_ne_top f)
    have hcomp : φ.comp (Ideal.Quotient.mkₐ ℂ (RingHom.ker f))=f := by
      apply AlgHom.ext
      intro a
      simp [φ,Ideal.kerLiftAlg_mk]
    have hφinj : Function.Injective φ := Ideal.kerLiftAlg_injective f
    have hφint : φ.IsIntegral := by
      have hcint : (φ.comp (Ideal.Quotient.mkₐ ℂ (RingHom.ker f))).IsIntegral := by rw [hcomp]; exact hfi
      exact hcint.tower_top (Ideal.Quotient.mkₐ ℂ (RingHom.ker f)).toRingHom φ.toRingHom
    have hj : Function.Injective (φ.comp g) := hφinj.comp hgi
    have hjint : (φ.comp g).IsIntegral := hgint.trans g.toRingHom φ.toRingHom hφint
    refine ⟨s,by omega,φ.comp g,fun i=>elimLiftRow c (M i),hj,hjint,?_⟩
    intro i
    rw [AlgHom.comp_apply,hM]
    change φ ((Ideal.Quotient.mkₐ ℂ (RingHom.ker f)) (realLinearForm (M i)))=_
    rw [←AlgHom.comp_apply,hcomp]
    exact linearElimStep_form I c (hc 0) (M i)


end
end R163.Actual
