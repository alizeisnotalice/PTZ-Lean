import R163.ActualGenericFiber
import R163.ActualRealLineParam
import R163.ActualRealLinePoly
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.Algebra.MvPolynomial

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

theorem realLinePoly_coeff_continuous {n:ℕ} (c:RealCoords (n+1)) (P:MvPolynomial (Fin (n+1)) ℝ) (i:ℕ):
    Continuous (fun z:RealCoords n=>(realLinePoly c z P).coeff i) := by
  have hf:Continuous (fun z:RealCoords n=>realEmbed z):=continuous_pi (fun i=>Complex.continuous_ofReal.comp (continuous_apply i))
  have h := Complex.continuous_re.comp ((MvPolynomial.continuous_eval ((linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).coeff i)).comp hf)
  apply h.congr
  intro z
  have he:=congrArg (fun p:Polynomial ℂ=>p.coeff i) (realLinePoly_map c z P)
  simp only [Polynomial.coeff_map] at he
  change (MvPolynomial.eval (realEmbed z) ((linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).coeff i)).re=_
  rw [←he]
  rfl

theorem realLinePoly_exact_degree {n:ℕ} (c:RealCoords (n+1)) (P:MvPolynomial (Fin (n+1)) ℝ)
    (hc:∀ i,c i≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent (MvPolynomial.map Complex.ofRealHom P).totalDegree (MvPolynomial.map Complex.ofRealHom P))≠0) :
    ∃ a:ℝ,a≠0 ∧ ∀ z:RealCoords n,(realLinePoly c z P).natDegree=P.totalDegree ∧
      (realLinePoly c z P).leadingCoeff=a := by
  let F:=MvPolynomial.map Complex.ofRealHom P
  let a:= (realLinePoly c (0:RealCoords n) P).leadingCoeff
  have hdegF:F.totalDegree=P.totalDegree:=by
    unfold F
    unfold MvPolynomial.totalDegree
    rw [support_map_of_injective _ Complex.ofReal_injective]
  have htop' := linearElim_top hc htop
  have hLC :(linearElimHom c F).leadingCoeff=MvPolynomial.C (MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)):=htop'.2
  have hn:(linearElimHom c F).leadingCoeff≠0:=by rw [hLC];exact C_ne_zero.mpr htop
  have hlead:∀ z:RealCoords n, (realLinePoly c z P).natDegree=P.totalDegree ∧
    Complex.ofReal (realLinePoly c z P).leadingCoeff=MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F) := by
    intro z
    have hc':MvPolynomial.eval (realEmbed z) (linearElimHom c F).leadingCoeff≠0:=by rw [hLC,MvPolynomial.eval_C];exact htop
    have he:=realLinePoly_map c z P
    have hnd:=congrArg Polynomial.natDegree he
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hc',htop'.1,hdegF] at hnd
    have hle:=congrArg Polynomial.leadingCoeff he
    rw [Polynomial.leadingCoeff_map' Complex.ofReal_injective,Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hc',hLC,MvPolynomial.eval_C] at hle
    exact ⟨hnd,hle⟩
  refine ⟨a,?_,?_⟩
  · intro he
    have H:Complex.ofReal a=MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F):=(hlead 0).2
    rw [he,Complex.ofReal_zero] at H
    exact htop H.symm
  · intro z
    exact ⟨(hlead z).1,Complex.ofReal_injective ((hlead z).2.trans (hlead 0).2.symm)⟩

/-- Uniform local boundedness of all real roots in a coefficient-continuous
family of fixed degree and nonzero fixed leading coefficient. -/
theorem polynomial_family_roots_locally_bounded {X:Type*} [TopologicalSpace X]
    (p:X→Polynomial ℝ) (d:ℕ) (a:ℝ) (ha:a≠0)
    (hdegree:∀ z,(p z).natDegree=d) (hlead:∀ z,(p z).leadingCoeff=a)
    (hcoeff:∀ i,Continuous (fun z=>(p z).coeff i)) :
    ∀ z,∃ R:ℝ,∀ᶠ w in 𝓝 z,∀ t,(p w).eval t=0→t∈Icc (-R) R := by
  intro z
  let S:X→ℝ:=fun w=> (∑ i∈Finset.range d,‖(p w).coeff i‖)/‖a‖+1
  have hS:Continuous S:=by
    unfold S
    exact (continuous_finset_sum _ (fun i _=>(hcoeff i).norm)).div_const _ |>.add continuous_const
  refine ⟨S z+1,?_⟩
  have hh:∀ᶠ w in 𝓝 z,S w<S z+1:=hS.continuousAt.eventually_lt continuousAt_const (by linarith : S z<S z+1)
  filter_upwards [hh] with w hw t ht
  have hp:(p w)≠0:=by intro hn;exact ha (by rw [←hlead,hn,Polynomial.leadingCoeff_zero])
  have hroot:=Polynomial.IsRoot.norm_lt_cauchyBound hp (show (p w).IsRoot t from ht)
  have hC:((p w).cauchyBound:ℝ)≤S w := by
    unfold Polynomial.cauchyBound S
    push_cast
    rw [hdegree,hlead]
    gcongr
    change (↑((Finset.range d).sup (fun i=>‖(p w).coeff i‖₊):NNReal):ℝ)≤∑ i∈Finset.range d,((‖(p w).coeff i‖₊):ℝ)
    rw [←NNReal.coe_sum]
    exact_mod_cast (Finset.sup_le_iff.mpr (fun i hi=>Finset.single_le_sum (fun j _=>show (0:NNReal)≤‖(p w).coeff j‖₊ from zero_le _) hi) :
      (Finset.range d).sup (fun i=>‖(p w).coeff i‖₊)≤∑ i∈Finset.range d,‖(p w).coeff i‖₊)
  have hlt:‖t‖<S z+1:=(by exact_mod_cast hroot : ‖t‖<((p w).cauchyBound:ℝ)).trans_le (hC.trans hw.le)
  rw [Real.norm_eq_abs,abs_lt] at hlt
  exact ⟨hlt.1.le,hlt.2.le⟩

end
end R163.Actual
