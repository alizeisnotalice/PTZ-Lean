import R366.SubcriticalAmbiguity
import R366.ActualDensityRegimes
namespace R366
open Set Complex MeasureTheory
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 650000

def timeFrequencyComplex (x y:ℝ):ℂ:=x-I*y

def physicalIndexEquiv:Z2≃Z2 where
  toFun:=fun k=>(-k.2,k.1)
  invFun:=fun k=>(k.2,-k.1)
  left_inv:=by intro k;simp
  right_inv:=by intro k;simp

lemma timeFrequency_p_nezero {a b c d:ℝ}(hdet:a*d-b*c≠0):
    timeFrequencyComplex a c≠0:=by
  intro h
  have ha:=congrArg Complex.re h
  have hc:=congrArg Complex.im h
  simp [timeFrequencyComplex,mul_re,mul_im] at ha hc
  apply hdet
  rw[ha,hc,mul_zero,zero_mul,sub_zero]

lemma complex_lattice_im {a b c d:ℝ}(hp:timeFrequencyComplex a c≠0):
    (timeFrequencyComplex b d/timeFrequencyComplex a c).im = -(a*d-b*c)/‖timeFrequencyComplex a c‖^2 :=by
  rw [Complex.div_im,Complex.sq_norm]
  unfold timeFrequencyComplex
  simp [mul_re,mul_im]
  ring

lemma latticeSamples_complex_identity {a b c d:ℝ}
    (hp:timeFrequencyComplex a c≠0):
    latticeSamples 1 one_gamma_positive (planeMatrix a b c d)=
      fun f k=>complexLatticeSamples (timeFrequencyComplex a c)
        (timeFrequencyComplex b d/timeFrequencyComplex a c) f (physicalIndexEquiv k):=by
  funext f k
  let p:=timeFrequencyComplex a c
  let q:=timeFrequencyComplex b d
  let τ:=q/p
  have hP:p*latticePoint τ (physicalIndexEquiv k)=
      timeFrequencyComplex (a*(-k.2:ℤ)+b*(k.1:ℤ)) (c*(-k.2:ℤ)+d*(k.1:ℤ)):=by
    unfold latticePoint physicalIndexEquiv
    dsimp[τ,p,q]
    have H:timeFrequencyComplex a c≠0:=hp
    push_cast
    field_simp [H]
    unfold timeFrequencyComplex
    push_cast
    ring
  change latticeSamples 1 one_gamma_positive (planeMatrix a b c d) f k=
    inner ℂ (realGaborAtom 1 one_gamma_positive (p*latticePoint τ (physicalIndexEquiv k)).re
      (-(p*latticePoint τ (physicalIndexEquiv k)).im)) f
  rw [hP]
  simp [latticeSamples,latticeIndex,planeMatrix,timeFrequencyComplex,mul_re,mul_im]

lemma subcritical_negative_det {a b c d:ℝ}(hdet:a*d-b*c<0)(hvol:-(a*d-b*c)<1):
    let U:=uniquenessSet (latticeSamples 1 one_gamma_positive (planeMatrix a b c d))
    Dense U ∧ IsGδ U ∧ Dense Uᶜ ∧ IsMeagre Uᶜ :=by
  let p:=timeFrequencyComplex a c
  let q:=timeFrequencyComplex b d
  let τ:=q/p
  have hp:p≠0:=timeFrequency_p_nezero hdet.ne
  have hτeq:τ.im=-(a*d-b*c)/‖p‖^2:=complex_lattice_im hp
  have hτ:0<τ.im:=by rw [hτeq];exact div_pos (neg_pos.mpr hdet) (sq_pos_of_pos (norm_pos_iff.mpr hp))
  have hA:latticeGaussGrowth p<latticeWeight τ:=by
    unfold latticeGaussGrowth latticeWeight
    apply (lt_div_iff₀ (by positivity : 0<2*τ.im)).mpr
    have hP:‖p‖^2≠0:=pow_ne_zero _ (norm_ne_zero_iff.mpr hp)
    have he:‖p‖^2*τ.im=-(a*d-b*c):=by rw [hτeq];field_simp
    calc
      _=Real.pi*(‖p‖^2*τ.im):=by ring
      _<Real.pi:=by rw [he];simpa only [mul_one] using mul_lt_mul_of_pos_left hvol Real.pi_pos

  have H:=complexLattice_subcritical_full hp hτ hA
  change Dense (uniquenessSet (latticeSamples 1 one_gamma_positive (planeMatrix a b c d))) ∧
    IsGδ (uniquenessSet (latticeSamples 1 one_gamma_positive (planeMatrix a b c d))) ∧
    Dense (uniquenessSet (latticeSamples 1 one_gamma_positive (planeMatrix a b c d)))ᶜ ∧
    IsMeagre (uniquenessSet (latticeSamples 1 one_gamma_positive (planeMatrix a b c d)))ᶜ
  rw [latticeSamples_complex_identity hp,uniqueness_reindex]
  exact H

lemma subcritical_lattice_unit_window {a b c d:ℝ}(hn: a*d-b*c≠0)(hvol:|a*d-b*c|<1):
    let U:=uniquenessSet (latticeSamples 1 one_gamma_positive (planeMatrix a b c d))
    Dense U ∧ IsGδ U ∧ Dense Uᶜ ∧ IsMeagre Uᶜ :=by
  by_cases h:a*d-b*c<0
  · exact subcritical_negative_det h (by simpa [abs_of_neg h] using hvol)
  · have hPos:0<a*d-b*c:=lt_of_le_of_ne (le_of_not_gt h) hn.symm
    have hN:(-a)*d-b*(-c)<0:=by linarith
    have hV:-((-a)*d-b*(-c))<1:=by rw [abs_of_pos hPos] at hvol;linarith
    have H:=subcritical_negative_det hN hV
    rw [latticeSamples_neg_col,uniqueness_reindex] at H
    exact H

lemma realGabor_scalar_window (C:ℂ){γ:ℂ}(hg:0<γ.re)(m n:ℝ):
    realGaborAtom C hg m n=C•realGaborAtom 1 hg m n:=by
  apply Lp.ext
  filter_upwards [realGaborAtom_ae C hg m n,realGaborAtom_ae 1 hg m n,Lp.coeFn_smul C (realGaborAtom 1 hg m n)] with t h1 h2 h3
  rw[h1,h3]
  change _=C*realGaborAtom 1 hg m n t
  rw[h2]
  unfold realGaborFunction
  ring

lemma latticeScalar_uniqueness {C γ:ℂ}(hC:C≠0)(hg:0<γ.re)(A:Plane→Plane):
    uniquenessSet (latticeSamples C hg A)=uniquenessSet (latticeSamples 1 hg A):=by
  have hm:∀f k,‖latticeSamples C hg A f k‖=‖C‖*‖latticeSamples 1 hg A f k‖:=by
    intro f k
    unfold latticeSamples
    rw [realGabor_scalar_window,inner_smul_left,norm_mul,Complex.norm_conj]
  ext f
  constructor <;> intro h g hEq <;> apply h g <;> intro k
  · rw [hm,hm,hEq k]
  · apply (mul_left_cancel₀ (norm_ne_zero_iff.mpr hC))
    rw [←hm,←hm]
    exact hEq k

/-- The full main theorem in the approved manuscript, with the true
Gaussian window and actual unrestricted complex L² competitors, all
nonzero determinants and both orientations. -/
theorem gaussian_gabor_phase_retrieval_full {a b c d:ℝ}(hdet:a*d-b*c≠0)
    {C:ℂ}(hC:C≠0):
    let v:=|a*d-b*c|
    let S:=latticeSamples C one_gamma_positive (planeMatrix a b c d)
    let U:=uniquenessSet S
    (v<1→Dense U ∧ IsGδ U ∧ Dense Uᶜ ∧ IsMeagre Uᶜ) ∧
    (v=1→IsClosed U ∧ IsNowhereDense U ∧ (0:SignalL2)∈U ∧
        (∃f:SignalL2,f≠0 ∧ f∈U) ∧ ∀f,f∈U↔∃k,DominantAt (S f) k) ∧
    (1<v→U=∅) :=by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [latticeScalar_uniqueness hC one_gamma_positive]
    exact subcritical_lattice_unit_window hdet h
  · intro h
    exact critical_actual_lattice_abs h hC one_gamma_positive
  · intro h
    exact supercritical_actual_lattice_abs h hC one_gamma_positive

/-- Exact normalization of the standard Gaussian in the paper. -/
theorem paper_main_theorem {a b c d:ℝ}(hdet:a*d-b*c≠0):
    let v:=|a*d-b*c|
    let S:=latticeSamples (((2:ℝ)^(1/4:ℝ):ℝ):ℂ) one_gamma_positive (planeMatrix a b c d)
    let U:=uniquenessSet S
    (v<1→Dense U ∧ IsGδ U ∧ Dense Uᶜ ∧ IsMeagre Uᶜ) ∧
    (v=1→IsClosed U ∧ IsNowhereDense U ∧ (0:SignalL2)∈U ∧
        (∃f:SignalL2,f≠0 ∧ f∈U) ∧ ∀f,f∈U↔∃k,DominantAt (S f) k) ∧
    (1<v→U=∅) :=
  gaussian_gabor_phase_retrieval_full hdet (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (show 0<(2:ℝ) by norm_num) (1/4:ℝ)).ne')

end
end R366
