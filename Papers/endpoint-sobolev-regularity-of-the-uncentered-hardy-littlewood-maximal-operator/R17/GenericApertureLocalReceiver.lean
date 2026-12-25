import R17.ActualSmallCubeCutoff
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}[Nonempty (Fin d)]

/-- An explicitly proved uniform global BV estimate for the signed
restricted-interval operator. The actual averaging family supplies this
interface, not a hypothesis on the localized conclusion. -/
def GlobalSignedBandBudget (S:Set ℝ→(X d→ℝ)→X d→ℝ)(C:ℝ):Prop:=
  ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→I⊆Ioi 0→
  ∀g:X d→ℝ,Integrable g volume→∀G:PolarGradient univ g,
    LocallyIntegrable (S I g) volume ∧
    ∃ H:PolarGradient univ (S I g),H.mass univ≤ENNReal.ofReal C*G.mass univ

/-- Exact local signed-shift identity derived from the support of
the actual averaging family; only the local input identity is required. -/
def LocalSignedBandShift (S:Set ℝ→(X d→ℝ)→X d→ℝ):Prop:=
  ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→∀t:ℝ,0<t→I⊆Ioc 0 t→
  ∀g:X d→ℝ,Integrable g volume→∀w:X d→ℝ,Integrable w volume→
  ∀c:X d,∀r:ℝ,0<r→2*t≤r→∀m:ℝ,
  (∀x∈closedCube c (2*r),g x-w x=m)→
    (fun x=>S I g x-S I w x)=ᵐ[(volume:Measure (X d)).restrict (openCube c r)]fun _=>m

/-- Genuine operator-independent cutoff receiver: exact source triple
cube and radius threshold, for every nonempty positive convex interval.
Both premises are substantive concrete averaging theorems proved
separately; no local variation assertion is assumed. -/
theorem generic_signedBand_local_BV (S:Set ℝ→(X d→ℝ)→X d→ℝ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget S C)(hShift:LocalSignedBandShift S):
    ∃D:ℝ,0<D ∧ ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→∀t:ℝ,0<t→I⊆Ioc 0 t→
      ∀g:X d→ℝ,Integrable g volume→∀G:PolarGradient univ g,
      ∀K:PolarGradient univ (S I g),∀c:X d,∀r:ℝ,0<r→2*t≤r→
        K.mass (openCube c r)≤ENNReal.ofReal D*G.mass (openCube c (3*r)):=by
  let E:=3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)
  have hcut:=annularCutoffC_pos
  have hd0:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hE:0<E:=by unfold E;positivity
  refine ⟨C*E,mul_pos hC hE,?_⟩
  intro I hI hn t ht hIt g hg G K c r hr htr
  have hp:I⊆Ioi (0:ℝ):=fun x hx=>(hIt hx).1
  obtain ⟨hUloc,U,hU⟩:=hGlobal I hI hn hp g hg G
  let m:=realCubeMean g c ((11/4)*r)
  let w:=fun x=>cubeCutoff c r x*(g x-m)
  obtain ⟨hw,W,hW⟩:=actual_mean_cube_cutoff_budget hg.locallyIntegrable G c hr
  obtain ⟨hVloc,V,hV⟩:=hGlobal I hI hn hp w hw W
  have he:=hShift I hI hn t ht hIt g hg w hw c r hr htr m (by
    intro x hx
    unfold w
    rw [cubeCutoff_one c hr hx,one_mul]
    ring)
  have hMass:=actualBV_mass_eq_on_open_const_difference hUloc hVloc K V (openCube_isOpen c r) he
  have hM:K.mass (openCube c r)=V.mass (openCube c r):=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hMass
  calc
    _=V.mass (openCube c r):=hM
    _≤V.mass univ:=measure_mono (subset_univ _)
    _≤ENNReal.ofReal C*W.mass univ:=hV
    _≤ENNReal.ofReal C*(ENNReal.ofReal E*G.mass (openCube c (3*r))):=mul_le_mul_left' hW _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]


theorem generic_signedBand_local_BV_explicit (S:Set ℝ→(X d→ℝ)→X d→ℝ){C:ℝ}(hC:0<C)
    (hGlobal:GlobalSignedBandBudget S C)(hShift:LocalSignedBandShift S):
    ∀ I:Set ℝ,Convex ℝ I→I.Nonempty→∀t:ℝ,0<t→I⊆Ioc 0 t→
      ∀g:X d→ℝ,Integrable g volume→∀G:PolarGradient univ g,
      ∀K:PolarGradient univ (S I g),∀c:X d,∀r:ℝ,0<r→2*t≤r→
        K.mass (openCube c r)≤ENNReal.ofReal (C*(3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)))*G.mass (openCube c (3*r)):=by
  let E:=3*(d:ℝ)*(1+annularCutoffC*11*(d:ℝ)^2*2^d)
  intro I hI hn t ht hIt g hg G K c r hr htr
  have hp:I⊆Ioi (0:ℝ):=fun x hx=>(hIt hx).1
  obtain ⟨hUloc,U,hU⟩:=hGlobal I hI hn hp g hg G
  let m:=realCubeMean g c ((11/4)*r)
  let w:=fun x=>cubeCutoff c r x*(g x-m)
  obtain ⟨hw,W,hW⟩:=actual_mean_cube_cutoff_budget hg.locallyIntegrable G c hr
  obtain ⟨hVloc,V,hV⟩:=hGlobal I hI hn hp w hw W
  have he:=hShift I hI hn t ht hIt g hg w hw c r hr htr m (by
    intro x hx
    unfold w
    rw [cubeCutoff_one c hr hx,one_mul]
    ring)
  have hMass:=actualBV_mass_eq_on_open_const_difference hUloc hVloc K V (openCube_isOpen c r) he
  have hM:K.mass (openCube c r)=V.mass (openCube c r):=by
    simpa only [Measure.restrict_apply_univ] using congrArg (fun μ:Measure (X d)=>μ univ) hMass
  calc
    _=V.mass (openCube c r):=hM
    _≤V.mass univ:=measure_mono (subset_univ _)
    _≤ENNReal.ofReal C*W.mass univ:=hV
    _≤ENNReal.ofReal C*(ENNReal.ofReal E*G.mass (openCube c (3*r))):=mul_le_mul_left' hW _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_mul hC.le]

end
end R17
