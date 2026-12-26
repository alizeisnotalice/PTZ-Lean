import R324.ActualFrameAdmissible
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {n N:ℕ}

/-- Literal finite-annulus planar estimate, recorded as the precise
outstanding analytic theorem. Its use in the transfer is conditional until
this proposition itself is proved in Lean. -/
def PlanarFiniteJumpAt (s C:ℝ):Prop:=
  ∀(N:ℕ)(ε:Time N→ℝ)(R:ℝ),Monotone ε→(∀i,0<ε i∧ε i<R)→
  ∀(K:Circle→ℂ)(g:Vec 2→ℂ),Measurable K→Measurable g→(∫z,K z ∂circleProb)=0→
  (∃M:ℝ,∀x,‖g x‖≤M)→∀(A u:ℝ),0<A→0<u → orliczModular circleProb K A≤1→
    (∫⁻x,(finiteJumpCount (fun i=>planeAnnulus K g (ε i) R x) u:ℝ≥0∞)^s ∂volume)≤
      ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻x,ENNReal.ofReal (‖g x‖^(2*s)) ∂volume)

lemma frame_slice_measurable (Q:O (n+2)){f:Vec (n+2)→ℂ}(hm:Measurable f)(y:Vec n):
    Measurable (sliceFunction Q f y):=
  hm.comp ((frameChart_volume_preserving Q).measurable.comp (measurable_id.prodMk measurable_const))

/-- Actual Fubini lift of the planar finite jump estimate to every fixed
orthogonal frame. No unproved geometry/slice factor is present. -/
theorem actual_planar_jump_slice {s C:ℝ}(hPlane:PlanarFiniteJumpAt s C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A u:ℝ}(hA:0<A)(hu:0<u)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1):
    (∫⁻x,(finiteJumpCount (fun i=>planarTruncation Ω f Q (ε i) R x) u:ℝ≥0∞)^s ∂volume)≤
      ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻x,ENNReal.ofReal (‖f x‖^(2*s)) ∂volume):=by
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>(finiteJumpCount (fun i=>planarTruncation Ω f Q (ε i) R x) u:ℝ≥0∞)^s
  let G:Vec (n+2)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^(2*s))
  have hF:Measurable F:=(jumpCount_ennreal_measurable _
    (fun i=>(planarTruncation_joint_measurable hmΩ hmf (ε i) R).comp (measurable_const.prodMk measurable_id)) u).pow_const s
  have hG:Measurable G:=(hmf.norm.pow_const _).ennreal_ofReal
  have hMP:=frameChart_volume_preserving Q
  have hEqF:(∫⁻x,F x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,F (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
  have hEqG:(∫⁻x,G x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,G (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hG hMP.measurable]
  change (∫⁻x,F x ∂volume)≤ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻x,G x ∂volume)
  rw [hEqF,hEqG]
  change (∫⁻z,(F ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))≤
    ENNReal.ofReal ((C*A/u)^(2*s))*(∫⁻z,(G ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))
  rw [lintegral_prod_symm _ (hF.comp hMP.measurable).aemeasurable,
      lintegral_prod_symm _ (hG.comp hMP.measurable).aemeasurable]
  rw [←lintegral_const_mul'' _ (Measurable.lintegral_prod_left' (hG.comp hMP.measurable)).aemeasurable]
  apply lintegral_mono
  intro y
  have hKP:Measurable (frameKernelComplex Ω Q):=
    (frameKernel_joint_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hGP:Measurable (sliceFunction Q f y):=frame_slice_measurable Q hmf y
  have hB:∃M:ℝ,∀x:Vec 2,‖sliceFunction Q f y x‖≤M:=⟨M,fun x=>hM _⟩
  have hh:=hPlane N ε R hε hR (frameKernelComplex Ω Q) (sliceFunction Q f y) hKP hGP hKzero hB A u hA hu hMod
  simpa only [F,G,Function.comp_apply,actual_slice_planarTruncation,sliceFunction] using hh

lemma min_mul_max (s:ℝ):min 1 s * max 1 s=s:=by
  by_cases h:1≤s
  · simp [min_eq_left h,max_eq_right h]
  · simp [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)]

/-- Literal positive moment version of the slice estimate, using a real
bound L on the actual L^{2s} norm of the entire input. -/
theorem actual_planar_jump_slice_budget {s C:ℝ}(hs:0<s)(hC:0<C)(hPlane:PlanarFiniteJumpAt s C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A u L:ℝ}(hA:0<A)(hu:0<u)(hL:0<L)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^(2*s)) ∂volume)≤ENNReal.ofReal (L^(2*s))):
    positiveMoment volume s (fun x=>(finiteJumpCount (fun i=>planarTruncation Ω f Q (ε i) R x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((C*A*L/u)^(2*min 1 s)):=by
  apply (positiveMoment_le_iff volume hs _ _).2
  refine (actual_planar_jump_slice hPlane ε R hε hR hmΩ hmf hM Q hKzero hA hu hMod).trans ?_
  refine (mul_le_mul_left' hInput _).trans ?_
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),ofReal_rpow_pos _ (Real.rpow_nonneg (by positivity) _) (by positivity),
      ←Real.mul_rpow (by positivity) hL.le,←Real.rpow_mul (by positivity)]
  have he:2*min 1 s*max 1 s=2*s:=by rw [mul_assoc,min_mul_max]
  rw [he]
  have hE:C*A/u*L=C*A*L/u:=by ring
  rw [hE]
end
end R324
