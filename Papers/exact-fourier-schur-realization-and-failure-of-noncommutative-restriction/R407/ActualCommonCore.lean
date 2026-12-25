import R407.ActualHaarSimpleMap
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology ContinuousFunctionalCalculus
noncomputable section
open Classical
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 360000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]

/-- The true finite-valued spatial matrix fields are jointly dense in two
actual trace norms on every bounded member of their intersection, with
one common simple field. In particular this holds at p and 2, and uses
the same actual spectral carriers and orbital exhaustion. -/
theorem actual_joint_simple_density (T:OrbitOp (Γ:=Γ) D)(hT:T∈TrueOrbitVNSet D hD)
    (p r:ℝ)(hp:1≤p)(hr:1≤r)(hTp:actualTraceMoment D hD p T≠∞)(hTr:actualTraceMoment D hD r T≠∞)
    {ε:ℝ}(hε:0<ε):
    ∃ q:FiniteCoreSimple (Γ:=Γ) D,
      actualTracePNorm D hD p (T-coreSimpleOp D hD q.val)<ε ∧
      actualTracePNorm D hD r (T-coreSimpleOp D hD q.val)<ε :=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hr0:0<r:=zero_lt_one.trans_le hr
  let X (m:ℕ):=T*cfc (traceHighPass m) (star T*T)
  have hcut (u:ℝ)(hu:0<u)(hTu:actualTraceMoment D hD u T≠∞):
      ∀ᶠ m:ℕ in atTop,actualTracePNorm D hD u (T-X m)<ε/3:=
    (tendsto_order.mp (tracePNorm_tendsto_zero D hD (fun m=>T-X m) hu
      (cutoffTraceMoment_error_tendsto D hD T hT hu hTu))).2 (ε/3) (by positivity)
  obtain ⟨m,hm⟩:=((hcut p hp0 hTp).and (hcut r hr0 hTr)).exists
  let Q:=cfc (traceHighCarrier m) (star T*T)
  let Q':=cfc (traceHighCarrier m) (T*star T)
  obtain ⟨hXm,hQ,hQ',hXQ,hQX,hQf,hQ'f⟩:=actual_cutoff_finite_carriers D hD T hT hp0 hTp m
  have hcorner (u:ℝ)(hu:1≤u):∀ᶠ n:ℕ in atTop,
      actualTracePNorm D hD u (X m-orbitFiniteP D hD n*X m*orbitFiniteP D hD n)<ε/3:=
    (tendsto_order.mp (twoCarrier_finite_corner_dense D hD (X m) Q Q' hXm hQ hQ' hQf hQ'f hXQ hQX hu)).2 (ε/3) (by positivity)
  obtain ⟨n,hn⟩:=((hcorner p hp).and (hcorner r hr)).exists
  let P:=orbitFiniteP (Γ:=Γ) D hD n
  let U:=P*X m*P
  have hP:0≤P:=orbitFiniteP_nonneg D hD n
  have hPf:localizedTraceWeight D hD P≠∞:=(orbitFiniteP_trace_finite D hD n).ne
  have hPm:P∈TrueOrbitVNSet D hD:=orbitFiniteP_mem D hD n
  have hP2:P*P=P:=by rw [←pow_two];exact (orbitFiniteP_proj D hD n).1
  have hUm:U∈TrueOrbitVNSet D hD:=actual_bicomm_mul _ (actual_bicomm_mul _ hPm hXm) hPm
  have hUP:U*P=U:=by unfold U;rw [mul_assoc (_*_) P P,hP2]
  let C (u:ℝ):ℝ:=(localizedTraceWeight D hD P).toReal^(1/u)
  have hC (u:ℝ):0≤C u:=Real.rpow_nonneg ENNReal.toReal_nonneg _
  let δ:ℝ:=(ε/3)/(C p+C r+1)
  have hδ:0<δ:=by unfold δ;positivity
  obtain ⟨v,hv⟩:=actual_finiteCorner_uniform_simple D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionSet_finite D n) (X m) hXm (orbitExhaustionLabels (Γ:=Γ) n) hδ
  let S:=exhaustionSimpleOp D hD n v
  have hSP:S*P=S:=exhaustionSimpleOp_supported D hD n v
  have hSm:S∈TrueOrbitVNSet D hD:=exhaustionSimpleOp_mem D hD n v
  have hUS:(U-S)*P=U-S:=by rw [sub_mul,hUP,hSP]
  have hclose:∀u:ℝ,1≤u→actualTraceMoment D hD u T≠∞→C u≤C p+C r→
      actualTracePNorm D hD u (T-X m)<ε/3→actualTracePNorm D hD u (X m-U)<ε/3→actualTracePNorm D hD u (T-S)<ε:=by
    intro u hu hTu hCu hm' hn'
    have hu0:0<u:=zero_lt_one.trans_le hu
    have hXf:=cutoffTraceMoment_finite D hD T hu0 hTu m
    have hUf:=finiteMoment_of_carrier D hD U P hP hPf hUP hu0
    have hUSf:=finiteMoment_of_carrier D hD (U-S) P hP hPf hUS hu0
    have hUSn:actualTracePNorm D hD u (U-S)<ε/3:=by
      have hh:=actualTracePNorm_le_opnorm_carrier D hD (U-S) P hP hPf hUS hu0
      change ‖U-S‖≤δ at hv
      have hbound:actualTracePNorm D hD u (U-S)≤δ*C u:=hh.trans (mul_le_mul_of_nonneg_right hv (hC u))
      apply hbound.trans_lt
      have he:δ*(C p+C r+1)=ε/3:=div_mul_cancel₀ _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hCu hδ.le]
    have hTXf:=actualTraceMoment_sub_finite D hD T (X m) hT hXm hu hTu hXf
    have hXUf:=actualTraceMoment_sub_finite D hD (X m) U hXm hUm hu hXf hUf
    have hTXm:=trueOrbitVN_sub D hD T (X m) hT hXm
    have hXUm:=trueOrbitVN_sub D hD (X m) U hXm hUm
    have hUSm:=trueOrbitVN_sub D hD U S hUm hSm
    have hsum:=actualTraceMoment_add_finite D hD _ _ hTXm hXUm hu hTXf hXUf
    have hTri1:=actualTracePNorm_triangle D hD _ _ hTXm hXUm hu hTXf hXUf
    have hTri2:=actualTracePNorm_triangle D hD ((T-X m)+(X m-U)) (U-S)
      (trueOrbitVN_add D hD _ _ hTXm hXUm) hUSm hu hsum hUSf
    rw [show (T-X m)+(X m-U)+(U-S)=T-S by abel] at hTri2
    linarith
  let q:FiniteCoreSimple (Γ:=Γ) D:=⟨coreSimpleOfCorner D (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
    (orbitExhaustionLabels (Γ:=Γ) n) v,coreSimpleOfCorner_finite D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n)
      (orbitExhaustionSet_finite D n) _ v⟩
  have hq:coreSimpleOp D hD q.val=S:=coreSimpleOfCorner_operator D hD (orbitExhaustionSet D n) (orbitExhaustionSet_measurable D hD n) (orbitExhaustionLabels (Γ:=Γ) n) v
  refine ⟨q,?_⟩
  rw [hq]
  exact ⟨hclose p hp hTp (le_add_of_nonneg_right (hC r)) hm.1 hn.1,
    hclose r hr hTr (le_add_of_nonneg_left (hC p)) hm.2 hn.2⟩

section CommonGraph
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (p:ℝ)[Fact (1≤p)]

def actualTraceSimpleCompletionMap:FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p:=
  UniformSpace.Completion.toComplₗᵢ.toLinearMap.comp (coreSimpleTraceMap D hD p)

def actualHaarTraceSimplePair:FiniteCoreSimple (Γ:=Γ) D→ₗ[ℂ](HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p):=
  (actualHaarCoreMap ρ D hD e he hdis).prod (actualTraceSimpleCompletionMap D hD p)

/-- The closed common domain is the literal simultaneous Haar L²/trace-Lp
closure of the actual finite simple convolution vectors, not an arbitrary
membership predicate. -/
def actualCommonHaarTrace:Submodule ℂ (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p):=
  (LinearMap.range (actualHaarTraceSimplePair D hD ρ e he hdis p)).topologicalClosure

/-- Physical Haar multiplication and the exact ambient trace-Lp operator
agree under simultaneous closure of the genuine common Fourier core. -/
theorem actualCommonHaarTrace_schur (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')
    (h:finiteLabelSchurBound m p C) (f:HaarHilbert (actualHaar ρ))(x:ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hfx:(f,x)∈actualCommonHaarTrace D hD ρ e he hdis p):
    (haarLabelMul ρ m hm f,actualAmbientSchur D hD p m h x)∈actualCommonHaarTrace D hD ρ e he hdis p:=by
  let R:=LinearMap.range (actualHaarTraceSimplePair D hD ρ e he hdis p)
  let L:=(haarLabelMul ρ m hm).prodMap (actualAmbientSchur D hD p m h)
  have hpair (q:FiniteCoreSimple (Γ:=Γ) D):actualHaarTraceSimplePair D hD ρ e he hdis p (sparseSchurSimple D m q)=
      L (actualHaarTraceSimplePair D hD ρ e he hdis p q):=by
    apply Prod.ext
    · exact (actualHaarCoreMap_schur ρ D hD e he hdis m hm q).symm
    · exact (actualAmbientSchur_on_simple D hD p m h q).symm
  have hMaps:MapsTo L (↑R:Set (HaarHilbert (actualHaar ρ)×ActualTraceLpCompletion (Γ:=Γ) D hD p)) (↑R:Set _) :=by
    intro z hz
    obtain ⟨q,hq⟩:=hz
    exact ⟨sparseSchurSimple D m q,(hpair q).trans (congrArg L hq)⟩
  have hc:MapsTo L (closure (↑R:Set _)) (closure (↑R:Set _)):=hMaps.closure L.continuous
  change (f,x)∈closure (↑R:Set _) at hfx
  change L (f,x)∈closure (↑R:Set _)
  exact hc hfx

end CommonGraph
end
end R407
