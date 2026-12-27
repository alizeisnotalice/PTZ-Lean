import Caloric.ActualJointMeasureSlices
import Caloric.ActualKernelInterpolation

/-! Genuine positive joint-measure interpolation for source
Proposition2. Clock diagonals, instantaneous contact atoms, and
other singular joint laws are expressly allowed. We disintegrate
on actual finite output slices with a common fixed RN row.
Two Hölder inequalities, once on the true conditional input
law and once on output volume/reference, interpolate the actual
L1 bound at f^q and Lp bound at f^(q/p). Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y][StandardBorelSpace X][Nonempty X]

lemma jointSlicedAction_eq_active (ρ:Measure (Y×X))(B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hDis:Pairwise (Disjoint on B))(a:Y→ℝ≥0∞)(f:X→ℝ≥0∞)
    {y:Y}{j:ℕ}(hj:y∈B j):
    jointSlicedAction ρ B a f y=
      a y*(∫⁻x,f x∂(jointOutputSlice ρ B j).condKernel y):=by
  have hZ(i:ℕ)(hi:i≠j):
      jointConditionalAction (jointOutputSlice ρ B i) ((B i).indicator a) f y=0:=
    jointConditionalAction_slice_zero ρ B a f i
      (fun hy=>Set.disjoint_left.mp (hDis hi) hy hj)
  unfold jointSlicedAction
  rw [tsum_eq_single j hZ]
  simp [jointConditionalAction,hj]

/-- Pointwise Hölder on true conditional laws, with the row
factor preserved exactly (including vanishing rows). -/
theorem actual_sliced_joint_geometric_holder (ρ:Measure (Y×X))(B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hDis:Pairwise (Disjoint on B))(hCover:⋃i,B i=univ)
    (a:Y→ℝ≥0∞){F G:X→ℝ≥0∞}(hF:Measurable F)(hG:Measurable G)
    {u v:ℝ}(hu:0<u)(hv:0<v)(huv:u+v=1)(y:Y):
    jointSlicedAction ρ B a (fun x=>F x^u*G x^v) y≤
      (jointSlicedAction ρ B a F y)^u*(jointSlicedAction ρ B a G y)^v:=by
  obtain ⟨j,hj⟩:=mem_iUnion.mp (hCover.symm ▸ mem_univ y)
  rw [jointSlicedAction_eq_active ρ B hDis a _ hj,
    jointSlicedAction_eq_active ρ B hDis a _ hj,
    jointSlicedAction_eq_active ρ B hDis a _ hj]
  let P:Measure X:=(jointOutputSlice ρ B j).condKernel y
  have hh:=actual_geometric_holder P hF hG hu hv huv
  change a y*(∫⁻x,F x^u*G x^v∂P)≤(a y*(∫⁻x,F x∂P))^u*(a y*(∫⁻x,G x∂P))^v
  apply (mul_le_mul_right hh (a y)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hu.le,ENNReal.mul_rpow_of_nonneg _ _ hv.le]
  calc
    _=(a y)*(∫⁻x,F x∂P)^u*(∫⁻x,G x∂P)^v:=by ring
    _=((a y)^u*(a y)^v)*(∫⁻x,F x∂P)^u*(∫⁻x,G x∂P)^v:=by
      rw [←ENNReal.rpow_add_of_nonneg _ _ hu.le hv.le,huv,ENNReal.rpow_one]
    _=_:=by ac_rfl

theorem actual_sliced_joint_two_holder (ρ:Measure (Y×X))(ν:Measure Y)(B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hB:∀i,MeasurableSet (B i))(hDis:Pairwise (Disjoint on B))(hCover:⋃i,B i=univ)
    {a:Y→ℝ≥0∞}(ha:Measurable a){p q u:ℝ}(hp:1<p)(hq:1<q)(hu:0<u)(hu1:u<1)
    (hEq:1/q=u+(1-u)/p){f:X→ℝ≥0∞}(hf:Measurable f):
    (∫⁻y,(jointSlicedAction ρ B a f y)^q∂ν)≤
      (∫⁻y,jointSlicedAction ρ B a (fun x=>f x^q) y∂ν)^(q*u)*
      (∫⁻y,(jointSlicedAction ρ B a (fun x=>f x^(q/p)) y)^p∂ν)^(q*(1-u)/p):=by
  let v:=1-u
  have hv:0<v:=sub_pos.mpr hu1
  have huv:u+v=1:=by unfold v;ring
  have hq0:0<q:=zero_lt_one.trans hq
  have hp0:0<p:=zero_lt_one.trans hp
  have hqp:0<q/p:=div_pos hq0 hp0
  have hAB:q*u+(q/p)*v=1:=by
    have h:=congrArg (fun s:ℝ=>q*s) hEq
    unfold v
    field_simp [hp0.ne',hq0.ne'] at h ⊢
    nlinarith
  let U:=jointSlicedAction ρ B a (fun x=>f x^q)
  let V:=jointSlicedAction ρ B a (fun x=>f x^(q/p))
  have hU:Measurable U:=jointSlicedAction_measurable ρ B hB ha (hf.pow_const _)
  have hV:Measurable V:=jointSlicedAction_measurable ρ B hB ha (hf.pow_const _)
  have hF:f=(fun x=>(f x^q)^u*(f x^(q/p))^v):=by
    funext x
    rw [←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      ←ENNReal.rpow_add_of_nonneg _ _ (mul_nonneg hq0.le hu.le) (mul_nonneg hqp.le hv.le),
      hAB,ENNReal.rpow_one]
  have hPt(y:Y):jointSlicedAction ρ B a f y≤U y^u*V y^v:=by
    have h:=actual_sliced_joint_geometric_holder ρ B hDis hCover a
      (hf.pow_const q) (hf.pow_const (q/p)) hu hv huv y
    rw [←hF] at h
    exact h
  have hPower(y:Y):(jointSlicedAction ρ B a f y)^q≤U y^(q*u)*(V y^p)^(q*v/p):=by
    have h:=ENNReal.rpow_le_rpow (hPt y) hq0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le,←ENNReal.rpow_mul,←ENNReal.rpow_mul] at h
    rw [←ENNReal.rpow_mul,show p*(q*v/p)=v*q by field_simp [hp0.ne'] <;> ring,
      show q*u=u*q by ring]
    exact h
  apply (lintegral_mono hPower).trans
  exact actual_geometric_holder ν hU (hV.pow_const _)
    (mul_pos hq0 hu) (div_pos (mul_pos hq0 hv) hp0)
    (by rw [show q*v/p=q/p*v by ring];exact hAB)

/-- Two true adapted power estimates, no conditional bound on
the future of old clocks, imply the q norm for the same actual
sliced positive joint transport. -/
theorem actual_sliced_joint_interpolation (ρ:Measure (Y×X))(ν:Measure Y)(μ:Measure X)(B:ℕ→Set Y)
    [∀i,IsFiniteMeasure (jointOutputSlice ρ B i)]
    (hB:∀i,MeasurableSet (B i))(hDis:Pairwise (Disjoint on B))(hCover:⋃i,B i=univ)
    {a:Y→ℝ≥0∞}(ha:Measurable a){p q u:ℝ}(hp:1<p)(hq:1<q)(hu:0<u)(hu1:u<1)
    (hEq:1/q=u+(1-u)/p){f:X→ℝ≥0∞}(hf:Measurable f){B1 Bp:ℝ≥0∞}
    (hL1:(∫⁻ y,jointSlicedAction ρ B a (fun x=>f x^q) y∂ν)≤B1*(∫⁻x,f x^q∂μ))
    (hLp:(∫⁻ y,(jointSlicedAction ρ B a (fun x=>f x^(q/p)) y)^p∂ν)≤Bp^p*(∫⁻x,f x^q∂μ)):
    (∫⁻y,(jointSlicedAction ρ B a f y)^q∂ν)^(1/q:ℝ)≤
      B1^u*Bp^(1-u)*(∫⁻x,f x^q∂μ)^(1/q:ℝ):=by
  let E:=∫⁻x,f x^q∂μ
  let v:=1-u
  have hv:0<v:=sub_pos.mpr hu1
  have hq0:0<q:=zero_lt_one.trans hq
  have hp0:0<p:=zero_lt_one.trans hp
  have hA:0<q*u:=mul_pos hq0 hu
  have hB':0<q*v/p:=div_pos (mul_pos hq0 hv) hp0
  have hAB:q*u+q*v/p=1:=by
    have h:=congrArg (fun z:ℝ=>q*z) hEq
    unfold v
    field_simp [hp0.ne',hq0.ne'] at h ⊢
    nlinarith
  have hH:=actual_sliced_joint_two_holder ρ ν B hB hDis hCover ha hp hq hu hu1 hEq hf
  have hI:(∫⁻y,(jointSlicedAction ρ B a f y)^q∂ν)≤(B1*E)^(q*u)*(Bp^p*E)^(q*v/p):=
    hH.trans (mul_le_mul' (ENNReal.rpow_le_rpow hL1 hA.le) (ENNReal.rpow_le_rpow hLp hB'.le))
  apply (ENNReal.rpow_le_rpow hI (by positivity :0≤1/q)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ hA.le,ENNReal.mul_rpow_of_nonneg _ _ hB'.le,
    ←ENNReal.rpow_mul,show p*(q*v/p)=q*v by field_simp [hp0.ne'] <;> ring]
  have he:B1^(q*u)*E^(q*u)*(Bp^(q*v)*E^(q*v/p))=
      (B1^(q*u)*Bp^(q*v))*E:=by
    calc
      _=(B1^(q*u)*Bp^(q*v))*(E^(q*u)*E^(q*v/p)):=by ac_rfl
      _=_:=by rw [←ENNReal.rpow_add_of_nonneg _ _ hA.le hB'.le,hAB,ENNReal.rpow_one]
  rw [he,ENNReal.mul_rpow_of_nonneg _ _ (by positivity :0≤1/q),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity :0≤1/q),←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    show q*u*(1/q)=u by field_simp [hq0.ne'] <;> ring,
    show q*v*(1/q)=v by field_simp [hq0.ne'] <;> ring]

/-- Definitive actual positive transport interpolation measured
on its full joint law. Row domination gives true sigma-finite
RN disintegration, and hL1/hLp are literal actual output measure
statements at the TWO powers (not a fictitious product kernel).
The result is the actual output density and exact q bound. -/
theorem actual_joint_transport_interpolation (ρ:Measure (Y×X))(ν:Measure Y)[SigmaFinite ν]
    (μ:Measure X){A:Y→ℝ≥0∞}(hA:Measurable A)(hAF:∀ᵐy∂ν,A y≠⊤)
    (hRow:ρ.fst≤ν.withDensity A){p q u:ℝ}(hp:1<p)(hq:1<q)(hu:0<u)(hu1:u<1)
    (hEq:1/q=u+(1-u)/p){f:X→ℝ≥0∞}(hf:Measurable f){B1 Bp:ℝ≥0∞}
    (hL1:((ρ.withDensity (fun z=>f z.2^q)) univ)≤B1*(∫⁻x,f x^q∂μ))
    (hLp:∃v:Y→ℝ≥0∞,Measurable v∧
      Measure.map Prod.fst (ρ.withDensity (fun z=>f z.2^(q/p)))=ν.withDensity v∧
      (∫⁻y,(v y)^p∂ν)≤Bp^p*(∫⁻x,f x^q∂μ)):
    ∃g:Y→ℝ≥0∞,Measurable g∧
      Measure.map Prod.fst (ρ.withDensity (f∘Prod.snd))=ν.withDensity g∧
      (∫⁻y,(g y)^q∂ν)^(1/q:ℝ)≤B1^u*Bp^(1-u)*(∫⁻x,f x^q∂μ)^(1/q:ℝ):=by
  letI:SigmaFinite (ν.withDensity A):=SigmaFinite.withDensity_of_ne_top hAF
  letI:SigmaFinite ρ.fst:=Measure.sigmaFinite_of_le _ hRow
  have hAC:ρ.fst≪ν:=(Measure.absolutelyContinuous_of_le hRow).trans (withDensity_absolutelyContinuous _ _)
  let a:=ρ.fst.rnDeriv ν
  have ha:Measurable a:=Measure.measurable_rnDeriv _ _
  have hRow':ρ.fst=ν.withDensity a:=(Measure.withDensity_rnDeriv_eq _ _ hAC).symm
  let B:ℕ→Set Y:=disjointed (spanningSets ρ.fst)
  have hB:∀i,MeasurableSet (B i):=MeasurableSet.disjointed (measurableSet_spanningSets _)
  have hDis:Pairwise (Disjoint on B):=disjoint_disjointed _
  have hCover:⋃i,B i=univ:=by unfold B;rw [iUnion_disjointed,iUnion_spanningSets]
  have hFin(i:ℕ):ρ.fst (B i)≠⊤:=
    ne_top_of_le_ne_top ((measure_spanningSets_lt_top ρ.fst i).ne)
      (measure_mono (disjointed_subset _ _))
  letI (i:ℕ):IsFiniteMeasure (jointOutputSlice ρ B i):=jointOutputSlice_isFinite ρ B hB hFin i
  let g:=jointSlicedAction ρ B a f
  have hg:Measurable g:=jointSlicedAction_measurable ρ B hB ha hf
  have hU:Measurable (jointSlicedAction ρ B a (fun x=>f x^q)):=
    jointSlicedAction_measurable ρ B hB ha (hf.pow_const q)
  have hV:Measurable (jointSlicedAction ρ B a (fun x=>f x^(q/p))):=
    jointSlicedAction_measurable ρ B hB ha (hf.pow_const (q/p))
  have h1:=actual_sliced_joint_density ρ ν B hB hDis hCover ha hRow' (hf.pow_const q)
  have h2:=actual_sliced_joint_density ρ ν B hB hDis hCover ha hRow' (hf.pow_const (q/p))
  have hL1':(∫⁻y,jointSlicedAction ρ B a (fun x=>f x^q) y∂ν)≤B1*(∫⁻x,f x^q∂μ):=by
    have h:(ρ.withDensity (fun z=>f z.2^q)) univ=
        ∫⁻y,jointSlicedAction ρ B a (fun x=>f x^q) y∂ν:=by
      calc
        _ = Measure.map Prod.fst (ρ.withDensity (fun z=>f z.2^q)) univ:=by
          rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ]
        _ = (ν.withDensity (jointSlicedAction ρ B a (fun x=>f x^q))) univ:=congrArg (fun τ:Measure Y=>τ univ) h1
        _ = _ := by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact h.symm.le.trans hL1
  obtain ⟨v,hv,hvEq,hvEnergy⟩:=hLp
  have hEqV:ν.withDensity (jointSlicedAction ρ B a (fun x=>f x^(q/p)))=ν.withDensity v:=h2.symm.trans hvEq
  have hAE:jointSlicedAction ρ B a (fun x=>f x^(q/p))=ᵐ[ν]v:=
    (withDensity_eq_iff_of_sigmaFinite hV.aemeasurable hv.aemeasurable).mp hEqV
  have hLpp:(∫⁻y,(jointSlicedAction ρ B a (fun x=>f x^(q/p)) y)^p∂ν)≤Bp^p*(∫⁻x,f x^q∂μ):=
    (lintegral_congr_ae (hAE.fun_comp (fun x:ℝ≥0∞=>x^p))).le.trans hvEnergy
  exact ⟨g,hg,actual_sliced_joint_density ρ ν B hB hDis hCover ha hRow' hf,
    actual_sliced_joint_interpolation ρ ν μ B hB hDis hCover ha hp hq hu hu1 hEq hf hL1' hLpp⟩

end Caloric.Actual
