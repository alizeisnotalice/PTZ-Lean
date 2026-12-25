import R407.ActualGeneralMultiplier
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 400000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

/-- The actual bounded Fourier extension has the genuine dense common
physical L² and trace-p graph. This imposes precisely compatibility
with literal Haar multiplier multiplication, not a Schur estimate. -/
def IsActualFourierExtension (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p):Prop:=
  ∀q:FiniteCoreSimple (Γ:=Γ) D,
    (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis q),T (actualTraceSimpleCompletionMap D hD p q))
      ∈actualCommonHaarTrace D hD ρ e he hdis p

/-- The constant-label true ambient operator satisfies the actual
Fourier extension definition on the whole sparse common core. -/
theorem constant_actualFourierExtension (m:Γ→ℂ){C C':ℝ}(hm:∀g,‖m g‖≤C')
    (h:finiteLabelSchurBound m p C):
    IsActualFourierExtension D hD ρ hdis e he p (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd)
      (fun z=>hm z.2) (actualAmbientSchur D hD p m h):=by
  intro q
  have hp:(actualHaarCoreMap ρ D hD e he hdis q,actualTraceSimpleCompletionMap D hD p q)
      ∈actualCommonHaarTrace D hD ρ e he hdis p:=
    Submodule.le_topologicalClosure _ ⟨q,rfl⟩
  exact actualCommonHaarTrace_schur D hD ρ e he hdis p m hm h _ _ hp

/-- Actual true finite Schatten output estimate on the localized input
cell; the exact p-volume factors cancel, for any bounded physical
Fourier extension and any finite label set. -/
theorem actual_fourier_cell_test (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hE0:volume (D∩E)≠0)
    (F:Finset Γ)(A:Matrix F F ℂ):
    ‖localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis
        (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis (indicatorMatrixCore D hD E hE hEf F A)))‖
      ≤‖T‖*finiteSchatten p A:=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis q)
  let t:=T (actualTraceSimpleCompletionMap D hD p q)
  have hpair:(f,t)∈actualCommonHaarTrace D hD ρ e he hdis p:=hT q
  change ‖localHaarAverageL D hD p E hE hEf F ρ hDX hU hdis f‖≤_
  rw [commonHaarTrace_localAverage D hD p E hE hEf F ρ hDX hU hdis e he hE0 f t hpair]
  apply (localTraceAverageL_bound D hD p E hE hEf F hE0 t).trans
  have ht:‖t‖≤‖T‖*(finiteSchatten p A*(volume (D∩E)).toReal^(1/p)):=by
    have h:=T.le_opNorm (actualTraceSimpleCompletionMap D hD p q)
    have hn:‖actualTraceSimpleCompletionMap D hD p q‖=
      finiteSchatten p A*(volume (D∩E)).toReal^(1/p):=by
      change ‖((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion (Γ:=Γ) D hD p)‖=_
      rw [UniformSpace.Completion.norm_coe]
      exact indicatorMatrixCore_trace_norm D hD E hE hEf F p A
    rwa [hn] at h
  have hv:0<(volume (D∩E)).toReal:=ENNReal.toReal_pos hE0 ((measure_mono inter_subset_right).trans_lt hEf).ne
  let v:ℝ:=(volume (D∩E)).toReal
  calc
    _ ≤ v⁻¹^(1/p)*(‖T‖*(finiteSchatten p A*v^(1/p))):=mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg (inv_nonneg.mpr hv.le) _)
    _=‖T‖*finiteSchatten p A:=by
      rw [Real.inv_rpow hv.le]
      have hvp:0<v^(1/p):=Real.rpow_pos_of_pos hv _
      field_simp
      change ‖T‖*(finiteSchatten p A*v^(1/p))=‖T‖*finiteSchatten p A*v^(1/p)
      ring

end
end R407
