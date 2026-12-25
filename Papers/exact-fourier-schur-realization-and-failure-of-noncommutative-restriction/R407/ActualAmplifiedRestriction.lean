import R407.ActualAmplifiedNarrow
namespace R407
open MeasureTheory MeasureTheory.Measure Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
variable {Γ K:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable [Group K][Fintype K][MeasurableSpace K][MeasurableSingletonClass K]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable [TopologicalSpace K][DiscreteTopology K][BorelSpace K]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)

variable (p:ℝ)[Fact (1≤p)]

/-- Actual true finite Schatten output estimate on the localized input
cell; the exact p-volume factors cancel, for any bounded physical
Fourier extension and any finite label set. -/
theorem amp_actual_fourier_cell_test (M:RealMat d×Γ→ℂ)(hM:Measurable M){C:ℝ}(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hE0:volume (D∩E)≠0)
    (F:Finset (Γ×K))(A:Matrix F F ℂ):
    ‖ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F
        (ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he (indicatorMatrixCore D hD E hE hEf F A)))‖
      ≤‖T‖*finiteSchatten p A:=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he q)
  let t:=T (actualTraceSimpleCompletionMap D hD p q)
  have hpair:(f,t)∈ampActualCommonGraph D hD ρ hdis e he p:=hT q
  change ‖ampHaarAverageL D hD ρ hDX hU hdis p E hE hEf F f‖≤_
  rw [ampCommonGraph_localAverage D hD ρ hDX hU hdis e he p E hE hEf F hE0 f t hpair]
  apply (localTraceAverageL_bound D hD p E hE hEf F hE0 t).trans
  have ht:‖t‖≤‖T‖*(finiteSchatten p A*(volume (D∩E)).toReal^(1/p)):=by
    have h:=T.le_opNorm (actualTraceSimpleCompletionMap D hD p q)
    have hn:‖actualTraceSimpleCompletionMap D hD p q‖=
      finiteSchatten p A*(volume (D∩E)).toReal^(1/p):=by
      change ‖((coreSimpleTraceMap D hD p q):ActualTraceLpCompletion (Γ:=Γ×K) D hD p)‖=_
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

/-- Exact cancellation of the Haar L² narrowing and enlarged receiver
volume. The constant on the right is independent of r>0. -/
lemma ampNarrowAverage_bound (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)
    (hE0:volume E≠0)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(F:Finset (Γ×K))
    (r:ℝ)(hr:0<r)(f:AmpPhysicalHaar ρ K):
    ‖ampHaarAverageL D hD ρ hDX hU hdis p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F
      (ampNarrow ρ r hr f)‖
    ≤(‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖f‖:=by
  have hED':narrowCell r E⊆D:=narrowCell_subset D hr hED hHom
  have hI:D∩narrowCell r E=narrowCell r E:=inter_eq_right.mpr hED'
  have hpos:volume (D∩narrowCell r E)≠0:=by rw [hI];exact narrowCell_positive hr hE0
  apply (ampHaarAverageL_bound D hD ρ hDX hU hdis p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F hpos (ampNarrow ρ r hr f)).trans
  rw [hI,narrowCell_measure hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),
    Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_inv]
  apply (mul_le_mul_of_nonneg_left (ampNarrow_norm_bound ρ r hr f) (by positivity)).trans
  have hv:0<Real.sqrt (volume E).toReal:=Real.sqrt_pos.mpr (ENNReal.toReal_pos hE0 hEf.ne)
  have hs:0<Real.sqrt (scaleVol d r):=Real.sqrt_pos.mpr (scaleVol_pos hr)
  apply le_of_eq
  field_simp
  ring

/-- Exact rescaled averaged finite matrix tests converge to the desired
quotient Schur matrix, using physical covariance and strong L²
dominated convergence with completely canceled volumes. -/
theorem amp_actual_restriction_cell_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)
    (hMc:∀g,Continuous fun x=>M (x,g)){C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)(hE0:volume E≠0)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (F:Finset (Γ×K))(A:Matrix F F ℂ)(r:ℕ→ℝ)(hr:∀n,0<r n)(hrlim:Tendsto r atTop (𝓝 0)):
    Tendsto (fun n=>ampHaarAverageL D hD ρ hDX hU hdis p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
      (narrowCell_finite (hr n) hEf) F
      (ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))))
      atTop (𝓝 (matrixToSchattenL p F (finiteLabelSchur (fun g:Γ×K=>M (0,g.1)) F A))):=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=ampHaarCoreMap D hD ρ hdis e he q
  let m:Γ→ℂ:=fun g=>M (0,g)
  let hm:∀g,‖m g‖≤C:=fun g=>hC (0,g)
  let z:=matrixToSchattenL p F (finiteLabelSchur (fun g:Γ×K=>m g.1) F A)
  let V (n:ℕ):=ampPhysicalMul ρ (rescaledSymbol (r n) M)
    (hM.comp (scaleProduct_measurable (r n))) (fun x=>hC _) f
  let W:=ampPhysicalMul ρ (fun z=>m z.2) ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) f
  let L (n:ℕ):=ampHaarAverageL D hD ρ hDX hU hdis p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
    (narrowCell_finite (hr n) hEf) F
  have hvw:Tendsto V atTop (𝓝 W):=ampPhysicalMul_rescaled_limit ρ M hM hMc hC0 hC r hrlim f
  have hV (n:ℕ):L n (ampNarrow ρ (r n) (hr n) (V n))=
      L n (ampPhysicalMul ρ M hM hC (ampHaarCoreMap D hD ρ hdis e he
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))) :=by
    congr 1
    rw [←ampPhysicalMul_narrow]
    congr 1
    exact ampNarrow_indicator D hD ρ hdis e he E hE hEf F (r n) (hr n) hHom A
  have hW(n:ℕ):L n (ampNarrow ρ (r n) (hr n) W)=z:=by
    have hn:ampNarrow ρ (r n) (hr n) W=ampPhysicalMul ρ (fun z=>m z.2)
      ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) (ampNarrow ρ (r n) (hr n) f):=by
      funext i j
      exact (haarLabelMul_narrow ρ (r n) (hr n) m hm (f i j)).symm
    rw [hn]
    unfold f q
    rw [ampNarrow_indicator D hD ρ hdis e he E hE hEf F (r n) (hr n) hHom A]
    have hs (q:FiniteCoreSimple (Γ:=Γ×K) D):ampPhysicalMul ρ (fun z=>m z.2)
        ((measurable_of_countable m).comp measurable_snd) (fun z=>hm z.2) (ampHaarCoreMap D hD ρ hdis e he q)=
        ampHaarCoreMap D hD ρ hdis e he (sparseSchurSimple D (fun g:Γ×K=>m g.1) q):=by
      funext i j
      change haarLabelMul ρ m hm (actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j q))=
        actualHaarCoreMap ρ D hD e he hdis (ampSimpleSlice D i j (sparseSchurSimple D (fun g:Γ×K=>m g.1) q))
      rw [ampSimpleSlice_schur,actualHaarCoreMap_schur]
    rw [hs,sparseSchur_indicatorMatrixCore]
    have hED':narrowCell (r n) E⊆D:=narrowCell_subset D (hr n) hED hHom
    have hpos:volume (D∩narrowCell (r n) E)≠0:=by rw [inter_eq_right.mpr hED'];exact narrowCell_positive (hr n) hE0
    exact ampHaarAverage_indicatorMatrix D hD ρ hDX hU hdis e he (narrowCell (r n) E)
      (narrowCell_measurable (hr n) hE) (narrowCell_finite (hr n) hEf) F p hpos _
  have herror(n:ℕ):‖L n (ampNarrow ρ (r n) (hr n) (V n))-z‖≤
      (‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖V n-W‖:=by
    rw [←hW n,←map_sub,←map_sub]
    exact ampNarrowAverage_bound D hD ρ hDX hU hdis p E hE hEf hED hE0 hHom F (r n) (hr n) (V n-W)
  have hlimit:Tendsto (fun n=>L n (ampNarrow ρ (r n) (hr n) (V n))) atTop (𝓝 z):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hh:=tendsto_iff_norm_sub_tendsto_zero.mp hvw
    have hc:=tendsto_const_nhds (f:=(atTop:Filter ℕ)) (x:=‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)
    have ht:=hc.mul hh
    rw [mul_zero] at ht
    exact squeeze_zero (fun n=>norm_nonneg _) herror ht
  exact hlimit.congr hV


include hDX hU in
/-- The actual restriction norm cannot exceed the ambient Fourier
multiplier norm. No general Fourier-to-Schur transference theorem is
assumed: this is a direct physical-dilation proof for the semidirect
product's actual group and genuine trace Lp space. -/
theorem amp_actual_restriction_finiteLabelSchurBound (hDpos:0<volume D)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ×K) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ×K) D hD p)
    (hT:IsAmpActualFourierExtension D hD ρ hdis e he p M hM hC T):
    finiteLabelSchurBound (fun g:Γ×K=>M (0,g.1)) p ‖T‖:=by
  intro F A
  obtain ⟨E,hE,hED,hEpos,hEfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  let r (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr (n:ℕ):0<r n:=by unfold r;positivity
  have hrlim:Tendsto r atTop (𝓝 0):=by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim:=amp_actual_restriction_cell_limit D hD ρ hDX hU hdis e he p M hM hMc hC0 hC
    E hE hEfin hED hEpos.ne' hHom F A r hr hrlim
  have hnorm:=continuous_norm.continuousAt.tendsto.comp hlim
  have hbound:=le_of_tendsto hnorm (Filter.Eventually.of_forall (fun n=>by
    have hEn:D∩narrowCell (r n) E=narrowCell (r n) E:=inter_eq_right.mpr (narrowCell_subset D (hr n) hED hHom)
    have hEn0:volume (D∩narrowCell (r n) E)≠0:=by rw [hEn];exact narrowCell_positive (hr n) hEpos.ne'
    exact amp_actual_fourier_cell_test D hD ρ hDX hU hdis e he p M hM hC T hT
      (narrowCell (r n) E) (narrowCell_measurable (hr n) hE) (narrowCell_finite (hr n) hEfin) hEn0 F A))
  rw [matrixToSchattenL_norm] at hbound
  exact hbound

end
end R407
