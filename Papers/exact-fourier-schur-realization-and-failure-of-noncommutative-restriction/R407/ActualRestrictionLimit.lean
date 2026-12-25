import R407.ActualRestrictionTest
namespace R407
open MeasureTheory Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology
noncomputable section
open Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.seminormedAddCommGroup Matrix.normedSpace
set_option maxHeartbeats 5700000
set_option synthInstance.maxHeartbeats 420000
variable {Γ:Type*}[Group Γ][Countable Γ][MeasurableSpace Γ][MeasurableSingletonClass Γ]
variable {d:ℕ}(D:Set (RealMat d))(hD:MeasurableSet D)
variable [TopologicalSpace Γ][DiscreteTopology Γ][BorelSpace Γ]
variable (ρ:Γ→*SpecialLinearGroup (Fin d) ℝ)
variable (hDX:D⊆nonsingular d)(hU:∀x∈nonsingular d,∃! x':D×Γ,realDualAct ρ x'.2 x'.1.val=x)
variable (hdis:∀h:RealMat d→ℝ≥0∞,Measurable h→∫⁻ξ,h ξ ∂volume=∫⁻x in D,∑'g:Γ,h (realDualAct ρ g x) ∂volume)
variable (e:D×Γ≃ᵐnonsingular d)(he:∀x:D×Γ,(e x).val=realDualAct ρ x.2 x.1.val)
variable (p:ℝ)[Fact (1≤p)]

/-- Exact cancellation of the Haar L² narrowing and enlarged receiver
volume. The constant on the right is independent of r>0. -/
lemma narrowAverage_bound (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)
    (hE0:volume E≠0)(hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)(F:Finset Γ)
    (r:ℝ)(hr:0<r)(f:HaarHilbert (actualHaar ρ)):
    ‖localHaarAverageL D hD p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F ρ hDX hU hdis
      (haarNarrow ρ r hr f)‖
    ≤(‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖f‖:=by
  have hED':narrowCell r E⊆D:=narrowCell_subset D hr hED hHom
  have hI:D∩narrowCell r E=narrowCell r E:=inter_eq_right.mpr hED'
  have hpos:volume (D∩narrowCell r E)≠0:=by rw [hI];exact narrowCell_positive hr hE0
  apply (localHaarAverageL_bound D hD p (narrowCell r E) (narrowCell_measurable hr hE) (narrowCell_finite hr hEf) F ρ hDX hU hdis hpos (haarNarrow ρ r hr f)).trans
  rw [hI,narrowCell_measure hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),
    Real.sqrt_mul (inv_nonneg.mpr (scaleVol_pos (d:=d) hr).le),Real.sqrt_inv,haarNarrow_norm]
  have hv:0<Real.sqrt (volume E).toReal:=Real.sqrt_pos.mpr (ENNReal.toReal_pos hE0 hEf.ne)
  have hs:0<Real.sqrt (scaleVol d r):=Real.sqrt_pos.mpr (scaleVol_pos hr)
  apply le_of_eq
  field_simp
  ring

/-- Exact rescaled averaged finite matrix tests converge to the desired
quotient Schur matrix, using physical covariance and strong L²
dominated convergence with completely canceled volumes. -/
theorem actual_restriction_cell_limit (M:RealMat d×Γ→ℂ)(hM:Measurable M)
    (hMc:∀g,Continuous fun x=>M (x,g)){C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (E:Set (RealMat d))(hE:MeasurableSet E)(hEf:volume E<∞)(hED:E⊆D)(hE0:volume E≠0)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (F:Finset Γ)(A:Matrix F F ℂ)(r:ℕ→ℝ)(hr:∀n,0<r n)(hrlim:Tendsto r atTop (𝓝 0)):
    Tendsto (fun n=>localHaarAverageL D hD p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
      (narrowCell_finite (hr n) hEf) F ρ hDX hU hdis
      (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))))
      atTop (𝓝 (matrixToSchattenL p F (finiteLabelSchur (fun g=>M (0,g)) F A))):=by
  let q:=indicatorMatrixCore D hD E hE hEf F A
  let f:=actualHaarCoreMap ρ D hD e he hdis q
  let m:Γ→ℂ:=fun g=>M (0,g)
  let hm:∀g,‖m g‖≤C:=fun g=>hC (0,g)
  let z:=matrixToSchattenL p F (finiteLabelSchur m F A)
  let V (n:ℕ):=haarGeneralMul ρ (rescaledSymbol (r n) M)
    (hM.comp (scaleProduct_measurable (r n))) (fun x=>hC _) f
  let W:=haarLabelMul ρ m hm f
  let L (n:ℕ):=localHaarAverageL D hD p (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
    (narrowCell_finite (hr n) hEf) F ρ hDX hU hdis
  have hvw:Tendsto V atTop (𝓝 W):=haarGeneralMul_rescaled_limit ρ M hM hMc hC0 hC r hrlim f
  have hV (n:ℕ):L n (haarNarrow ρ (r n) (hr n) (V n))=
      L n (haarGeneralMul ρ M hM hC (actualHaarCoreMap ρ D hD e he hdis
        (indicatorMatrixCore D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
          (narrowCell_finite (hr n) hEf) F A))) :=by
    congr 1
    rw [←haarGeneralMul_narrow]
    congr 1
    exact haarNarrow_indicator D hD ρ e he hdis (r n) (hr n) E hE hEf hHom F A
  have hW(n:ℕ):L n (haarNarrow ρ (r n) (hr n) W)=z:=by
    unfold W m hm f q
    rw [←haarLabelMul_narrow,haarNarrow_indicator D hD ρ e he hdis (r n) (hr n) E hE hEf hHom F A,
      actualHaarCoreMap_schur,sparseSchur_indicatorMatrixCore]
    have hED':narrowCell (r n) E⊆D:=narrowCell_subset D (hr n) hED hHom
    have hpos:volume (D∩narrowCell (r n) E)≠0:=by rw [inter_eq_right.mpr hED'];exact narrowCell_positive (hr n) hE0
    exact localHaarAverage_indicatorMatrix D hD (narrowCell (r n) E) (narrowCell_measurable (hr n) hE)
      (narrowCell_finite (hr n) hEf) F p ρ hDX hU hdis e he hpos _
  have herror(n:ℕ):‖L n (haarNarrow ρ (r n) (hr n) (V n))-z‖≤
      (‖matrixToSchattenL p F‖*(Real.sqrt (volume E).toReal)⁻¹)*‖V n-W‖:=by
    rw [←hW n,←map_sub,←map_sub]
    exact narrowAverage_bound D hD ρ hDX hU hdis p E hE hEf hED hE0 hHom F (r n) (hr n) (V n-W)
  have hlimit:Tendsto (fun n=>L n (haarNarrow ρ (r n) (hr n) (V n))) atTop (𝓝 z):=by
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
theorem actual_restriction_finiteLabelSchurBound (hDpos:0<volume D)
    (hHom:∀r:ℝ,0<r→∀x:RealMat d,r•x∈D↔x∈D)
    (M:RealMat d×Γ→ℂ)(hM:Measurable M)(hMc:∀g,Continuous fun x=>M (x,g))
    {C:ℝ}(hC0:0≤C)(hC:∀z,‖M z‖≤C)
    (T:ActualTraceLpCompletion (Γ:=Γ) D hD p→L[ℂ]ActualTraceLpCompletion (Γ:=Γ) D hD p)
    (hT:IsActualFourierExtension D hD ρ hdis e he p M hM hC T):
    finiteLabelSchurBound (fun g=>M (0,g)) p ‖T‖:=by
  intro F A
  obtain ⟨E,hE,hED,hEpos,hEfin⟩:=Measure.exists_subset_measure_lt_top hD hDpos
  let r (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
  have hr (n:ℕ):0<r n:=by unfold r;positivity
  have hrlim:Tendsto r atTop (𝓝 0):=by
    exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim:=actual_restriction_cell_limit D hD ρ hDX hU hdis e he p M hM hMc hC0 hC
    E hE hEfin hED hEpos.ne' hHom F A r hr hrlim
  have hnorm:=continuous_norm.continuousAt.tendsto.comp hlim
  have hbound:=le_of_tendsto hnorm (Filter.Eventually.of_forall (fun n=>by
    have hEn:D∩narrowCell (r n) E=narrowCell (r n) E:=inter_eq_right.mpr (narrowCell_subset D (hr n) hED hHom)
    have hEn0:volume (D∩narrowCell (r n) E)≠0:=by rw [hEn];exact narrowCell_positive (hr n) hEpos.ne'
    exact actual_fourier_cell_test D hD ρ hDX hU hdis e he p M hM hC T hT
      (narrowCell (r n) E) (narrowCell_measurable (hr n) hE) (narrowCell_finite (hr n) hEfin) hEn0 F A))
  rw [matrixToSchattenL_norm] at hbound
  exact hbound

end
end R407
