import R210.ActualEndpointDuality
import R210.ActualRadialPolygonLower
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2600000

/-- Least genuine strong Lp constant on the dense physical L²∩Lp
domain of the true Fourier-multiplier operator. -/
def endpointConstants (m:Symbol) (p:ℝ):Set ℝ:=
  {K|0≤K∧EndpointBound m p (ENNReal.ofReal K)}

def endpointNorm (m:Symbol) (p:ℝ):ℝ:=sInf (endpointConstants m p)

lemma endpointConstants_bddBelow (m:Symbol) (p:ℝ):BddBelow (endpointConstants m p):=
  ⟨0,fun _ h=>h.1⟩

lemma polygon_norm_dual {N:ℕ} (hN:3≤N) (α:ℝ):
    endpointNorm (polygonSymbol N α) 4=endpointNorm (polygonSymbol N α) (4/3):=by
  have H:endpointConstants (polygonSymbol N α) 4=endpointConstants (polygonSymbol N α) (4/3):=by
    ext K
    change (0≤K∧EndpointBound _ 4 _)↔(0≤K∧EndpointBound _ (4/3) _)
    constructor
    · intro h;exact ⟨h.1,(actual_polygon_endpoint_duality hN α h.1).mp h.2⟩
    · intro h;exact ⟨h.1,(actual_polygon_endpoint_duality hN α h.1).mpr h.2⟩
  unfold endpointNorm
  rw [H]

lemma fourth_norm_bound_energy {f g:Plane→ℂ} (hf:MemLp f 4 volume) (hg:MemLp g 4 volume)
    {K:ℝ} (hK:0≤K) (H:eLpNorm g 4 volume≤ENNReal.ofReal K*eLpNorm f 4 volume):
    (∫ x,‖g x‖^4)≤K^4*(∫ x,‖f x‖^4):=by
  have HH:=ENNReal.rpow_le_rpow H (by norm_num:0≤(4:ℝ))
  simp only [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] at HH
  rw [mul_pow,eLpNorm_pow4_integral hf,eLpNorm_pow4_integral hg,←ENNReal.ofReal_pow hK,
    ←ENNReal.ofReal_mul (pow_nonneg hK _)] at HH
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg hK _) (integral_nonneg fun _=>pow_nonneg (norm_nonneg _) _))).mp HH

theorem actual_polygon_all_bounds_lower:
    ∃ c:ℝ,0<c∧∀ (N:ℕ),3≤N→∀ (α:ℝ) (K:ℝ),
      K∈endpointConstants (polygonSymbol N α) 4→c*Real.log (2+(N:ℝ))≤K:=by
  obtain ⟨c,hc,H⟩:=actual_polygon_lower_fourth
  refine ⟨c,hc,?_⟩
  intro N hN α K hK
  obtain ⟨f,hf2,hf4,hI,hLower⟩:=H N hN α
  let m:=polygonSymbol N α
  let g:=hf2.toLp f
  let y:=pointwiseT m g
  have hg:MemLp g 4 volume:=hf4.ae_eq hf2.coeFn_toLp.symm
  have hy:MemLp y 4 volume:=pointwiseT_Lp4 m (polygonSymbol_compact hN α) g
  have hNorm:=hK.2 g (by simpa using hg)
  norm_num at hNorm
  rw [←eLpNorm_congr_ae (pointwiseT_ae m (polygonSymbol_compact hN α) g),
    eLpNorm_congr_ae hf2.coeFn_toLp] at hNorm
  have HUp:=fourth_norm_bound_energy hf4 hy hK.1 hNorm
  have H1:c^4*(Real.log (2+(N:ℝ)))^4*(∫ x,‖f x‖^4)≤K^4*(∫ x,‖f x‖^4):=hLower.trans HUp
  have H2: (c*Real.log (2+(N:ℝ)))^4≤K^4:=by rw [mul_pow];exact (mul_le_mul_right hI).mp H1
  by_contra! Hn
  exact (not_le.mpr (pow_lt_pow_left₀ Hn hK.1 (by norm_num:4≠0))) H2

/-- Main theorem: two conjugate strong endpoint constants for every
actual inscribed regular N-gon and every rotation, with optimal
logarithmic growth. -/
theorem paper_R210_theorem_1_1 :
    ∃ c C:ℝ,0<c∧0<C∧∀ (N:ℕ),3≤N→∀ α:ℝ,
      c*Real.log (2+(N:ℝ))≤endpointNorm (polygonSymbol N α) 4 ∧
      endpointNorm (polygonSymbol N α) 4=endpointNorm (polygonSymbol N α) (4/3) ∧
      endpointNorm (polygonSymbol N α) (4/3)≤C*Real.log (2+(N:ℝ)):=by
  obtain ⟨c,hc,HL⟩:=actual_polygon_all_bounds_lower
  obtain ⟨C,hC,HU⟩:=actual_polygon_endpoint_four
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN α
  let m:=polygonSymbol N α
  have hlog:0≤Real.log (2+(N:ℝ)):=Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hU:C*Real.log (2+(N:ℝ))∈endpointConstants m 4:=⟨mul_nonneg hC.le hlog,HU N hN α⟩
  have HD:=polygon_norm_dual hN α
  have H1:c*Real.log (2+(N:ℝ))≤endpointNorm m 4:=le_csInf ⟨_,hU⟩ (fun K hK=>HL N hN α K hK)
  have H2:endpointNorm m 4≤C*Real.log (2+(N:ℝ)):=csInf_le (endpointConstants_bddBelow m 4) hU
  exact ⟨H1,HD,HD.symm.trans_le H2⟩

end
end R210.Actual
