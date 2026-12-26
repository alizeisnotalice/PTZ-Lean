import R157.ActualNilpotentData
namespace R157
open Set MeasureTheory
open scoped ENNReal Topology
noncomputable section
variable {d:ℕ}{D:DilationData d}{T:TileData D}
def annularCount (D:DilationData d)(a b:ℝ):ℕ:=1+Int.toNat ⌊Real.log (b/a)/Real.log (1/D.c)⌋
def frequencyCoverCount (P:CutWaveletData T):ℕ:=(latticeBox (d+1) P.n).card
/-- The literal source real norm bound beta ≤ M₀ sqrt(C_K J_K),
with the actual explicit finite lattice covering count. -/
theorem actualNilpotentChart_real_bound (P:CutWaveletData T){a b:ℝ}(ha:0<a)(hab:a≤b)
    (hK:∀x∈P.K,a≤D.star x∧D.star x≤b):
    ‖actualNilpotentChart P‖≤P.M*Real.sqrt ((frequencyCoverCount P:ℝ)*(annularCount D a b:ℝ)):=by
  have h:=actualNilpotentChart_annular_bound P ha hab hK
  change ‖actualNilpotentChart P‖≤Real.sqrt (((annularCount D a b:ℝ≥0∞)*ENNReal.ofReal (P.M^2)*
    (frequencyCoverCount P:ℝ≥0∞)).toReal) at h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sq_nonneg P.M)] at h
  have he:(annularCount D a b:ℝ)*P.M^2*(frequencyCoverCount P:ℝ)=
    P.M^2*((frequencyCoverCount P:ℝ)*(annularCount D a b:ℝ)):=by ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq P.Mnonneg] at h
  exact h
end
end R157
