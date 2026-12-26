import R157.HardySourceSquareScope
namespace R157
open Set Filter Function
open scoped ENNReal lp
noncomputable section
set_option maxHeartbeats 1000000
variable {d m:ℕ}{A:Aut (d+1)}

/-- The source condition P,P⁻¹∈H∞: actual bounded analytic matrix
coefficient arrays, inverse identities at every interior point. -/
def SourceSquareSymbolInvertible (P:HardyMatrixData m m):Prop:=
  ∃Q:HardyMatrixData m m,∃C D:ℝ,0≤C∧0≤D∧
      (∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)∧
      (∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖≤D)∧
      (∀z:ℂ,‖z‖ < 1 → hardySymbol P.coeff z*hardySymbol Q.coeff z=1∧
        hardySymbol Q.coeff z*hardySymbol P.coeff z=1)

/-- The literal third equivalent square characterization of original
Theorem 6.1, P and its actual analytic inverse both uniformly bounded. -/
theorem actual_source_square_Hardy_inverse_iff (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m m):
    SourceHardyFrame R P↔SourceSquareSymbolInvertible P:=by
  rw [sourceHardyFrame_iff]
  constructor
  · rintro ⟨S,hS,hSurj⟩
    obtain ⟨c,hc,hR⟩:=actual_physical_Hardy_frame_necessary M (plusReferenceFromSource R) P hA hexp S hS hSurj
    have hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤‖S‖:=by
      intro z hz
      rw [←ContinuousLinearMap.adjoint.norm_map (hardySymbol P.coeff z)]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun v=>(hR z hz v).2)
    obtain ⟨Q,hQ⟩:=actual_square_Hardy_analytic_inverse P hc (fun z hz v=>(hR z hz v).1)
    exact ⟨Q,‖S‖,c⁻¹,norm_nonneg _,inv_nonneg.mpr hc.le,hP,fun z hz=>(hQ z hz).2.2,
      fun z hz=>⟨(hQ z hz).2.1,(hQ z hz).1⟩⟩
  · rintro ⟨Q,C,D,hC,hD,hP,hQ,hInv⟩
    obtain ⟨S,hS,hSurj,_⟩:=actual_Hardy_frame_from_right_inverse M hA hexp
      (plusReferenceFromSource R) P Q C D hC hD hP hQ (fun z hz v=>by
       change (hardySymbol P.coeff z*hardySymbol Q.coeff z) v=v
       rw [(hInv z hz).1]
       rfl)
    exact ⟨S,hS,hSurj⟩
end
end R157
