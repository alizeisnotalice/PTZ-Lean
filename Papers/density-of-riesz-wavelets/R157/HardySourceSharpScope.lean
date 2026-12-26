import R157.HardySourceSquareScope
namespace R157
open Set Filter Function MeasureTheory
open scoped ENNReal lp InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
variable {d m n:ℕ}{A:Aut (d+1)}

def hardySymbolNormSet (P:HardyMatrixData m n):Set ℝ:=
  {t|∃z:ℂ,‖z‖<1∧t=‖hardySymbol P.coeff z‖}
def hardySymbolSup (P:HardyMatrixData m n):ℝ:=sSup (hardySymbolNormSet P)
lemma hardySymbolNormSet_nonempty (P:HardyMatrixData m n):(hardySymbolNormSet P).Nonempty:=
  ⟨_,0,by norm_num,rfl⟩
lemma hardySymbolNormSet_bdd (P:HardyMatrixData m n)(C:ℝ)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C):BddAbove (hardySymbolNormSet P):=
  ⟨C,fun t ⟨z,hz,ht⟩=>ht.symm ▸ hP z hz⟩
lemma hardySymbolSup_le (P:HardyMatrixData m n)(C:ℝ)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C):
    hardySymbolSup P≤C:=
  csSup_le (hardySymbolNormSet_nonempty P) (fun t ⟨z,hz,ht⟩=>ht.symm ▸ hP z hz)
lemma hardySymbolSup_bounds (P:HardyMatrixData m n)(C:ℝ)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)(z:ℂ)(hz:‖z‖<1):
    ‖hardySymbol P.coeff z‖≤hardySymbolSup P:=
  le_csSup (hardySymbolNormSet_bdd P C hP) ⟨z,hz,rfl⟩
lemma hardySymbolSup_nonneg (P:HardyMatrixData m n)(C:ℝ)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C):
    0≤hardySymbolSup P:=
  (norm_nonneg _).trans (hardySymbolSup_bounds P C hP 0 (by norm_num))

theorem actual_Hardy_physical_right_norm_characterization
    (R:ReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (Q:HardyMatrixData n m)(D:ℝ)(hD:0≤D)(hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖≤D):
    ‖boundedHardyPhysicalRight M hA hexp R Q D hD hQ‖≤D∧
      ∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖≤‖boundedHardyPhysicalRight M hA hexp R Q D hD hQ‖:=by
  refine ⟨boundedHardyPhysicalRight_norm M hA hexp R Q D hD hQ,?_⟩
  rw [boundedHardyPhysicalRight_norm_exact M hA hexp R Q D hD hQ]
  exact boundedHardyWholeChain_norm_lower M hA hexp Q D hD hQ

/-- Literal sharp squared Riesz constants on the source affine atoms.
The inverse-symbol coefficient array is actual and its symbol is the
actual pointwise inverse. Both suprema are over the genuine complex
unit disk. The reindexing of the translation sign is an exact isometry.
Only the source square case is asserted. -/
theorem actual_source_square_Hardy_sharp_bounds
    (R:SourceReferenceMultiwavelet A m)(hm:0<m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m m)(C c:ℝ)(hC:0≤C)(hc:0<c)
    (hP:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤C)
    (hRow:∀z:ℂ,‖z‖ < 1 → ∀v:VChannel m,c*‖v‖≤‖(hardySymbol P.coeff z).adjoint v‖):
    ∃Q:HardyMatrixData m m,
      (∀z:ℂ,‖z‖ < 1 → hardySymbol Q.coeff z*hardySymbol P.coeff z=1∧
                        hardySymbol P.coeff z*hardySymbol Q.coeff z=1)∧
      ∃S:ℓ²(MultiIndex (d+1) m,ℂ)≃L[ℂ]FreqL2 (d+1),
        (∀v:MultiIndex (d+1) m,S (lp.single 2 v 1)=actualSpatialAffine A v.1.1 (-v.1.2)
          (sourceHardyGenerator R P v.2))∧
        (∀B:ℝ,0≤B→((∀x,‖S x‖^2≤B*‖x‖^2)↔(hardySymbolSup P)^2≤B))∧
        (∀L:ℝ,0≤L→((∀x,L*‖x‖^2≤‖S x‖^2)↔L≤((hardySymbolSup Q)^2)⁻¹)):=by
  classical
  obtain ⟨Q,hInv⟩:=actual_square_Hardy_analytic_inverse P hc hRow
  have hQ:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖≤c⁻¹:=fun z hz=>(hInv z hz).2.2
  let p:=hardySymbolSup P
  let q:=hardySymbolSup Q
  have hp:0≤p:=hardySymbolSup_nonneg P C hP
  have hq:0≤q:=hardySymbolSup_nonneg Q c⁻¹ hQ
  have hpB:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol P.coeff z‖≤p:=hardySymbolSup_bounds P C hP
  have hqB:∀z:ℂ,‖z‖ < 1 → ‖hardySymbol Q.coeff z‖≤q:=hardySymbolSup_bounds Q c⁻¹ hQ
  let R0:=plusReferenceFromSource R
  let S0:=boundedHardyPhysicalSynthesis M R0 P hA hexp p hp hpB
  let T0:=boundedHardyPhysicalRight M hA hexp R0 Q q hq hqB
  have hST:S0.comp T0=1:=by
    apply boundedHardyPhysical_right
    intro z hz v
    change (hardySymbol P.coeff z*hardySymbol Q.coeff z) v=v
    rw [(hInv z hz).2.1]
    rfl
  have hTS:T0.comp S0=1:=by
    apply boundedHardyPhysical_left
    intro z hz v
    change (hardySymbol Q.coeff z*hardySymbol P.coeff z) v=v
    rw [(hInv z hz).1]
    rfl
  let U:=ContinuousLinearEquiv.equivOfInverse S0 T0 (fun x=>DFunLike.congr_fun hTS x)
    (fun y=>DFunLike.congr_fun hST y)
  let e:=lpReindex (E:=ℂ) (multiNegateIndex (d+1) m)
  let S:=e.toContinuousLinearEquiv.trans U
  have hSN:‖S0‖=p:=by
    have H:=actual_Hardy_physical_norm_characterization M hA hexp R0 P p hp hpB
    refine le_antisymm H.1 ?_
    exact hardySymbolSup_le P ‖S0‖ H.2
  have hTN:‖T0‖=q:=by
    have H:=actual_Hardy_physical_right_norm_characterization R0 M hA hexp Q q hq hqB
    refine le_antisymm H.1 ?_
    exact hardySymbolSup_le Q ‖T0‖ H.2
  have hTpos:0<‖T0‖:=by
    apply norm_pos_iff.mpr
    intro hZ
    let v:MultiIndex (d+1) m:=((0,0),⟨0,hm⟩)
    let x:ℓ²(MultiIndex (d+1) m,ℂ):=lp.single 2 v 1
    have H:=DFunLike.congr_fun hTS x
    change T0 (S0 x)=x at H
    rw [hZ,ContinuousLinearMap.zero_apply] at H
    have H':(0:ℓ²(MultiIndex (d+1) m,ℂ)) v=x v:=congrArg (fun y=>y v) H
    simp [x,lp.single_apply_self] at H'
  refine ⟨Q,fun z hz=>⟨(hInv z hz).1,(hInv z hz).2.1⟩,S,?_ ,?_ ,?_⟩
  · intro v
    change S0 (e (lp.single 2 v 1))=_
    rw [lpReindex_single,boundedHardyPhysicalSynthesis_actual M R0 P hA hexp p hp hpB]
    rfl
  · intro B hB
    change (∀x,‖S x‖^2≤B*‖x‖^2)↔p^2≤B
    rw [←hSN,←actual_squared_operator_upper_iff S0 hB]
    constructor
    · intro H x
      have H':=H (e.symm x)
      change ‖S0 (e (e.symm x))‖^2≤B*‖e.symm x‖^2 at H'
      rwa [e.apply_symm_apply,e.symm.norm_map] at H'
    · intro H x
      change ‖S0 (e x)‖^2≤B*‖x‖^2
      simpa only [e.norm_map] using H (e x)
  · intro L hL
    change (∀x,L*‖x‖^2≤‖S x‖^2)↔L≤(q^2)⁻¹
    rw [←hTN,←actual_squared_operator_lower_iff S0 T0
      (fun y=>DFunLike.congr_fun hST y) (fun x=>DFunLike.congr_fun hTS x) hTpos hL]
    constructor
    · intro H x
      have H':=H (e.symm x)
      change L*‖e.symm x‖^2≤‖S0 (e (e.symm x))‖^2 at H'
      rwa [e.apply_symm_apply,e.symm.norm_map] at H'
    · intro H x
      change L*‖x‖^2≤‖S0 (e x)‖^2
      simpa only [e.norm_map] using H (e x)
end
end R157
