import R17.GeneralActualSingular
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000

/-- Literal source Theorem 2.1: genuine arbitrary-cardinality
convex-body and bounded-density families; every nonempty positive
interval, all signed integrable BV data; actual local integrability,
total variation, singular measure domination and exact triple-cube
localization, with the actual strong value estimate in q-th moment
form. The constants depend only on structural parameters. -/
theorem actual_general_full_BV (n:ℕ)(hd:2≤n+1){B ρ δ:ℝ}
    (hB:0≤B)(hρ:0<ρ)(hδ:0<δ):
    ∃ C:ℝ,0<C ∧∀ {I0:Type*}[Nonempty I0](F:I0→GeneralPair (n+1) B ρ δ)
      (g:X (n+1)→ℝ)(hg:Integrable g volume)(G:PolarGradient univ g)
      {J:Set ℝ}(hJn:J.Nonempty)(hJp:J⊆Ioi 0)(hJc:OrdConnected J),
      LocallyIntegrable (generalBand F g J) volume ∧
      ∃ K:PolarGradient univ (generalBand F g J),
        K.mass univ≤ENNReal.ofReal C*G.mass univ ∧
        K.mass.singularPart volume≤ENNReal.ofReal C • G.mass.singularPart volume ∧
        (∀t:ℝ,0<t→J⊆Ioc 0 t→∀c:X (n+1),∀r:ℝ,0<r→t≤(2*r)/4→
          K.mass (openCube c r)≤ENNReal.ofReal C*G.mass (openCube c (3*r))) ∧
        ((∫⁻x,ENNReal.ofReal (|generalBand F g J x|^(bvSobolevExponent (n+1))) ∂volume)≤
          (ENNReal.ofReal (generalKernelBallRatio (n+1) B))^(bvSobolevExponent (n+1))*
          ENNReal.ofReal ((2*((1+(1:ℝ))^(n+1))*(3:ℝ)^(n+1))*(bvSobolevExponent (n+1))*(2:ℝ)^(bvSobolevExponent (n+1)-1)/(bvSobolevExponent (n+1)-1))*
          ∫⁻x,ENNReal.ofReal (|g x|^(bvSobolevExponent (n+1))) ∂volume):=by
  let d:=n+1
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  obtain ⟨A,hA,HA⟩:=general_actual_global_BV n hd hB hρ hδ
  let D:=localCubeFactor d A
  let E:=singularCubeFactor d A
  have hD:0<D:=localCubeFactor_pos hA (by omega:d>0)
  have hE:0<E:=singularCubeFactor_pos hA (by omega:d>0)
  let C:=A+D+E
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro I0 _ F g hg G J hJn hJp hJc
  have hGlobal:GlobalSignedBandBudget (fun T f=>generalBand F f T) A:=by
    intro T hTc hTn hTp f hf H
    exact HA F f hf H hTn (fun r hr=>hTp hr) hTc.ordConnected
  obtain ⟨hLoc,K,hK⟩:=HA F g hg G hJn (fun r hr=>hJp hr) hJc
  refine ⟨hLoc,K,hK.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _),?_,?_,?_⟩
  · exact (general_actual_singular_from_global F hρ.le hA hGlobal hJc.convex hJn hJp hg G K).trans
      (by apply Measure.le_iff.mpr;intro S hS;rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
          exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _)
  · intro t ht hJt c r hr htr
    exact (general_actual_local_from_global F hρ.le hA hGlobal hJc.convex hJn ht hJt hg G K c hr (by linarith)).trans
      (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (by unfold C;linarith)) _)
  · exact general_actual_strong_endpoint n hd hB hρ hδ F g hg G hJn (fun r hr=>hJp hr) hJc

end
end R17
