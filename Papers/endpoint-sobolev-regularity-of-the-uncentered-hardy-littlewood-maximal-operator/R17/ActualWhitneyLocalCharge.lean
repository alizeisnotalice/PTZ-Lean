import R17.WhitneyDistanceLayers
import R17.ActualTailGradientEstimate
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

def whitneyMeshRadius (d:ℕ)(R:ℝ)(m:ℕ):ℝ:=whitneyRadius R m/(32*(d:ℝ))
def whitneyBandRadius (d:ℕ)(A R:ℝ)(m:ℕ):ℝ:=whitneyMeshRadius d R m/(1+A)

/-- Actual local-TV charge on a possibly arbitrarily complicated open
exceptional set. A countable family of distance layers and the true
compact cube meshes replace a tacit Whitney decomposition. If the
output agrees with its actual local small band on each layer, its
Lebesgue-a.c. variation there is paid by input variation on the
exceptional set within the original triple cube. -/
theorem actual_whitney_contact_charge (hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃C:ℝ,0<C∧∀α:ℝ,a≤α→α≤A→∀g:X d→ℝ,Integrable g volume→
    ∀G:PolarGradient univ g,∀U:PolarGradient univ (actualMaxReal α g),
    LocallyIntegrable (actualMaxReal α g) volume→U.mass≪volume→
    ∀O E:Set (X d),IsOpen O→MeasurableSet E→∀c:X d,∀R:ℝ,0<R→
      E⊆closedCube c R∩{x|0< infDist x Oᶜ ∧ infDist x Oᶜ ≤ R}→
      (∀m:ℕ,∀ᵐx ∂(volume:Measure (X d)).restrict (E∩whitneyLayer O (closedCube c R) R m),
        actualMaxReal α g x=signedBand (Ioc 0 (whitneyBandRadius d A R m)) α g x)→
      U.mass E≤ENNReal.ofReal C*G.mass (O∩openCube c (3*R)):=by
  obtain ⟨C0,hC0,HL⟩:=actual_signed_halfBands_BV d hd a A ha hA
  obtain ⟨C1,hC1,HC⟩:=actual_smallBand_cube_local_BV hd a A ha hA
  let D:=C1*(9:ℝ)^d
  have hD:0<D:=by unfold D;positivity
  let C:=D*3
  have hC:0<C:=by unfold C;positivity
  have hd0:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hA0:0<A:=ha.trans_le hA
  refine ⟨C,hC,?_⟩
  intro α hα hαA g hg G U hUloc hUac O E hO hE c R hR hSub hContact
  have hK:IsCompact (closedCube c R):=closedCube_isCompact c hR.le
  have hCov:E⊆⋃m:ℕ,E∩whitneyLayer O (closedCube c R) R m:=by
    intro x hx
    obtain ⟨m,hm⟩:=mem_iUnion.mp (whitneyLayer_covers O (closedCube c R) hR (hSub hx))
    exact mem_iUnion.mpr ⟨m,hx,hm⟩
  have hL(m:ℕ):U.mass (E∩whitneyLayer O (closedCube c R) R m)≤
      ENNReal.ofReal D*G.mass (whitneyOuterLayer O c R m):=by
    let s:=whitneyMeshRadius d R m
    let t:=whitneyBandRadius d A R m
    have hs:0<s:=by unfold s whitneyMeshRadius;have:=whitneyRadius_pos hR m;positivity
    have ht:0<t:=by unfold t whitneyBandRadius;change 0<s/(1+A);positivity
    have hthick:cthickening (4*(d:ℝ)*s) (whitneyLayer O (closedCube c R) R m)⊆whitneyOuterLayer O c R m:=by
      have he:4*(d:ℝ)*s=whitneyRadius R m/8:=by unfold s whitneyMeshRadius;field_simp <;> ring
      rw [he]
      exact whitney_layer_buffer O c hR m
    obtain ⟨hSloc,S,hS⟩:=HL α hα hαA t ht g hg G _ (Or.inl rfl)
    have hKc:=whitneyLayer_compact (O:=O) hK R m
    have hMass:=measure_small_cover_estimate S.mass G.mass hC1.le hs hKc
      (whitneyOuterLayer_open O c R m) hthick (fun z=>
        HC α hα hαA t ht g hg G S z s hs (by
          change (1+A)*(s/(1+A))≤s
          rw [mul_div_cancel₀ _ (by linarith:1+A≠0)]))
    have hU:=actualBV_ac_contact_mass_le hUloc hSloc U S hUac (hE.inter hKc.measurableSet) (hContact m)
    exact hU.trans ((measure_mono inter_subset_right).trans hMass)
  calc
    _≤U.mass (⋃m:ℕ,E∩whitneyLayer O (closedCube c R) R m):=measure_mono hCov
    _≤∑'m:ℕ,U.mass (E∩whitneyLayer O (closedCube c R) R m):=measure_iUnion_le _
    _≤∑'m:ℕ,ENNReal.ofReal D*G.mass (whitneyOuterLayer O c R m):=ENNReal.tsum_le_tsum hL
    _=ENNReal.ofReal D*(∑'m:ℕ,G.mass (whitneyOuterLayer O c R m)):=by rw [ENNReal.tsum_mul_left]
    _≤ENNReal.ofReal D*((3:ℝ≥0∞)*G.mass (O∩openCube c (3*R))):=
      mul_le_mul_left' (whitney_outer_measure_sum G.mass O c hR hO) _
    _=_:=by rw [←mul_assoc,←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul hD.le]

end
end R17
