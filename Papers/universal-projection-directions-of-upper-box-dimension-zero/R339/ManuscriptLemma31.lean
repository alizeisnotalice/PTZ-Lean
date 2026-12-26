import R339.EndpointBranching
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma endpointSupport_full {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n):
    endpointLaw (D:=D) b n (endpointSupport b n)=1:=by
  rw [endpointLaw,Measure.map_apply (endpointPoint_continuous hb n hn).measurable
    (endpointSupport_compact hb n hn).measurableSet]
  simp [endpointSupport]

lemma endpointPoint_dist_prefix {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    {A N:ℕ}(hN:N < n A)(hEq:ξ∈prefixCylinder A ω):
    dist (endpointPoint b n ξ) (endpointPoint b n ω) ≤ (baseInv b)^N:=by
  apply (dist_pi_le_iff (pow_nonneg (baseInv_pos hb).le _)).mpr
  intro i
  rw [Real.dist_eq]
  exact endpoint_coord_diff_le hb n hn ω ξ hN hEq i

/-- The compact endpoint range really is the measure's topological
support; no hypothesis about positive support is stipulated. -/
lemma endpoint_lawSupport_eq {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n):
    lawSupport (endpointLaw (D:=D) b n)=endpointSupport b n:=by
  ext x
  constructor
  · intro hx
    by_contra h
    have hClosed:IsClosed (endpointSupport (D:=D) b n):=(endpointSupport_compact hb n hn).isClosed
    obtain ⟨r,hr,hrx⟩:=Metric.isOpen_iff.mp hClosed.isOpen_compl x h
    haveI:=endpointLaw_probability (D:=D) hb n hn
    have hFull:=endpointSupport_full (D:=D) hb n hn
    have hNull:endpointLaw (D:=D) b n (endpointSupport b n)ᶜ=0:=by
      rw [measure_compl (endpointSupport_compact hb n hn).measurableSet (by simp),measure_univ,hFull,tsub_self]
    exact (not_lt_of_ge (measure_mono_null hrx hNull).le) (hx r hr)
  · rintro ⟨ω,rfl⟩ r hr
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)
    obtain ⟨N,hN⟩:=(ht.eventually (Iio_mem_nhds hr)).exists
    let A:=N+1
    have hAN:N < n A:=lt_of_lt_of_le (Nat.lt_succ_self N) (hn.id_le A)
    have hSub:prefixCylinder A ω⊆(endpointPoint b n)⁻¹' ball (endpointPoint b n ω) r:=fun ξ hξ=>
      (endpointPoint_dist_prefix hb n hn ω ξ hAN hξ).trans_lt hN
    have H:0 < pathMeasure D (prefixCylinder A ω):=by
      rw [prefixCylinder_mass]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
    rw [endpointLaw,Measure.map_apply (endpointPoint_continuous hb n hn).measurable measurableSet_ball]
    exact H.trans_le (measure_mono hSub)

/-- The literal original numbered Lemma 3.1 of public v2, expressed
using its genuine endpoint law, ordinary dyadic radius index j,
unrestricted admissible active sequence, exact printed constants,
and its Borel subset-of-support premise. -/
theorem manuscript_lemma_3_1 {D B M j:ℕ}(hD:0 < D)(hM:0 < M)
    (hb:(32:ℝ)*Real.sqrt (D:ℝ) ≤ ((2^B:ℕ):ℝ))
    (n:ℕ→ℕ)(hn:StrictMono n)(hn0:0 < n 0)
    (hGap:∀a:ℕ,a+M ≤ j/B→∃i:ℕ,a < n i∧n i ≤ a+M)
    (ℓ:ℕ)(Θ:Set (Param D))(hΘ:MeasurableSet Θ)
    (hSupp:Θ⊆lawSupport (endpointLaw (2^B) n))
    (hSing:∀x∈Θ,ℓ ≤ (endpointSingularScales Θ x j (endpointBeta D B M)).card):
    endpointLaw (2^B) n Θ ≤ ENNReal.ofReal (endpointConst D B M*(2:ℝ)^(-endpointBeta D B M*(ℓ:ℝ))):=
  literal_finite_branching hD hM hb n hn hn0 hGap ℓ Θ hΘ hSing
end
end R339.Actual
