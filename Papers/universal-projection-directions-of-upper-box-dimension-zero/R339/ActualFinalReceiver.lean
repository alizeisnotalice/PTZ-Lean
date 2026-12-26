import R339.ActualSupportTransport
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Grassmannian probability, using the standard rank-k symmetric
idempotent real matrix representation. All the probability mass is on
the compact upper-box-zero support. -/
def GrassmannLawSupport (k m:ℕ)(ν:Measure (Param ((k+m)*(k+m)))):Prop:=
  IsProbabilityMeasure ν ∧ (∀x,ν {x}=0) ∧ IsCompact (lawSupport ν) ∧
    UpperBoxZero (lawSupport ν) ∧ lawSupport ν⊆ GrassmannMatrices k m∧ν (lawSupport ν)=1

def UniversalMeasureProperty (k m:ℕ)(ν:Measure (Param ((k+m)*(k+m)))):Prop:=
  ∀σ:Measure (Param (k+m)),IsFiniteMeasure σ→0<σ univ→
    ∀ᵐ p∂ν,lowerMeasureDim (σ.map (orthogonalAction (k:=k) (m:=m) p))=
      min (k:ℝ≥0∞) (lowerMeasureDim σ)

def UniversalAnalyticSetProperty (k m:ℕ)(ν:Measure (Param ((k+m)*(k+m)))):Prop:=
  ∀E:Set (Param (k+m)),AnalyticSet E→
    ∀ᵐ p∂ν,dimH (orthogonalAction (k:=k) (m:=m) p '' E)=min (k:ℝ≥0∞) (dimH E)

/-- Actual source-specific projection law on the genuine Grassmannian
projector realization, with the *only* external deep dependency shown.
The theorem does not assume the target dimension formula. -/
theorem actual_grassmann_measure_law_of_CSWZ {k m B:ℕ}(hk:0<k)(hm:0 < m)(hB:3 ≤ B)
    (hExternal:CSWZDiscreteInput B k m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν ∧ UniversalMeasureProperty k m ν:=by
  obtain ⟨gaps,hg,hmono,hTop,hLaw⟩:=actual_universal_digit_law_of_CSWWZ hk hm hB hExternal
  let b:ℕ:=2^B
  let n:=fun a=>activeLevel B gaps (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hg).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hn0:0<n 0:=(by norm_num:0<1).trans_le (id_le_activeLevel hg 1)
  have hb:4≤ b:=by unfold b;exact (show 4≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hD:0<k*m:=Nat.mul_pos hk hm
  let μ:=digitLaw (D:=k*m) b n
  haveI:IsProbabilityMeasure μ:=digitLaw_probability hb n hn
  let S:=digitSupport (D:=k*m) b n
  let f:=grassmannChart (k:=k) (m:=m)
  let ν:=μ.map f
  have hf:Continuous f:=grassmannChart_contDiff.continuous
  have hEmbed:MeasurableEmbedding f:=hf.measurableEmbedding grassmannChart_injective
  have hS:IsCompact S:=digitSupport_compact hb n hn
  have hFull:μ S=1:=digitSupport_full hb n hn
  have hSupport:lawSupport μ=S:=actual_lawSupport_eq hb n hn
  have hSunit:S⊆unitCube (k*m):=actual_digit_support_unit hb n hn hn0
  have hSupport':lawSupport ν=f '' S:=lawSupport_map_image μ S hS hFull hSupport f hf
  have hComp:IsCompact (f '' S):=hS.image hf
  have hFull':ν (f '' S)=1:=by
    unfold ν
    rw [Measure.map_apply hf.measurable hComp.measurableSet,
      Set.preimage_image_eq _ grassmannChart_injective]
    exact hFull
  have hBox:UpperBoxZero (f '' S):=by
    obtain ⟨L,hL⟩:=grassmannChart_lipschitzOn (k:=k) (m:=m)
    exact upperBoxZero_lipschitzOn_image S (actual_upperBoxZero (by omega:2≤B) gaps hg hTop) f L (hL.mono hSunit)
  refine ⟨ν,⟨isProbabilityMeasure_map hf.measurable.aemeasurable,
    map_nonatomic_of_injective μ f hf.measurable grassmannChart_injective (digitLaw_singleton_zero hD hb n hn),
    ?_,?_ ,?_ ,?_⟩,?_⟩
  · rwa [hSupport']
  · rwa [hSupport']
  · rw [hSupport']
    rintro p ⟨θ,hθ,rfl⟩
    exact grassmannChart_mem θ
  · rwa [hSupport']
  · intro σ hInst hσ
    letI:IsFiniteMeasure σ:=hInst
    apply hEmbed.ae_map_iff.mpr
    have H:=actual_full_projected_measure hLaw σ hσ
    filter_upwards [H] with θ hθ
    rwa [actual_orthogonal_measure_dim_eq θ σ hσ]

/-- R339 Theorem 1.1, exact all finite measures and all analytic sets
scope, with precisely the two invoked literature theorems displayed.
NOT an unconditional formalization until both external named
propositions have independent genuine Lean proofs. -/
theorem actual_grassmann_full_law_of_CSWZ_Frostman {k m B:ℕ}(hk:0<k)(hm:0 < m)(hB:3 ≤ B)
    (hCSWZ:CSWZDiscreteInput B k m)(hFrost:AnalyticFrostmanInput (k+m)):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν ∧ UniversalAnalyticSetProperty k m ν:=by
  obtain ⟨gaps,hg,hmono,hTop,hLaw⟩:=actual_universal_digit_law_of_CSWWZ hk hm hB hCSWZ
  let b:ℕ:=2^B
  let n:=fun a=>activeLevel B gaps (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hg).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hn0:0<n 0:=(by norm_num:0<1).trans_le (id_le_activeLevel hg 1)
  have hb:4≤ b:=by unfold b;exact (show 4≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hD:0<k*m:=Nat.mul_pos hk hm
  let μ:=digitLaw (D:=k*m) b n
  haveI:IsProbabilityMeasure μ:=digitLaw_probability hb n hn
  let S:=digitSupport (D:=k*m) b n
  let f:=grassmannChart (k:=k) (m:=m)
  let ν:=μ.map f
  have hf:Continuous f:=grassmannChart_contDiff.continuous
  have hEmbed:MeasurableEmbedding f:=hf.measurableEmbedding grassmannChart_injective
  have hS:IsCompact S:=digitSupport_compact hb n hn
  have hFull:μ S=1:=digitSupport_full hb n hn
  have hSupport:lawSupport μ=S:=actual_lawSupport_eq hb n hn
  have hSunit:S⊆unitCube (k*m):=actual_digit_support_unit hb n hn hn0
  have hSupport':lawSupport ν=f '' S:=lawSupport_map_image μ S hS hFull hSupport f hf
  have hComp:IsCompact (f '' S):=hS.image hf
  have hFull':ν (f '' S)=1:=by
    unfold ν
    rw [Measure.map_apply hf.measurable hComp.measurableSet,
      Set.preimage_image_eq _ grassmannChart_injective]
    exact hFull
  have hBox:UpperBoxZero (f '' S):=by
    obtain ⟨L,hL⟩:=grassmannChart_lipschitzOn (k:=k) (m:=m)
    exact upperBoxZero_lipschitzOn_image S (actual_upperBoxZero (by omega:2≤B) gaps hg hTop) f L (hL.mono hSunit)
  refine ⟨ν,⟨isProbabilityMeasure_map hf.measurable.aemeasurable,
    map_nonatomic_of_injective μ f hf.measurable grassmannChart_injective (digitLaw_singleton_zero hD hb n hn),
    ?_,?_ ,?_ ,?_⟩,?_ ,?_⟩
  · rwa [hSupport']
  · rwa [hSupport']
  · rw [hSupport']
    rintro p ⟨θ,hθ,rfl⟩
    exact grassmannChart_mem θ
  · rwa [hSupport']
  · intro σ hInst hσ
    letI:IsFiniteMeasure σ:=hInst
    apply hEmbed.ae_map_iff.mpr
    have H:=actual_full_projected_measure hLaw σ hσ
    filter_upwards [H] with θ hθ
    rwa [actual_orthogonal_measure_dim_eq θ σ hσ]
  · intro E hE
    apply hEmbed.ae_map_iff.mpr
    have H:=actual_full_projected_set_of_analyticFrostman hFrost hk hLaw E hE
    filter_upwards [H] with θ hθ
    rwa [actual_orthogonal_set_dim_eq θ E]

end
end R339.Actual
