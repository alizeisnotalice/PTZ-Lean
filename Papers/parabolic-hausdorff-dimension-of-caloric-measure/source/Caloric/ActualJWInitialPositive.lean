import Caloric.ActualJWInitialActual
/-! Zero-capacity original pieces may be removed before the initial
disk conversion. The actual original infinity law has finite
physical logarithmic energy and therefore gives these compact
pieces zero mass. The true padded anchor remains a positive-capacity
piece. Deletion of the finite separated zero-piece union increases
all remaining original compact masses. Source-only. -/
noncomputable section
open scoped Classical ENNReal
namespace Caloric.Actual
open Set Metric MeasureTheory
open Caloric.JWFrostman
namespace JWGridSquare
variable {N:ℕ}

theorem physicalPiece_capacity_scale (Q:JWGridSquare N)
    {K:Set (Fin 2→ℝ)}(hK:IsCompact K)(hKN:K.Nonempty)
    (hKQ:K⊆Q.closedSquare 0)(hSide:2*Q.side≤1):
    jwLogCapacity (physicalPoint N '' K)=
      2*Q.side*jwLogCapacity (Q.normalizedPoint '' K):=by
  have hInt:K∩Q.closedSquare 0=K:=inter_eq_left.mpr hKQ
  have h:=physicalCompact_capacity_scale Q hK (by rwa [hInt]) hSide
  simpa [physicalCompact,normalizedCompact,hInt] using h

theorem innerPiece_positive_capacity (Q:JWGridSquare N){K:Set (Fin 2→ℝ)}
    (hK:IsCompact K)(hKQ:K⊆Q.closedSquare 0)(hSide:2*Q.side≤1)
    (hInner:HasGridInnerBall N K):
    0<jwLogCapacity (Q.normalizedPoint '' K):=by
  let μ:=gridInfinityLaw N K
  let ν:=Measure.map (physicalPoint N) μ
  letI:IsProbabilityMeasure μ:=gridInfinityLaw_probability hK hInner
  letI:IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff
    (physicalPoint_continuous N).measurable.aemeasurable).mpr inferInstance
  have hνSupp:ν (physicalPoint N '' K)ᶜ=0:=by
    unfold ν
    rw [Measure.map_apply (physicalPoint_continuous N).measurable
      (hK.image (physicalPoint_continuous N)).measurableSet.compl,preimage_compl,
      Set.preimage_image_eq _ (physicalPoint_injective N)]
    exact gridInfinityLaw_supported hK
  have hEnergy:=gridInfinityLaw_physical_energy hK hInner
  have hPos:=jwLogCapacity_pos_of_finite_energy ν hνSupp hEnergy
  obtain ⟨a,r,hr,hA⟩:=hInner
  obtain ⟨x,hx,_⟩:=hA (mem_ball_self hr)
  have hKN:K.Nonempty:=⟨x,hx⟩
  rw [physicalPiece_capacity_scale Q hK hKN hKQ hSide] at hPos
  exact pos_of_mul_pos_right hPos (by positivity [Q.side_pos])

def initialPositiveCells (O:Finset (JWGridSquare N))
    (K:JWGridSquare N→Set (Fin 2→ℝ)):Finset (JWGridSquare N):=
  O.filter (fun Q=>0<jwLogCapacity (Q.normalizedPoint '' K Q))

def initialZeroCells (O:Finset (JWGridSquare N))
    (K:JWGridSquare N→Set (Fin 2→ℝ)):Finset (JWGridSquare N):=
  O.filter (fun Q=>¬0<jwLogCapacity (Q.normalizedPoint '' K Q))

theorem initial_zero_piece_mass
    (O:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (hK:∀P∈O,IsCompact (K P)∧K P⊆P.closedSquare 0)
    (hSide:∀P∈O,2*P.side≤1)
    (hInner:∃T∈O,HasGridInnerBall N (K T))
    {Q:JWGridSquare N}(hQ:Q∈initialZeroCells O K):
    gridInfinityLaw N (⋃P∈O,K P) (K Q)=0:=by
  obtain ⟨hQO,hQz⟩:=Finset.mem_filter.mp hQ
  by_cases hN:(K Q).Nonempty
  · let L:=⋃P∈O,K P
    let μ:=gridInfinityLaw N L
    let ν:=Measure.map (physicalPoint N) μ
    have hL:IsCompact L:=O.finite_toSet.isCompact_biUnion fun P hP=>(hK P hP).1
    obtain ⟨T,hT,hAnchor⟩:=hInner
    have hLI:HasGridInnerBall N L:=by
      obtain ⟨a,r,hr,hA⟩:=hAnchor
      exact ⟨a,r,hr,hA.trans (image_mono (fun x hx=>Set.mem_iUnion.mpr
        ⟨T,Set.mem_iUnion.mpr ⟨hT,hx⟩⟩))⟩
    letI:IsProbabilityMeasure μ:=gridInfinityLaw_probability hL hLI
    letI:IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff
      (physicalPoint_continuous N).measurable.aemeasurable).mpr inferInstance
    have hFin:=gridInfinityLaw_physical_energy hL hLI
    have hZ:jwLogCapacity (Q.normalizedPoint '' K Q)=0:=
      le_antisymm (le_of_not_gt hQz) (jwLogCapacity_nonneg' _)
    have hZP:jwLogCapacity (physicalPoint N '' K Q)=0:=by
      rw [physicalPiece_capacity_scale Q (hK Q hQO).1 hN (hK Q hQO).2 (hSide Q hQO),
        hZ,mul_zero]
    have hMeas:MeasurableSet (physicalPoint N '' K Q):=
      ((hK Q hQO).1.image (physicalPoint_continuous N)).measurableSet
    have hNull:=jw_finite_energy_capacity_null ν hFin hMeas hZP
    change Measure.map (physicalPoint N) μ (physicalPoint N '' K Q)=0 at hNull
    rwa [Measure.map_apply (physicalPoint_continuous N).measurable hMeas,
      Set.preimage_image_eq _ (physicalPoint_injective N)] at hNull
  · rw [Set.not_nonempty_iff_eq_empty.mp hN,measure_empty]

theorem initial_positivePieces_nonempty
    (O:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (hK:∀P∈O,IsCompact (K P)∧K P⊆P.closedSquare 0)
    (hSide:∀P∈O,2*P.side≤1)
    (hInner:∃T∈O,HasGridInnerBall N (K T)):
    ∃T∈initialPositiveCells O K,HasGridInnerBall N (K T):=by
  obtain ⟨T,hT,hI⟩:=hInner
  exact ⟨T,Finset.mem_filter.mpr ⟨hT,innerPiece_positive_capacity T
    (hK T hT).1 (hK T hT).2 (hSide T hT) hI⟩,hI⟩

theorem initial_positive_piece_mass_order
    (O:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (hK:∀P∈O,IsCompact (K P)∧K P⊆P.closedSquare 0)
    (hSide:∀P∈O,2*P.side≤1)
    (hAnn:∀P∈O,∀Q∈O,P≠Q→Disjoint (P.closedSquare 0) (Q.closedSquare 0))
    (hInner:∃T∈O,HasGridInnerBall N (K T))
    {Q:JWGridSquare N}(hQ:Q∈initialPositiveCells O K):
    gridInfinityLaw N (⋃P∈O,K P) (K Q)≤
      gridInfinityLaw N (⋃P∈initialPositiveCells O K,K P) (K Q):=by
  let L:=⋃P∈O,K P
  let D:=⋃P∈initialZeroCells O K,K P
  let G:=⋃P∈initialPositiveCells O K,K P
  have hPart:L=D∪G:=by
    ext x
    constructor
    · intro hx
      obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
      obtain ⟨hPO,hxP⟩:=Set.mem_iUnion.mp hP
      by_cases h:0<jwLogCapacity (P.normalizedPoint '' K P)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hPO,h⟩,hxP⟩⟩)
      · exact Or.inl (Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr
          ⟨Finset.mem_filter.mpr ⟨hPO,h⟩,hxP⟩⟩)
    · rintro (hx|hx)
      · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
        obtain ⟨hPD,hxP⟩:=Set.mem_iUnion.mp hP
        exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp hPD).1,hxP⟩⟩
      · obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hx
        obtain ⟨hPG,hxP⟩:=Set.mem_iUnion.mp hP
        exact Set.mem_iUnion.mpr ⟨P,Set.mem_iUnion.mpr ⟨(Finset.mem_filter.mp hPG).1,hxP⟩⟩
  have hDc:IsCompact D:=(initialZeroCells O K).finite_toSet.isCompact_biUnion
    fun P hP=>(hK P (Finset.mem_filter.mp hP).1).1
  have hGc:IsCompact G:=(initialPositiveCells O K).finite_toSet.isCompact_biUnion
    fun P hP=>(hK P (Finset.mem_filter.mp hP).1).1
  have hDis:Disjoint D G:=by
    apply Set.disjoint_left.mpr
    intro x hxD hxG
    obtain ⟨P,hP⟩:=Set.mem_iUnion.mp hxD
    obtain ⟨hPD,hxP⟩:=Set.mem_iUnion.mp hP
    obtain ⟨T,hT⟩:=Set.mem_iUnion.mp hxG
    obtain ⟨hTG,hxT⟩:=Set.mem_iUnion.mp hT
    obtain ⟨hPO,hPz⟩:=Finset.mem_filter.mp hPD
    obtain ⟨hTO,hTp⟩:=Finset.mem_filter.mp hTG
    have hne:P≠T:=fun he=>hPz (he.symm ▸ hTp)
    exact Set.disjoint_left.mp (hAnn P hPO T hTO hne) ((hK P hPO).2 hxP) ((hK T hTO).2 hxT)
  obtain ⟨T,hT,hA⟩:=initial_positivePieces_nonempty O K hK hSide hInner
  have hGInner:HasGridInnerBall N G:=by
    obtain ⟨a,r,hr,hS⟩:=hA
    exact ⟨a,r,hr,hS.trans (image_mono (fun x hx=>Set.mem_iUnion.mpr
      ⟨T,Set.mem_iUnion.mpr ⟨hT,hx⟩⟩))⟩
  have hMono:=gridInfinity_deletion_order hDc hGc hDis hGInner
  rw [←hPart] at hMono
  have hQG:K Q⊆G:=fun x hx=>Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hQ,hx⟩⟩
  have hE:MeasurableSet (K Q):=(hK Q (Finset.mem_filter.mp hQ).1).1.measurableSet
  have h:=Measure.le_iff.mp hMono (K Q) hE
  rwa [Measure.restrict_apply hE,inter_eq_left.mpr hQG] at h

end JWGridSquare
#print axioms JWGridSquare.innerPiece_positive_capacity
#print axioms JWGridSquare.initial_zero_piece_mass
#print axioms JWGridSquare.initial_positivePieces_nonempty
#print axioms JWGridSquare.initial_positive_piece_mass_order
end Caloric.Actual
