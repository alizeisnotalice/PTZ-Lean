import Caloric.ActualJWStoppedGridCover
import Caloric.ActualJWStateRealization

/-! Exact final finite-stage cover from actual stopped cell masses,
physical compact Type-I content and the actual Type-II mass budget.
The latter is the independent analytic Green entropy input. The
bookkeeping heavy-cell weights encode the already proved length
bound; no harmonic mass is asserted equal to those weights.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Caloric.JWFrostman
open JWGridSquare
set_option maxHeartbeats 1800000

def jwStoppedTypeI {N k:ℕ}{S A:Finset (JWGridSquare N)}
    (D:JWStoppingState N k S A)(e:ℝ):Finset (JWGridSquare N):=
  D.retainedOriginal.filter (fun P=>
    (physicalMesh N*D.radius P)*(jwMesh N)^(e/2)≤(D.actualStateLaw P.cell).toReal)

def jwStoppedTypeII {N k:ℕ}{S A:Finset (JWGridSquare N)}
    (D:JWStoppingState N k S A)(e:ℝ):Finset (JWGridSquare N):=
  D.retainedOriginal.filter (fun P=>
    (D.actualStateLaw P.cell).toReal<(physicalMesh N*D.radius P)*(jwMesh N)^(e/2))

theorem jwStoppedType_union {N k:ℕ}{S A:Finset (JWGridSquare N)}
    (D:JWStoppingState N k S A)(e:ℝ):
    jwStoppedTypeI D e∪jwStoppedTypeII D e=D.retainedOriginal:=by
  ext P
  simp only [jwStoppedTypeI,jwStoppedTypeII,Finset.mem_union,Finset.mem_filter]
  constructor
  · exact fun h=>h.elim And.left And.left
  · intro hp
    rcases le_or_gt (physicalMesh N*D.radius P*(jwMesh N)^(e/2))
        (D.actualStateLaw P.cell).toReal with h|h
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨hp,h⟩

theorem jwPhysicalMap_apply {N:ℕ}(μ:Measure (Fin 2→ℝ))
    {E:Set (Fin 2→ℝ)}(hE:MeasurableSet E):
    Measure.map (physicalPoint N) μ (physicalPoint N '' E)=μ E:=by
  let f:=physicalHomeomorph N
  have hImg:MeasurableSet (f '' E):=f.toMeasurableEquiv.measurableSet_image.mpr hE
  have hf:(f:(Fin 2→ℝ)→PlaneParam 2)=physicalPoint N:=by
    funext x
    exact physicalHomeomorph_apply N x
  rw [←hf]
  rw [Measure.map_apply f.continuous.measurable hImg,Set.preimage_image_eq E f.injective]

theorem jw_stopped_budget_physical {N k:ℕ}{O S A:Finset (JWGridSquare N)}
    (D:JWStoppingState N k S A)(hD:D.active.Nonempty)
    (K:JWGridSquare N→Set (Fin 2→ℝ))(μ:Measure (Fin 2→ℝ))[IsFiniteMeasure μ]
    (hSO:S⊆O)(hK:∀P∈O,IsCompact (K P)∧K P⊆P.closedSquare 0)
    (hFull:μ (⋃P∈O,K P)ᶜ=0)
    (hZero:∀P∈O,P∉S→μ (K P)=0)(hFine:∀P∈S,P.level.val=N)
    {M e s C L η:ℝ}(hM:0<M)(he:0<e)(hs:1+e≤s)(hC:0≤C)(hL:0≤L)
    (hη:0<η)(hN:0<N)
    (hHeavy:(∑P∈D.retainedHeavy,P.side)≤16/M)
    (hOld:∀P∈D.retainedOriginal,
      (1/16:ℝ)*(μ (K P)).toReal≤(D.actualStateLaw P.cell).toReal)
    (hContent:∀P∈D.retainedOriginal,
      (jwHausdorffContent s (physicalPoint N '' K P)).toReal≤
        C*(physicalMesh N*D.radius P)^(1+e))
    (hBad:∑P∈jwStoppedTypeII D e,(D.actualStateLaw P.cell).toReal≤L):
    ∃E:Set (Fin 2→ℝ),MeasurableSet E∧μ Eᶜ≤ENNReal.ofReal (16*L)∧
      jwHausdorffContent s (physicalPoint N '' E)≤ENNReal.ofReal
        ((2*((4:ℝ)*k+1))^s/((1/16:ℝ)*M)+C*(jwMesh N)^(e/2)+η):=by
  let f:=physicalHomeomorph N
  have hf:(f:(Fin 2→ℝ)→PlaneParam 2)=physicalPoint N:=funext (physicalHomeomorph_apply N)
  let ν:=Measure.map f μ
  let H:=D.retainedHeavy
  let U:=jwStoppedTypeI D e
  let V:=jwStoppedTypeII D e
  let P:JWGridSquare N→Set (Spatial 2):=fun Q=>f '' K Q
  let Aset:JWGridSquare N→Set (Spatial 2):=fun Q=>f '' Q.closedSquare (2*k)
  let F:=f '' (⋃Q∈S,K Q)
  let r:JWGridSquare N→ℝ:=fun Q=>physicalMesh N*D.radius Q
  let w:JWGridSquare N→ℝ:=fun Q=>if Q∈H then (1/16:ℝ)*M*Q.side
    else (D.actualStateLaw Q.cell).toReal
  let ρ:=jwMesh N
  let t:ℝ:=(e/2)*Real.log (1/ρ)
  let flux:JWGridSquare N→ℝ:=fun Q=>t*w Q
  let B:ℝ:=2*((4:ℝ)*k+1)
  have hρ:0<ρ:=jwMesh_pos N
  have hρ1:ρ<1:=jwMesh_lt_one hN
  have ht:0<t:=mul_pos (by positivity) (Real.log_pos ((lt_div_iff₀ hρ).mpr (by linarith)))
  have hS:∀Q∈S,IsCompact (K Q):=fun Q hQ=>(hK Q (hSO hQ)).1
  have hFullS:μ (⋃Q∈S,K Q)ᶜ=0:=jw_positive_piece_mass_full O S K hSO
    (fun Q hQ=>(hK Q hQ).1) μ hFull hZero
  have hSetMeas:MeasurableSet (⋃Q∈S,K Q):=S.finite_toSet.measurableSet_biUnion
    (fun Q hQ=>(hS Q hQ).measurableSet)
  have hνfull:ν Fᶜ=0:=by
    change Measure.map f μ (f '' (⋃Q∈S,K Q))ᶜ=0
    rw [←Set.image_compl_eq f.bijective, hf]
    exact (jwPhysicalMap_apply (N:=N) μ hSetMeas.compl).trans hFullS
  have hUn:U∪V=D.retainedOriginal:=jwStoppedType_union D e
  have hUo:U⊆D.retainedOriginal:=Finset.filter_subset _ _
  have hVo:V⊆D.retainedOriginal:=Finset.filter_subset _ _
  have hOrig (Q:JWGridSquare N)(hQ:Q∈D.retainedOriginal):Q∈S:=
    (Finset.mem_filter.mp hQ).2.1
  have hAct (Q:JWGridSquare N)(hQ:Q∈D.retainedOriginal):Q∈D.active:=
    (Finset.mem_filter.mp hQ).1
  have hNotH (Q:JWGridSquare N)(hQ:Q∈D.retainedOriginal):Q∉H:=by
    intro h
    exact (Finset.mem_filter.mp hQ).2.2 (Finset.mem_filter.mp h).2
  have hW (Q:JWGridSquare N)(hQ:Q∈D.retainedOriginal):w Q=(D.actualStateLaw Q.cell).toReal:=
    if_neg (hNotH Q hQ)
  have hA:∀Q∈H,MeasurableSet (Aset Q):=fun Q _=>
    (f.toMeasurableEquiv.measurableSet_image.mpr (Q.closedSquare_isCompact _).measurableSet)
  have hP:∀Q∈U,MeasurableSet (P Q):=fun Q hQ=>
    (f.toMeasurableEquiv.measurableSet_image.mpr (hS Q (hOrig Q (hUo hQ))).measurableSet)
  have hCover:F⊆(⋃Q∈H,Aset Q)∪(⋃Q∈U,P Q)∪(⋃Q∈V,P Q):=by
    rintro _ ⟨x,hx,rfl⟩
    rcases jw_stopped_original_cover D K (fun Q hQ=>(hK Q (hSO hQ)).2) hx with h|h
    · obtain ⟨Q,hQ,hX⟩:=mem_iUnion₂.mp h
      exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨Q,hQ,mem_image_of_mem _ hX⟩))
    · obtain ⟨Q,hQ,hX⟩:=mem_iUnion₂.mp h
      rw [←hUn] at hQ
      rcases Finset.mem_union.mp hQ with hQu|hQv
      · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨Q,hQu,mem_image_of_mem _ hX⟩))
      · exact Or.inr (mem_iUnion₂.mpr ⟨Q,hQv,mem_image_of_mem _ hX⟩)
  have hHw:∀Q∈H,(1/16:ℝ)*M*Q.side≤w Q:=fun Q hQ=>le_of_eq (if_pos hQ).symm
  have hHsum:∑Q∈H,w Q≤1:=by
    have hSum:∑Q∈H,w Q=((1/16:ℝ)*M)*(∑Q∈H,Q.side):=by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun Q hQ=>if_pos hQ)
    rw [hSum]
    have h:=mul_le_mul_of_nonneg_left hHeavy (by positivity:0≤(1/16:ℝ)*M)
    exact h.trans_eq (by field_simp [hM.ne'])
  have hr:∀Q∈U,0≤r Q∧r Q≤ρ:=by
    intro Q hQ
    have hQ':=hUo hQ
    have hPos:=D.positive_radius Q (hAct Q hQ')
    have hSm:=D.small_radius Q (hAct Q hQ')
    rw [side_of_level_max Q (hFine Q (hOrig Q hQ')),Int.cast_one] at hSm
    refine ⟨mul_nonneg (physicalMesh_pos N).le hPos.le,?_⟩
    change physicalMesh N*D.radius Q≤jwMesh N
    rw [jwMesh_physicalMesh]
    exact (mul_le_mul_of_nonneg_left (by linarith: D.radius Q≤1) (physicalMesh_pos N).le).trans_eq (mul_one _)
  have hUw:∀Q∈U,r Q*ρ^(e/2)≤w Q:=by
    intro Q hQ
    rw [hW Q (hUo hQ)]
    exact (Finset.mem_filter.mp hQ).2
  letI:=D.actualStateLaw_probability hD
  have hUsum:∑Q∈U,w Q≤1:=by
    have hEq:(∑Q∈U,w Q)=∑Q∈U,(D.actualStateLaw Q.cell).toReal:=
      Finset.sum_congr rfl (fun Q hQ=>hW Q (hUo hQ))
    rw [hEq]
    exact D.actual_active_cell_mass_sum D.actualStateLaw U (fun Q hQ=>hAct Q (hUo hQ))
  have hIc:∀Q∈U,jwHausdorffContent s (P Q)≤ENNReal.ofReal (C*(r Q)^(1+e)):=by
    intro Q hQ
    change jwHausdorffContent s (f '' K Q)≤_
    rw [hf]
    have hF:jwHausdorffContent s (physicalPoint N '' K Q)≠∞:=jw_content_compact_finite'
      ((hS Q (hOrig Q (hUo hQ))).image (physicalPoint_continuous N)) (by linarith)
    rw [←ENNReal.ofReal_toReal hF]
    exact ENNReal.ofReal_le_ofReal (hContent Q (hUo hQ))
  have hVm:∀Q∈V,ν (P Q)≤ENNReal.ofReal (16*w Q):=by
    intro Q hQ
    have hQ':=hVo hQ
    have hEq:ν (P Q)=μ (K Q):=by
      change Measure.map f μ (f '' K Q)=μ (K Q)
      rw [hf]
      exact jwPhysicalMap_apply (N:=N) μ (hS Q (hOrig Q hQ')).measurableSet
    rw [hEq,hW Q hQ',←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (by linarith [hOld Q hQ'])
  have hFsum:∑Q∈V,flux Q≤t*L:=by
    rw [show (∑Q∈V,flux Q)=t*∑Q∈V,(D.actualStateLaw Q.cell).toReal from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun Q hQ=>by dsimp [flux];rw [hW Q (hVo hQ)])]
    exact mul_le_mul_of_nonneg_left hBad ht.le
  obtain ⟨G,hG,hGmass,hGcontent⟩:=jw_stopping_output_content ν F hνfull H U V Aset P
    hA hP hCover (fun Q=>Q.side) r w flux
    hρ hρ1 he hs hC (by positivity:0≤B) hM (by norm_num:0<(1/16:ℝ))
    (by norm_num:0≤(16:ℝ)) hη
    (fun Q _=>⟨Q.side_pos.le,jw_grid_side_le_one Q⟩) hHw hHsum
    (fun Q _=>by
      change ediam (f '' Q.closedSquare (2*k))≤ENNReal.ofReal (B*Q.side)
      rw [hf]
      convert jw_physical_closedSquare_ediam Q (2*k) using 2 <;> dsimp [B] <;> push_cast <;> ring)
    hr hUw hUsum hIc (fun Q hQ=>by rw [hW Q (hVo hQ)];exact ENNReal.toReal_nonneg)
    hVm (fun Q _=>le_rfl) hFsum
  let E:=f ⁻¹' G
  have hE:MeasurableSet E:=hG.preimage f.continuous.measurable
  have hImg:physicalPoint N '' E=G:=by
    rw [←hf]
    exact f.surjective.image_preimage G
  refine ⟨E,hE,?_,?_⟩
  · have heq:ν Gᶜ=μ Eᶜ:=by
      rw [Measure.map_apply f.continuous.measurable hG.compl]
      rfl
    rw [heq] at hGmass
    have htEq:2*(t*L)/(e*Real.log (1/ρ))=L:=by
      have hLog:0<Real.log (1/ρ):=Real.log_pos ((lt_div_iff₀ hρ).mpr (by linarith))
      dsimp [t]
      field_simp [he.ne',hLog.ne'] <;> ring
    simpa only [htEq] using hGmass
  · rw [hImg]
    simpa only [B,ρ] using hGcontent

end Caloric.Actual
