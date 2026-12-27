import PlanarFourier.OSTEnergySelection
import PlanarFourier.OSTSingletonEnergy
import PlanarFourier.OSTTimeWeightIntegral
import PlanarFourier.OSTPacketGramDecay
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped Classical BigOperators ENNReal
noncomputable section

def forestCores {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop)):Finset (MultiTile ρ):=
  B.foldr (fun b A=>b.core∪A) ∅

lemma mem_forestCores {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop))(P:MultiTile ρ):
    P∈forestCores B↔∃ b∈B,P∈b.core:=by
  induction B with
  | nil=>simp [forestCores]
  | cons b B ih=>
    change P∈b.core∪forestCores B↔_
    rw [Finset.mem_union,ih]
    constructor
    · rintro (h|⟨a,ha,hp⟩)
      · exact ⟨b,List.mem_cons_self,h⟩
      · exact ⟨a,List.mem_cons_of_mem _ ha,hp⟩
    · rintro ⟨a,ha,hp⟩
      rcases List.mem_cons.mp ha with rfl|ha
      · exact Or.inl hp
      · exact Or.inr ⟨a,ha,hp⟩

lemma forestCores_subset {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(h:EnergyForest S M c e B):forestCores B⊆S:=by
  intro P hP
  obtain ⟨b,hb,hp⟩:= (mem_forestCores B P).mp hP
  exact (h.1 b hb).2.2.2.1 ((h.1 b hb).2.2.1 hp)

lemma forestCores_pairwise_time {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(hS:separated S)(h:EnergyForest S M c e B)
    {P Q:MultiTile ρ}(hP:P∈forestCores B)(hQ:Q∈forestCores B)(hne:P≠Q)
    (hInt:(packetBand P∩packetBand Q).Nonempty):Disjoint P.time.cell Q.time.cell:=by
  obtain ⟨a,ha,hPa⟩:=(mem_forestCores B P).mp hP
  obtain ⟨b,hb,hQb⟩:=(mem_forestCores B Q).mp hQ
  rcases lt_trichotomy P.time.len Q.time.len with hl|he|hg
  · exact (energyForest_cross_pair hS h hb ha hQb hPa hl (by simpa [Set.inter_comm] using hInt))
      |>.mono_right (((h.1 b hb).2.2.2.2.2.1 Q hQb).1.1)
  · exact same_freq_time_disjoint hne
      (overlap_same_scale_freq_eq hS (forestCores_subset h hP) (forestCores_subset h hQ) he hInt)
  · have hh:=energyForest_cross_pair hS h ha hb hPa hQb hg hInt
    exact (hh.mono_right (((h.1 a ha).2.2.2.2.2.1 P hPa).1.1)).symm

def smallEndpointPartners {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop))
    (P:MultiTile ρ)(ξ:ℝ):Finset (MultiTile ρ):=
  (forestCores B).filter (fun Q=>Q.time.len<P.time.len ∧ ξ∈packetBand Q ∧ (packetBand P∩packetBand Q).Nonempty)

def smallOverlapPartners {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop))
    (P:MultiTile ρ):Finset (MultiTile ρ):=
  (forestCores B).filter (fun Q=>Q.time.len<P.time.len ∧ (packetBand P∩packetBand Q).Nonempty)

lemma smaller_time_band_endpoint {ρ:TreeClass}{P Q:MultiTile ρ}
    (hLt:Q.time.len<P.time.len)(hInter:(packetBand P∩packetBand Q).Nonempty):
    P.freq.center-11/20*P.freq.len∈packetBand Q∨
      P.freq.center+11/20*P.freq.len∈packetBand Q:=by
  obtain ⟨ξ,hP,hQ⟩:=hInter
  have hp:=packetBand_bounds hP
  have hq:=packetBand_bounds hQ
  have hlen:=smallFreq_of_time_lt hLt
  by_cases hleft:Q.freq.center-11/20*Q.freq.len≤P.freq.center-11/20*P.freq.len
  · left
    unfold packetBand Dyadic.dilate
    constructor <;> linarith [hp.1,hq.2,hleft]
  · right
    unfold packetBand Dyadic.dilate
    constructor <;> linarith [hp.2,hq.1,lt_of_not_ge hleft]

lemma smallOverlapPartners_cover {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop))(P:MultiTile ρ):
    smallOverlapPartners B P⊆
      smallEndpointPartners B P (P.freq.center-11/20*P.freq.len)∪
      smallEndpointPartners B P (P.freq.center+11/20*P.freq.len):=by
  intro Q hQ
  obtain ⟨hC,hLt,hInt⟩:=mem_filter.mp hQ
  rcases smaller_time_band_endpoint hLt hInt with h|h
  · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hC,hLt,h,hInt⟩))
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hC,hLt,h,hInt⟩))

lemma smallEndpointPartners_disjoint {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(hS:separated S)(h:EnergyForest S M c e B)
    (P:MultiTile ρ)(ξ:ℝ):
    ((smallEndpointPartners B P ξ):Set (MultiTile ρ)).PairwiseDisjoint (fun Q=>Q.time.cell):=by
  intro Q hQ R hR hne
  have hq:=mem_filter.mp hQ
  have hr:=mem_filter.mp hR
  exact forestCores_pairwise_time hS h hq.1 hr.1 hne ⟨ξ,hq.2.2.1,hr.2.2.1⟩

lemma smallEndpointPartners_outside {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{c:MultiTile ρ→ℝ}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}(hS:separated S)(h:EnergyForest S M c e B)
    {a:ForestStep (MultiTile ρ) TreeTop}(ha:a∈B){P:MultiTile ρ}(hP:P∈a.core)
    (ξ:ℝ){Q:MultiTile ρ}(hQ:Q∈smallEndpointPartners B P ξ):Q.time.cell⊆a.top.time.cellᶜ:=by
  have hq:=mem_filter.mp hQ
  obtain ⟨b,hb,hQb⟩:=(mem_forestCores B Q).mp hq.1
  have hD:=energyForest_cross_pair hS h ha hb hP hQb hq.2.1 hq.2.2.2
  exact Set.disjoint_left.mp hD

lemma same_time_lOverlaps_eq {ρ:TreeClass}{S:Finset (MultiTile ρ)}(hS:separated S)
    {P Q:MultiTile ρ}{T:TreeTop}(hP:P∈S)(hQ:Q∈S)
    (hTime:P.time=Q.time)(hP':lOverlaps P T)(hQ':lOverlaps Q T):P=Q:=by
  have hf:P.freq.len=Q.freq.len:=by rw [P.freq_len,Q.freq_len,hTime]
  have hp:=overlapping_top_center_bounds hP'
  have hq:=overlapping_top_center_bounds hQ'
  have he:P.freq=Q.freq:=by
    apply (hS P hP Q hQ).2 hf.symm
    let η:=T.freq+((classM ρ:ℝ)+1)*P.freq.len
    refine ⟨η,?_,?_⟩
    · unfold η Dyadic.dilate
      constructor <;> linarith [hp.1,hp.2,P.freq.len_pos]
    · unfold η Dyadic.dilate
      rw [hf]
      constructor <;> linarith [hq.1,hq.2,Q.freq.len_pos]
  exact MultiTile.ext hTime he

end
end PlanarFourier.OST
