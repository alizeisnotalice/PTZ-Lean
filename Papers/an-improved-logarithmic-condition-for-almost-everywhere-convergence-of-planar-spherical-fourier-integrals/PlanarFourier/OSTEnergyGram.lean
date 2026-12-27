import PlanarFourier.OSTGramAlgebra
import PlanarFourier.OSTPacketAnalytic
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical BigOperators
noncomputable section

def gram {ρ:TreeClass}(P Q:MultiTile ρ):ℝ:=‖inner ℂ (tileVector P) (tileVector Q)‖
lemma gram_nonneg {ρ:TreeClass}(P Q:MultiTile ρ):0≤gram P Q:=norm_nonneg _
lemma gram_symm {ρ:TreeClass}(P Q:MultiTile ρ):gram P Q=gram Q P:=norm_inner_symm _ _
lemma gram_zero {ρ:TreeClass}{P Q:MultiTile ρ}(h:Disjoint (packetBand P) (packetBand Q)):gram P Q=0:=by
  unfold gram
  rw [tileGram_zero_of_frequency_disjoint P Q h,norm_zero]

def GramDecay (C:ℝ):Prop:=
  ∀ ρ:TreeClass,∀ P Q:MultiTile ρ,P.time.len≤Q.time.len→
    gram P Q≤C*Real.sqrt (P.time.len/Q.time.len)*packetWeight 8 Q.time.len P.time.center Q.time.center

lemma exists_gram_decay : ∃ C:ℝ,0<C∧GramDecay C:=uniform_modelPacket_pair_decay

theorem same_scale_packet_row {ρ:TreeClass}(S A:Finset (MultiTile ρ))(hS:separated S)
    (hA:A⊆S){C:ℝ}(hC:0<C)(hG:GramDecay C)
    {P:MultiTile ρ}(hP:P∈A):
    ∑ Q∈A.filter (fun Q=>Q.time.len=P.time.len),gram P Q≤C*(2*pSeriesConst 8):=by
  classical
  let W:=A.filter (fun Q=>Q.time.len=P.time.len)
  let R:=W.filter (fun Q=>Q.freq=P.freq)
  have hzero (Q:MultiTile ρ)(hq:Q∈W)(hne:Q.freq≠P.freq):gram P Q=0:=by
    by_contra hz
    have hInt:(packetBand P∩packetBand Q).Nonempty:=by
      by_contra hh
      exact hz (gram_zero (Set.disjoint_left.mpr (fun x hp hq=>hh ⟨x,hp,hq⟩)))
    exact hne (overlap_same_scale_freq_eq hS (hA hP) (hA (mem_filter.mp hq).1) (mem_filter.mp hq).2.symm hInt).symm
  have he : (∑ Q∈W,gram P Q)=∑ Q∈R,gram P Q:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro Q hQ hn
    exact hzero Q hQ (fun he=>hn (mem_filter.mpr ⟨hQ,he⟩))
  have hi:Set.InjOn (fun Q:MultiTile ρ=>Q.time.index) (R:Set (MultiTile ρ)):=by
    intro Q hQ V hV h
    have hq:Q.freq=P.freq:=(mem_filter.mp hQ).2
    have hv:V.freq=P.freq:=(mem_filter.mp hV).2
    have hqL:Q.time.len=P.time.len:=(mem_filter.mp (mem_filter.mp hQ).1).2
    have hvL:V.time.len=P.time.len:=(mem_filter.mp (mem_filter.mp hV).1).2
    have hs:Q.time.scale=V.time.scale:=by
      apply (zpow_right_injective₀ (by norm_num:(0:ℝ)<2) (by norm_num:(2:ℝ)≠1))
      exact hqL.trans hvL.symm
    exact MultiTile.ext (Dyadic.ext hs h) (hq.trans hv.symm)
  calc
    _=∑ Q∈R,gram P Q:=he
    _≤∑ Q∈R,C*(1+|(Q.time.index:ℝ)-(P.time.index:ℝ)|)^(-8:ℝ):=by
      apply sum_le_sum
      intro Q hQ
      have hl:Q.time.len=P.time.len:=(mem_filter.mp (mem_filter.mp hQ).1).2
      have hscale:Q.time.scale=P.time.scale:=by apply (zpow_right_injective₀ (by norm_num:(0:ℝ)<2) (by norm_num:(2:ℝ)≠1));exact hl
      have hh:=hG ρ Q P hl.le
      rw [gram_symm Q P,hl,div_self P.time.len_ne_zero,Real.sqrt_one,mul_one] at hh
      unfold packetWeight at hh
      rw [abs_sub_comm P.time.center Q.time.center] at hh
      rw [show |Q.time.center-P.time.center|/P.time.len=|(Q.time.index:ℝ)-(P.time.index:ℝ)| from
        by rw [←hl];exact center_gap_eq hscale,←Real.rpow_natCast,
        ←Real.rpow_neg (add_nonneg zero_le_one (abs_nonneg ((Q.time.index:ℝ)-(P.time.index:ℝ))))] at hh
      exact hh
    _≤_:=by
      rw [←mul_sum]
      have he':(∑Q∈R,(1+|(Q.time.index:ℝ)-(P.time.index:ℝ)|)^(-8:ℝ))=
          ∑k∈(R.image (fun Q:MultiTile ρ=>(Q.time.index:ℤ)):Finset ℤ),(1+|(k:ℝ)-(P.time.index:ℝ)|)^(-8:ℝ):=
        (sum_image (f:=fun k:ℤ=>(1+|(k:ℝ)-(P.time.index:ℝ)|)^(-8:ℝ)) hi).symm
      rw [he']
      apply mul_le_mul_of_nonneg_left _ hC.le
      simpa only [Nat.cast_ofNat] using integer_weight_row (by decide:1<(8:ℕ))
        (R.image (fun Q:MultiTile ρ=>(Q.time.index:ℤ))) P.time.index

def crossCoefficient {ρ:TreeClass}(A:Finset (MultiTile ρ))(f:TimeL2)(P:MultiTile ρ):ℝ:=
  ∑ Q∈A.filter (fun Q=>Q.time.len<P.time.len),‖packetCoefficient f Q‖*gram P Q

lemma crossCoefficient_nonneg {ρ:TreeClass}(A:Finset (MultiTile ρ))(f:TimeL2)(P:MultiTile ρ):
    0≤crossCoefficient A f P:=sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) (gram_nonneg _ _))

theorem cross_coefficient_row {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (hS:separated S)(he:0≤e)(hB:∀ P∈S,P.bounded M)
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e)
    {C:ℝ}(hC:0<C)(hG:GramDecay C)
    {a:ForestStep (MultiTile ρ) TreeTop}(ha:a∈B){P:MultiTile ρ}(hP:P∈a.core):
    crossCoefficient (forestCores B) f P≤(512*C*e)*Real.sqrt P.time.len*outsideWeight P.time a.top.time:=by
  classical
  let U:=smallOverlapPartners B P
  let W:=(forestCores B).filter (fun Q=>Q.time.len<P.time.len)
  have hEq:crossCoefficient (forestCores B) f P=∑ Q∈U,‖packetCoefficient f Q‖*gram P Q:=by
    unfold crossCoefficient U smallOverlapPartners
    simp_rw [sum_filter]
    apply sum_congr rfl
    intro Q hQ
    by_cases hl:Q.time.len<P.time.len
    · by_cases hi:(packetBand P∩packetBand Q).Nonempty
      · simp [hl,hi]
      · have hz:gram P Q=0:=gram_zero (Set.disjoint_left.mpr (fun x hp hq=>hi ⟨x,hp,hq⟩))
        simp [hl,hi,hz]
    · simp [hl]
  have hterm (Q:MultiTile ρ)(hQ:Q∈U):
      ‖packetCoefficient f Q‖*gram P Q≤(C*e/Real.sqrt P.time.len)*
        (Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center):=by
    have hqC:Q∈forestCores B:=(mem_filter.mp hQ).1
    have hqS:=forestCores_subset h hqC
    have hc:=singleton_coeff_abs he hE hqS (hB Q hqS)
    have hl:Q.time.len<P.time.len:=(mem_filter.mp hQ).2.1
    have hg:=hG ρ Q P hl.le
    rw [gram_symm Q P] at hg
    have hsym:packetWeight 8 P.time.len Q.time.center P.time.center=
        packetWeight 8 P.time.len P.time.center Q.time.center:=by unfold packetWeight;rw [abs_sub_comm]
    rw [hsym] at hg
    refine (mul_le_mul hc hg (gram_nonneg _ _) (by positivity)).trans_eq ?_
    rw [Real.sqrt_div Q.time.len_pos.le]
    have hh:Real.sqrt Q.time.len*Real.sqrt Q.time.len=Q.time.len:=by
      rw [←pow_two,Real.sq_sqrt Q.time.len_pos.le]
    calc
      _=C*e/Real.sqrt P.time.len*(Real.sqrt Q.time.len*Real.sqrt Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center):=by ring
      _=_:=by rw [hh]
  rw [hEq]
  calc
    _≤∑ Q∈U,(C*e/Real.sqrt P.time.len)*(Q.time.len*packetWeight 8 P.time.len P.time.center Q.time.center):=
      sum_le_sum hterm
    _≤(C*e/Real.sqrt P.time.len)*(512*P.time.len*outsideWeight P.time a.top.time):=by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (actual_cross_partner_weight hS h ha hP) (div_nonneg (mul_nonneg hC.le he) (Real.sqrt_nonneg _))
    _=_:=by
      have hs:Real.sqrt P.time.len≠0:=(Real.sqrt_pos.2 P.time.len_pos).ne'
      field_simp [hs]
      calc
        _=512*C*e*P.time.len*outsideWeight P.time a.top.time:=by ring
        _=512*C*e*(Real.sqrt P.time.len)^2*outsideWeight P.time a.top.time:=by rw [Real.sq_sqrt P.time.len_pos.le]
        _=_:=by ring

def CrossGramConst (C:ℝ):ℝ:=
  Real.sqrt ((512*C)^2*512*(2048*pSeriesConst 4))

theorem cross_tree_bound {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (hS:separated S)(he:0≤e)(hB:∀ P∈S,P.bounded M)
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e)
    {C:ℝ}(hC:0<C)(hG:GramDecay C)
    {a:ForestStep (MultiTile ρ) TreeTop}(ha:a∈B):
    ∑ P∈a.core,‖packetCoefficient f P‖*crossCoefficient (forestCores B) f P≤
      CrossGramConst C*e^2*a.top.len:=by
  let D:ℝ:=(512*C)^2*512*(2048*pSeriesConst 4)
  have hD:0≤D:=by
    unfold D
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg (by norm_num) (pSeriesConst_nonneg 4))
  have h1:=forestCore_energy_upper h hE (fun _=>by positivity) ha
  have hsum := actual_tree_outside_sum hS a.top a.core
    ((h.1 a ha).2.2.1.trans (h.1 a ha).2.2.2.1) ((h.1 a ha).2.2.2.2.2.1)
  have h2 : ∑ P∈a.core,(crossCoefficient (forestCores B) f P)^2≤D*(e^2*a.top.len):=by
    calc
      _≤∑ P∈a.core,((512*C*e)^2*512)*(P.time.len*outsideWeight P.time a.top.time):=by
        apply sum_le_sum
        intro P hP
        have hh:=pow_le_pow_left₀ (crossCoefficient_nonneg _ _ _) (cross_coefficient_row hS he hB h hE hC hG ha hP) 2
        have ht:=outsideWeight_le P.time a.top.time
        have ht0:=outsideWeight_nonneg P.time a.top.time
        refine hh.trans ?_
        rw [mul_pow,mul_pow,Real.sq_sqrt P.time.len_pos.le]
        have hX:(outsideWeight P.time a.top.time)^2≤512*outsideWeight P.time a.top.time:=by
          nlinarith [mul_nonneg (sub_nonneg.mpr ht) ht0]
        calc
          _≤((512*C*e)^2*P.time.len)*(512*outsideWeight P.time a.top.time):=
            mul_le_mul_of_nonneg_left hX (mul_nonneg (sq_nonneg _) P.time.len_pos.le)
          _=_:=by ring
      _≤_:=by
        rw [←mul_sum]
        refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
        unfold D
        ring
  calc
    _≤Real.sqrt (∑ P∈a.core,‖packetCoefficient f P‖^2)*
        Real.sqrt (∑ P∈a.core,(crossCoefficient (forestCores B) f P)^2):=Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _≤Real.sqrt (e^2*a.top.len)*Real.sqrt (D*(e^2*a.top.len)):=
      mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (by positivity) (by positivity)
    _=_:=by
      have hprod:0≤e^2*a.top.len:=mul_nonneg (sq_nonneg _) a.top.len_pos.le
      rw [Real.sqrt_mul hD]
      calc
        _=Real.sqrt D*(Real.sqrt (e^2*a.top.len))^2:=by ring
        _=_:=by rw [Real.sq_sqrt hprod];unfold CrossGramConst D;ring

end
end PlanarFourier.OST
