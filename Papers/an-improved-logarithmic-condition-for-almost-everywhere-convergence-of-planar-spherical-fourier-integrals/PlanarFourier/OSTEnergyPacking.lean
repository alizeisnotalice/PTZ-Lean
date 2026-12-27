import PlanarFourier.OSTEnergyGram
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical BigOperators
noncomputable section

def forestLength {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop)):ℝ:=
  (B.map (fun b=>b.top.len)).sum

lemma forestLength_nonneg {ρ:TreeClass}(B:List (ForestStep (MultiTile ρ) TreeTop)):
    0≤forestLength B:=by
  unfold forestLength
  exact List.sum_nonneg (fun x hx=>by obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hx;exact b.top.len_pos.le)

lemma sum_map_mono_real {α:Type*}(B:List α)(f g:α→ℝ)(h:∀b∈B,f b≤g b):
    (B.map f).sum≤(B.map g).sum:=by
  induction B with
  | nil=>simp
  | cons b B ih=>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h b (List.mem_cons_self)) (ih (fun a ha=>h a (List.mem_cons_of_mem _ ha)))

lemma forest_energy_total_bounds {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e):
    (e/2)^2*forestLength B≤∑ P∈forestCores B,‖packetCoefficient f P‖^2 ∧
    (∑ P∈forestCores B,‖packetCoefficient f P‖^2)≤e^2*forestLength B:=by
  rw [forestCores_sum h]
  constructor
  · unfold forestLength
    rw [←List.sum_map_mul_left]
    exact sum_map_mono_real B _ _ (fun b hb=>(h.1 b hb).2.2.2.2.1.le)
  · unfold forestLength
    rw [←List.sum_map_mul_left]
    exact sum_map_mono_real B _ _ (fun b hb=>forestCore_energy_upper h hE (fun _=>by positivity) hb)

lemma forest_cross_total {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (hS:separated S)(he:0≤e)(hB:∀ P∈S,P.bounded M)
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e)
    {C:ℝ}(hC:0<C)(hG:GramDecay C):
    (∑ P∈forestCores B,‖packetCoefficient f P‖*crossCoefficient (forestCores B) f P)≤
      CrossGramConst C*e^2*forestLength B:=by
  rw [forestCores_sum h]
  unfold forestLength
  rw [←List.sum_map_mul_left]
  exact sum_map_mono_real B _ _ (fun b hb=>cross_tree_bound hS he hB h hE hC hG hb)

def EnergyPackingConst (C:ℝ):ℝ := C*(2*pSeriesConst 8)+2*CrossGramConst C

theorem energyForest_synthesis {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (hS:separated S)(he:0≤e)(hB:∀ P∈S,P.bounded M)
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e)
    {C:ℝ}(hC:0<C)(hG:GramDecay C):
    ‖∑ P∈forestCores B,packetCoefficient f P • tileVector P‖^2≤
      EnergyPackingConst C*e^2*forestLength B:=by
  let A:=forestCores B
  let c (P:MultiTile ρ):ℝ:=‖packetCoefficient f P‖
  let d (P Q:MultiTile ρ):ℝ:=c P*c Q*gram P Q
  have hsym (P Q:MultiTile ρ):d P Q=d Q P:=by unfold d;rw [gram_symm];ring
  have hsame:=same_scale_gram_bound A (fun P:MultiTile ρ=>P.time.len) c gram (C*(2*pSeriesConst 8))
    (fun _=>norm_nonneg _) gram_nonneg gram_symm
    (fun P hp=>same_scale_packet_row S A hS (forestCores_subset h) hC hG hp)
  have htotal:=forest_energy_total_bounds h hE
  have hcross:=forest_cross_total hS he hB h hE hC hG
  calc
    _≤∑ P∈A,∑ Q∈A,d P Q:=finite_synthesis_gram A tileVector (packetCoefficient f)
    _=(∑ P∈A,∑ Q∈A.filter (fun Q=>Q.time.len=P.time.len),d P Q)+
        2*(∑ P∈A,∑ Q∈A.filter (fun Q=>Q.time.len<P.time.len),d P Q):=
      gram_partition_by_scale A _ _ hsym
    _≤(C*(2*pSeriesConst 8))*(e^2*forestLength B)+2*(CrossGramConst C*e^2*forestLength B):=by
      apply add_le_add
      · exact hsame.trans (mul_le_mul_of_nonneg_left htotal.2 (mul_nonneg hC.le (mul_nonneg (by norm_num) (pSeriesConst_nonneg 8))))
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        convert hcross using 1
        apply sum_congr rfl
        intro P hP
        unfold crossCoefficient d
        rw [mul_sum]
        apply sum_congr rfl
        intro Q hQ
        unfold c
        ring
    _=_:=by unfold EnergyPackingConst;ring

lemma synthesis_inner_coeff_sq {ρ:TreeClass}(A:Finset (MultiTile ρ))(f:TimeL2):
    ‖inner ℂ (∑ P∈A,packetCoefficient f P • tileVector P) f‖=
      ∑ P∈A,‖packetCoefficient f P‖^2:=by
  have he (z:ℂ):star z*z=((‖z‖^2:ℝ):ℂ):=by
    rw [mul_comm]
    simpa only [←Complex.sq_norm] using Complex.mul_conj z
  have hsum:inner ℂ (∑ P∈A,packetCoefficient f P • tileVector P) f=
      ((∑ P∈A,‖packetCoefficient f P‖^2:ℝ):ℂ):=by
    rw [sum_inner,Complex.ofReal_sum]
    apply sum_congr rfl
    intro P hP
    rw [inner_smul_left]
    change star (packetCoefficient f P)*packetCoefficient f P=_
    exact he _
  rw [hsum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _=>sq_nonneg _))]

theorem actual_energy_length {ρ:TreeClass}{S:Finset (MultiTile ρ)}{M:ℤ}{f:TimeL2}{e:ℝ}
    {B:List (ForestStep (MultiTile ρ) TreeTop)}
    (hS:separated S)(he:0<e)(hB:∀ P∈S,P.bounded M)
    (h:EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e)
    {C:ℝ}(hC:0<C)(hG:GramDecay C):
    forestLength B≤16*EnergyPackingConst C*‖f‖^2/e^2:=by
  let L:=forestLength B
  let v:=∑ P∈forestCores B,packetCoefficient f P • tileVector P
  let W:=∑ P∈forestCores B,‖packetCoefficient f P‖^2
  let K:=EnergyPackingConst C
  have hL:0≤L:=forestLength_nonneg B
  have hW:0≤W:=sum_nonneg (fun _ _=>sq_nonneg _)
  have hK:0≤K:=by
    unfold K EnergyPackingConst
    exact add_nonneg (mul_nonneg hC.le (mul_nonneg (by norm_num) (pSeriesConst_nonneg 8))) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hlo:(e/2)^2*L≤W:=(forest_energy_total_bounds h hE).1
  have hnorm:‖v‖^2≤K*e^2*L:=energyForest_synthesis hS he.le hB h hE hC hG
  have hCS:W≤‖v‖*‖f‖:=by
    calc
      W=‖inner ℂ v f‖:=(synthesis_inner_coeff_sq (forestCores B) f).symm
      _≤_:=norm_inner_le_norm _ _
  have hsq:=pow_le_pow_left₀ (by positivity : 0≤(e/2)^2*L) (hlo.trans hCS) 2
  have hsq':((e/2)^2*L)^2≤(K*e^2*L)*‖f‖^2:=hsq.trans (by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  by_cases hzero:L=0
  · rw [show forestLength B=L from rfl,hzero];positivity
  have hLp:0<L:=lt_of_le_of_ne hL (Ne.symm hzero)
  have hE2 : 0<e^2:=pow_pos he _
  change L≤16*K*‖f‖^2/e^2
  apply (le_div_iff₀ hE2).mpr
  apply le_of_mul_le_mul_left _ (mul_pos hE2 hLp)
  nlinarith only [hsq']

theorem actual_energy_selection {ρ:TreeClass}(S:Finset (MultiTile ρ))(L M:ℤ)
    (f:TimeL2)(e:ℝ)(he:0<e)(hS:separated S)
    (hL:∀ P∈S,L≤P.time.scale)(hB:∀ P∈S,P.bounded M)
    (hE:energyBound S M (fun P=>‖packetCoefficient f P‖^2) e):
    ∃ B:List (ForestStep (MultiTile ρ) TreeTop),
      EnergyForest S M (fun P=>‖packetCoefficient f P‖^2) e B ∧
      forestLength B≤16*EnergyPackingConst (Classical.choose exists_gram_decay)*‖f‖^2/e^2 ∧
      energyBound (S\forestRemoved B) M (fun P=>‖packetCoefficient f P‖^2) (e/2) := by
  obtain ⟨B,h,hr⟩:=actual_energy_greedy S L M (fun P=>‖packetCoefficient f P‖^2) e he (fun _=>by positivity) hL
  let C:=Classical.choose exists_gram_decay
  have hC:0<C∧GramDecay C:=Classical.choose_spec exists_gram_decay
  exact ⟨B,h,actual_energy_length hS he hB h hE hC.1 hC.2,hr⟩

end
end PlanarFourier.OST
