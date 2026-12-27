import R157.ActualPhysicalSynthesis

/-! Exact active integer-translate count from Proposition 4.1 of 2612.07145v2.
The finite enclosing box is only used to enumerate all meeting translates;
the norm bound counts exactly the translates of Q=[-1/2,1/2)^d meeting K. -/
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d : ℕ}

/-- The exact finite active translate class, restricted to a proven enclosing box. -/
def activeTranslations (K : Set (X d)) (n : ℕ) : Finset (ZVec d) :=
  by
    classical
    exact (latticeBox d n).filter (fun k => (K ∩ (fun x : X d => x + latticeVec k) '' closedCube d).Nonempty)

lemma activeTranslations_exact {K : Set (X d)} {R : ℝ} {n : ℕ}
    (hK : ∀ x ∈ K, ‖x‖ ≤ R) (hn : R+1 ≤ n) (k : ZVec d) :
    k ∈ activeTranslations K n ↔
      (K ∩ (fun x : X d => x + latticeVec k) '' closedCube d).Nonempty := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨x,hx,q,hq,hxq⟩
    have hIdx : residueIndex q = 0 := by
      apply latticeVec_injective
      have h := residue_eq_of_bounds hq
      change q - latticeVec (residueIndex q) = q at h
      rw [latticeVec_zero]
      exact sub_eq_self.mp h
    have hEq : residueIndex x = k := by
      rw [←hxq,residueIndex_period,hIdx,zero_add]
    refine Finset.mem_filter.mpr ⟨?_,⟨x,hx,q,hq,hxq⟩⟩
    rw [←hEq]
    exact residue_index_bounded hn (hK x hx)

theorem periodic_integral_active_bound {K:Set (X d)} {R:ℝ}{n:ℕ}
    (hK:∀x∈K,‖x‖≤R)(hn:R+1≤n)(g:X d→ℝ≥0∞):
    (∫⁻ x in K,g (residue x))≤(activeTranslations K n).card*(∫⁻ x in closedCube d,g x):=by
  classical
  let U:=fun k:ZVec d=>(fun x:X d=>x+latticeVec k) '' closedCube d
  have hSub:K⊆⋃k∈activeTranslations K n,U k:=by
    intro x hx
    have hidx:=residue_index_bounded hn (hK x hx)
    have hU : x ∈ U (residueIndex x) := by
      refine ⟨residue x,residue_mem_cube x,?_⟩
      unfold residue
      abel
    have hActive : residueIndex x ∈ activeTranslations K n :=
      Finset.mem_filter.mpr ⟨hidx,⟨x,hx,hU⟩⟩
    exact Set.mem_iUnion.mpr ⟨residueIndex x,Set.mem_iUnion.mpr ⟨hActive,hU⟩⟩
  have hM:∀k:ZVec d,MeasurableSet (U k):=fun k=>(translate_measurableEmbedding _).measurableSet_image.mpr (closedCube_measurable _)
  have hDisj:Set.PairwiseDisjoint (↑(activeTranslations K n)) U:=by
    intro k hk l hl hkl
    apply Set.disjoint_left.mpr
    rintro x ⟨v,hv,hve⟩ ⟨w,hw,hwe⟩
    have he:v=w:=by
      have E:=congrArg residue (hve.trans hwe.symm)
      simpa only [residue_period,residue_eq_of_bounds hv,residue_eq_of_bounds hw] using E
    have hL:latticeVec k=latticeVec l:=add_left_cancel (he ▸ hve.trans hwe.symm)
    exact hkl (latticeVec_injective hL)
  have hRow:∀k:ZVec d,(∫⁻ x in U k,g (residue x))=∫⁻ x in closedCube d,g x:=by
    intro k
    let f:X d→X d:=fun x=>x+latticeVec k
    have hf:MeasurePreserving f (volume:Measure (X d)) volume:=measurePreserving_add_right _ _
    have hEmb:=translate_measurableEmbedding (latticeVec k)
    have hMap:Measure.map f (volume.restrict (closedCube d))=volume.restrict (U k):=by
      apply Measure.ext
      intro s hs
      rw [hEmb.map_apply,Measure.restrict_apply (hEmb.measurable hs),Measure.restrict_apply hs]
      have he:f ⁻¹' s∩closedCube d=f ⁻¹' (s∩U k):=by
        rw [Set.preimage_inter,show U k=f '' closedCube d from rfl,hEmb.injective.preimage_image]
      rw [he,hf.measure_preimage (hs.inter (hM k)).nullMeasurableSet]
    rw [←hMap,hEmb.lintegral_map]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (closedCube_measurable d)] with x hx
    change g (residue (x+latticeVec k))=g x
    rw [residue_period,residue_eq_of_bounds hx]
  calc
    _≤∫⁻ x in (⋃k∈activeTranslations K n,U k),g (residue x):=lintegral_mono' (Measure.restrict_mono hSub le_rfl) le_rfl
    _=∑k∈activeTranslations K n,(∫⁻ x in U k,g (residue x)):=lintegral_biUnion_finset hDisj (fun k hk=>hM k) _
    _=_:=by simp only [hRow,Finset.sum_const,nsmul_eq_mul]

variable {D : DilationData d}
theorem finite_tile_active_row_energy (T:TileData D)(L:Finset ℕ)(h:X (d+1)→ℂ)
    (hh:Measurable h){K:Set (X (d+1))}{R M:ℝ}{n:ℕ}
    (hKme:MeasurableSet K)(hK:∀x∈K,‖x‖≤R)(hN:R+1≤n)(hM:0≤M)(hBound:∀x,‖h x‖≤M)(hSupp:∀x∉K,h x=0)
    (g:TileFreq T→ℝ≥0∞)(hg:Measurable g):
    (∑l∈L,∫⁻ w,ENNReal.ofReal ((detAbs D.B)^l)*
      ENNReal.ofReal (‖h ((D.B^l) w.1)‖^2)*g (receivingTile T l w) ∂tileFreqVolume T)
      ≤ENNReal.ofReal (M^2)*(activeTranslations K n).card*(∫⁻ w,g w ∂tileFreqVolume T):=by
  let G:X (d+1)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖h x‖^2)*g (representative T x)
  have hG:Measurable G:=((hh.norm.pow_const 2).ennreal_ofReal).mul (hg.comp (representative_measurable T))
  have hRow:∀l:ℕ,(∫⁻ w,ENNReal.ofReal ((detAbs D.B)^l)*
      ENNReal.ofReal (‖h ((D.B^l) w.1)‖^2)*g (receivingTile T l w) ∂tileFreqVolume T)=
      ∫⁻ x in (D.B^l) '' waveletTile T,G x:=by
    intro l
    have H:=dilateTile_measurePreserving T l
    rw [←H.lintegral_comp hG,lintegral_smul_measure,smul_eq_mul]
    have hMe:Measurable (fun w:TileFreq T=>G ((D.B^l) w.1)):=hG.comp H.measurable
    rw [←lintegral_const_mul _ hMe]
    apply lintegral_congr
    intro w
    rw [←receiver_as_representative]
    unfold G
    rw [mul_assoc]
  rw [Finset.sum_congr rfl (fun l _=>hRow l)]
  rw [←lintegral_biUnion_finset (fun l hl k hk hlk=>positive_tile_pairwise_disjoint T hlk)
    (fun l hl=>(aut_measurableEmbedding _).measurableSet_image.mpr (waveletTile_measurable T))]
  have hGle:∀x,G x≤K.indicator (fun x=>ENNReal.ofReal (M^2)*g (representative T x)) x:=by
    intro x
    by_cases hX:x∈K
    · rw [Set.indicator_of_mem hX]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) hM).2 (hBound x))) _
    · rw [Set.indicator_of_notMem hX]
      unfold G
      simp [hSupp x hX]
  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
  refine (lintegral_mono hGle).trans ?_
  rw [lintegral_indicator]
  · have hMe:Measurable (fun x=>g (representative T x)):=hg.comp (representative_measurable T)
    rw [lintegral_const_mul _ hMe]
    have h:=periodic_integral_active_bound hK hN (fun x=>g (tileRepGlobal T x))
    rw [representative_ae_in_cube T g] at h
    rw [mul_assoc]
    exact mul_le_mul_right h _
  · exact hKme

variable {T : TileData D}
lemma shiftActiveRowEnergy (P:CutWaveletData T)(L:Finset ℕ)
    (f:TileChart T→ℂ)(hf:Measurable f):
    ∑l∈L,sqEnergy (tileChartVolume T) (fun z=>shiftCoeff P l z*f (shiftReceiver T l z))≤
      (ENNReal.ofReal (P.M^2)*(activeTranslations P.K P.n).card)*sqEnergy (tileChartVolume T) f:=by
  let A:=fun (l:ℕ)(j:ℤ)(w:TileFreq T)=>
    ENNReal.ofReal ((detAbs D.B)^l)*ENNReal.ofReal (‖P.h ((D.B^l) w.1)‖^2)*
      ENNReal.ofReal (‖f (j,receivingTile T l w)‖^2)
  have hRow:∀l:ℕ,sqEnergy (tileChartVolume T) (fun z=>shiftCoeff P l z*f (shiftReceiver T l z))=
      ∑' j:ℤ,∫⁻ w,A l j w ∂tileFreqVolume T:=by
    intro l
    unfold sqEnergy tileChartVolume
    rw [lintegral_prod _]
    · rw [lintegral_count]
      have hEq:(fun j:ℤ=>∫⁻ w:TileFreq T,ENNReal.ofReal (‖shiftCoeff P l (j,w)*f (shiftReceiver T l (j,w))‖^2) ∂tileFreqVolume T)=
          fun j=>∫⁻ w:TileFreq T,A l (j-(l:ℤ)) w ∂tileFreqVolume T:=by
        funext j
        apply lintegral_congr
        intro w
        rw [norm_mul,mul_pow,shiftCoeff_normsq,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (detAbs_pos D.B).le _) (sq_nonneg _)),
          ENNReal.ofReal_mul (pow_nonneg (detAbs_pos D.B).le _)]
        rfl
      rw [hEq]
      simpa only [Equiv.coe_addRight,sub_eq_add_neg] using
        (Equiv.addRight (-(l:ℤ))).tsum_eq (fun j:ℤ=>∫⁻ w,A l j w ∂tileFreqVolume T)
    · exact (((shiftCoeff_measurable P l).mul (hf.comp (shiftReceiver_measurable T l))).norm.pow_const 2).ennreal_ofReal.aemeasurable
  rw [Finset.sum_congr rfl (fun l _=>hRow l)]
  have hM:∀l∈L,Measurable (fun j:ℤ=>∫⁻ w,A l j w ∂tileFreqVolume T):=fun l hl=>measurable_of_countable _
  rw [←Finset.sum_congr rfl (fun l hl=>lintegral_count (f:=fun j:ℤ=>∫⁻ w,A l j w ∂tileFreqVolume T)),
    ←lintegral_finsetSum _ hM]
  have H:∀j:ℤ,(∑l∈L,∫⁻ w,A l j w ∂tileFreqVolume T)≤
      ENNReal.ofReal (P.M^2)*(activeTranslations P.K P.n).card*(∫⁻ w,ENNReal.ofReal (‖f (j,w)‖^2) ∂tileFreqVolume T):=by
    intro j
    let g:TileFreq T→ℝ≥0∞:=fun w=>ENNReal.ofReal (‖f (j,w)‖^2)
    have hg:Measurable g:=((hf.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
    exact finite_tile_active_row_energy T L P.h P.hMe P.Kme P.Kbound P.nLarge P.Mnonneg P.hBound P.hSupport g hg
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul _ (measurable_of_countable _),←lintegral_prod _ ((hf.norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  rfl


/-- Identical physical cutoff coefficients and indices, but the precise active
translate budget. No enlargement of the frequency cover count is assumed. -/
def actualActiveShiftData (P : CutWaveletData T) : WeightedShiftData (I:=ℕ) (tileChartVolume T) :=
  { actualWeightedShiftData P with
    energyC:=ENNReal.ofReal (P.M^2)*(activeTranslations P.K P.n).card
    energyFinite:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
    rowEnergy:=shiftActiveRowEnergy P _ }

theorem actualNilpotentChart_active_bound (P : CutWaveletData T) :
    ‖actualNilpotentChart P‖ ≤ Real.sqrt ((((P.N:ℝ≥0∞)*ENNReal.ofReal (P.M^2)*
      (activeTranslations P.K P.n).card)).toReal) := by
  let Q:=actualActiveShiftData P
  have hEq:actualNilpotentChart P=shiftOperator Q:=by
    ext f : 1
    apply Lp.ext
    exact (shiftLinear_ae (actualWeightedShiftData P) f).trans (shiftLinear_ae Q f).symm
  rw [hEq]
  simpa [Q,actualActiveShiftData,actualWeightedShiftData,mul_assoc] using shiftOperator_bound Q

def annularActiveShiftData (P : CutWaveletData T) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hK : ∀ x ∈ P.K,a≤D.star x ∧ D.star x≤b) : WeightedShiftData (I:=ℕ) (tileChartVolume T) :=
  { annularShiftData P ha hab hK with
    energyC:=ENNReal.ofReal (P.M^2)*(activeTranslations P.K P.n).card
    energyFinite:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
    rowEnergy:=shiftActiveRowEnergy P _ }

theorem actualNilpotentChart_exact_annular_bound (P : CutWaveletData T) {a b : ℝ} (ha : 0<a) (hab : a≤b)
    (hK : ∀ x ∈ P.K,a≤D.star x ∧ D.star x≤b) :
    ‖actualNilpotentChart P‖ ≤ Real.sqrt (((((1+Int.toNat ⌊Real.log (b/a)/Real.log (1/D.c)⌋:ℕ):ℝ≥0∞) *
      ENNReal.ofReal (P.M^2)*(activeTranslations P.K P.n).card)).toReal) := by
  let Q:=annularActiveShiftData P ha hab hK
  have hEq:actualNilpotentChart P=shiftOperator Q:=by
    ext f : 1
    apply Lp.ext
    exact (shiftLinear_ae (actualWeightedShiftData P) f).trans (shiftLinear_ae Q f).symm
  rw [hEq]
  simpa [Q,annularActiveShiftData,annularShiftData,actualWeightedShiftData,mul_assoc] using shiftOperator_bound Q

/-- Exact printed real inequality using the true meeting-translate count. -/
theorem actualNilpotentChart_real_exact_bound (P : CutWaveletData T) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hK : ∀ x∈P.K,a≤D.star x∧D.star x≤b) :
    ‖actualNilpotentChart P‖ ≤ P.M * Real.sqrt ((activeTranslations P.K P.n).card *
      (annularCount D a b : ℝ)) := by
  have h:=actualNilpotentChart_exact_annular_bound P ha hab hK
  change ‖actualNilpotentChart P‖≤Real.sqrt
    (((annularCount D a b:ℝ≥0∞)*ENNReal.ofReal (P.M^2)*
      ((activeTranslations P.K P.n).card:ℝ≥0∞)).toReal) at h
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sq_nonneg P.M)] at h
  have he : (annularCount D a b:ℝ)*P.M^2*((activeTranslations P.K P.n).card:ℝ) =
    P.M^2*((activeTranslations P.K P.n).card*(annularCount D a b:ℝ)) := by ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq P.Mnonneg] at h
  exact h


/-- Any actual contracting adapted gauge, not merely the finite-sum one
used to construct the tile, supplies the same scalar level count. -/
lemma activeGauge_power (B : Aut (d+1)) (s : X (d+1)→ℝ) {c:ℝ} (hc:0<c)
    (hstep:∀x,s (B⁻¹ x)≤c*s x) (k:ℕ) (x:X (d+1)) :
    s (((B⁻¹)^k) x)≤c^k*s x := by
  induction k generalizing x with
  | zero =>
    simp only [pow_zero,one_mul]
    change s x≤s x
    exact le_rfl
  | succ k ih =>
    rw [pow_succ,aut_mul_apply,pow_succ,mul_assoc]
    exact (ih (B⁻¹ x)).trans (mul_le_mul_of_nonneg_left (hstep x) (pow_nonneg hc.le _))

lemma activeGauge_growth_gap (B : Aut (d+1)) (s : X (d+1)→ℝ) {c:ℝ} (hc:0<c)
    (hstep:∀x,s (B⁻¹ x)≤c*s x) (w:X (d+1)) {m n:ℕ} (hm:m≤n) :
    s ((B^m) w)≤c^(n-m)*s ((B^n) w) := by
  have H:=activeGauge_power B s hc hstep (n-m) ((B^(n-m)) ((B^m) w))
  rw [←aut_mul_apply,inv_pow,inv_mul_cancel] at H
  have he : (B^(n-m)) ((B^m) w) = (B^n) w := by
    rw [←aut_mul_apply,←pow_add,show n-m+m=n by omega]
  rw [he] at H
  exact H
lemma activeGauge_diameter (B:Aut (d+1))(s:X (d+1)→ℝ){c:ℝ}(hc:0<c)(hc1:c<1)
    (hstep:∀x,s (B⁻¹ x)≤c*s x)(w:X (d+1)){a b:ℝ}
    (ha:0<a)(hab:a≤b){m n:ℕ}(hm:m≤n)
    (h1:a≤s ((B^m) w))(h2:s ((B^n) w)≤b):
    ((n-m:ℕ):ℝ)≤Real.log (b/a)/Real.log (1/c):=by
  have hb:0<b:=ha.trans_le hab
  have hLog:0<Real.log (1/c):=Real.log_pos ((lt_div_iff₀ hc).2 (by simpa using hc1))
  have hG:=activeGauge_growth_gap B s hc hstep w hm
  have hA:a≤c^(n-m)*b:=h1.trans (hG.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hc.le _)))
  have hE:(1/c)^(n-m)≤b/a:=by
    apply (le_div_iff₀ ha).2
    rw [div_pow,one_pow]
    have hPos:0<c^(n-m):=pow_pos hc _
    rw [one_div,←div_eq_inv_mul]
    exact (div_le_iff₀ hPos).2 (by simpa [mul_comm] using hA)
  have H : Real.log ((1/c)^(n-m))≤Real.log (b/a):=Real.strictMonoOn_log.monotoneOn (pow_pos (one_div_pos.mpr hc) _) (div_pos hb ha) hE
  rw [Real.log_pow] at H
  exact (le_div_iff₀ hLog).2 H

/-- Exact active-scale cardinality, without a bounded number of
candidate levels assumed in advance. -/
theorem activeGauge_count (B:Aut (d+1))(s:X (d+1)→ℝ){c:ℝ}(hc:0<c)(hc1:c<1)
    (hstep:∀x,s (B⁻¹ x)≤c*s x)(w:X (d+1)){a b:ℝ}
    (ha:0<a)(hab:a≤b)(S:Finset ℕ)
    (hS:∀n∈S,a≤s ((B^n) w)∧s ((B^n) w)≤b):
    S.card≤1+Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋:=by
  by_cases h:S.Nonempty
  · let m:=S.min' h
    let n:=S.max' h
    have hm:m∈S:=Finset.min'_mem _ _
    have hn:n∈S:=Finset.max'_mem _ _
    have hmn:m≤n:=Finset.min'_le _ _ hn
    have hSpan:=activeGauge_diameter B s hc hc1 hstep w ha hab hmn (hS m hm).1 (hS n hn).2
    have hFloor:(n-m:ℕ)≤Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋:=by
      have H:((n-m:ℕ):ℤ)≤⌊Real.log (b/a)/Real.log (1/c)⌋:=Int.le_floor.mpr (by exact_mod_cast hSpan)
      exact_mod_cast (Int.toNat_le_toNat H)
    have hSub:S⊆Finset.Icc m n:=by
      intro k hk
      simp only [Finset.mem_Icc]
      exact ⟨Finset.min'_le _ _ hk,Finset.le_max' _ _ hk⟩
    have hCard:=Finset.card_le_card hSub
    rw [Nat.card_Icc] at hCard
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Same shift as the construction, using the exact meeting translate count
and the level bound for any gauge satisfying the contraction inequality. -/
def arbitraryGaugeActiveShift (P : CutWaveletData T) (s:X (d+1)→ℝ) {c a b:ℝ}
    (hc:0<c)(hc1:c<1)(hstep:∀x,s (D.B⁻¹ x)≤c*s x)
    (ha:0<a)(hab:a≤b)(hK:∀x∈P.K,a≤s x∧s x≤b) : WeightedShiftData (I:=ℕ) (tileChartVolume T) :=
  { actualActiveShiftData P with
    activeCount:=1+Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋
    activeBound:=by
      intro z
      apply activeGauge_count D.B s hc hc1 hstep z.2.1 ha hab
      intro l hl
      have hNZ:shiftCoeff P l z≠0:=(Finset.mem_filter.mp hl).2
      apply hK
      by_contra h
      exact hNZ (by simp [shiftCoeff,P.hSupport _ h]) }

theorem actualNilpotentChart_arbitraryGauge_bound (P : CutWaveletData T) (s:X (d+1)→ℝ)
    {c a b:ℝ}(hc:0<c)(hc1:c<1)(hstep:∀x,s (D.B⁻¹ x)≤c*s x)
    (ha:0<a)(hab:a≤b)(hK:∀x∈P.K,a≤s x∧s x≤b) :
    ‖actualNilpotentChart P‖ ≤ P.M*Real.sqrt (((activeTranslations P.K P.n).card:ℝ) *
      ((1+Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋:ℕ):ℝ)) := by
  let Q:=arbitraryGaugeActiveShift P s hc hc1 hstep ha hab hK
  have hEq:actualNilpotentChart P=shiftOperator Q:=by
    ext f : 1
    apply Lp.ext
    exact (shiftLinear_ae (actualWeightedShiftData P) f).trans (shiftLinear_ae Q f).symm
  let j:=1+Int.toNat ⌊Real.log (b/a)/Real.log (1/c)⌋
  let k:=(activeTranslations P.K P.n).card
  have H : ‖actualNilpotentChart P‖≤Real.sqrt (((j:ℝ≥0∞)*ENNReal.ofReal (P.M^2)*(k:ℝ≥0∞)).toReal) := by
    rw [hEq]
    simpa [Q,arbitraryGaugeActiveShift,actualActiveShiftData,j,k,mul_assoc] using shiftOperator_bound Q
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sq_nonneg P.M)] at H
  have he:(j:ℝ)*P.M^2*(k:ℝ)=P.M^2*((k:ℝ)*(j:ℝ)):=by ring
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq P.Mnonneg] at H
  exact H

end
end R157

#print axioms R157.activeTranslations_exact
#print axioms R157.periodic_integral_active_bound
#print axioms R157.finite_tile_active_row_energy
#print axioms R157.shiftActiveRowEnergy
#print axioms R157.actualNilpotentChart_active_bound
#print axioms R157.actualNilpotentChart_exact_annular_bound
#print axioms R157.actualNilpotentChart_real_exact_bound
#print axioms R157.activeGauge_power
#print axioms R157.activeGauge_growth_gap
#print axioms R157.activeGauge_diameter
#print axioms R157.activeGauge_count
#print axioms R157.actualNilpotentChart_arbitraryGauge_bound
