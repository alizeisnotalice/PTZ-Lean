import PlanarFourier.AngularSpectrum

/- Canonical consolidated source component: PlanarFourier.AngularAssembly -/

namespace PlanarFourier
open MeasureTheory Set Finset R210.Actual
open scoped Classical ENNReal Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 2800000

def sectorInv (s:Spectrum)(h:ℕ)(i:Fin (2^h))(x:E):ℂ:=(sectorSpectrum s h i).inverse x
def neighborValue (s:Spectrum)(h:ℕ)(x:E):ℂ:=neighborProducts (fun i:Fin (2^h)=>sectorInv s h i x)
def separatedValue (s:Spectrum)(h:ℕ)(x:E):ℂ:=separatedProducts h (fun i:Fin (2^(h+1))=>sectorInv s (h+1) i x)

lemma neighborValue_start (s:Spectrum)(x:E):
    neighborValue s 0 x=s.inverse x*star (s.inverse x):=by
  have H:=spectrum_sum_inverse s 0 x
  change (∑i:Fin 1,(sectorSpectrum s 0 i).inverse x)=s.inverse x at H
  simp only [Fin.sum_univ_one] at H
  unfold neighborValue neighborProducts sectorInv
  change (∑i:Fin 1,∑j:Fin 1,if angularNear 0 i.val j.val then
      (sectorSpectrum s 0 i).inverse x*star ((sectorSpectrum s 0 j).inverse x) else 0)=_
  simp [H,angularNear,circleGap,rankGap]

lemma neighborValue_step (s:Spectrum)(h:ℕ)(x:E):
    neighborValue s h x=separatedValue s h x+neighborValue s (h+1) x:=by
  unfold neighborValue separatedValue sectorInv
  have H:=neighbor_refine h (fun i:Fin (2^(h+1))=>(sectorSpectrum s (h+1) i).inverse x)
  simp_rw [sectorInverse_refine s h] at H
  exact H

lemma neighbor_telescoping (s:Spectrum)(m:ℕ)(x:E):
    s.inverse x*star (s.inverse x)=
      (∑h∈Finset.range m,separatedValue s h x)+neighborValue s m x:=by
  induction m with
  | zero=>simpa only [Finset.range_zero,Finset.sum_empty,zero_add] using (neighborValue_start s x).symm
  | succ m ih=>rw [ih,neighborValue_step s m,Finset.sum_range_succ];ring

def pairAbsolute {ι:Type*}[Fintype ι](R:ι→ι→Prop)[DecidableRel R](U:ι→E→ℂ)(x:E):ℝ≥0∞:=
  ∑i:ι,∑k:ι,if R i k then ENNReal.ofReal (‖U i x‖*‖U k x‖) else 0
lemma pairAbsolute_measurable {ι:Type*}[Fintype ι](R:ι→ι→Prop)[DecidableRel R]
    (U:ι→E→ℂ)(hU:∀i,Measurable (U i)):
    Measurable (pairAbsolute R U):=by
  unfold pairAbsolute
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro k hk
  by_cases h:R i k
  · simp only [h,if_true];exact ((hU i).norm.mul (hU k).norm).ennreal_ofReal
  · simp [h]
lemma pairAbsolute_integral {ι:Type*}[Fintype ι](R:ι→ι→Prop)[DecidableRel R]
    (U:ι→E→ℂ)(hU:∀i,Measurable (U i))(B:Set E):
    (∫⁻x in B,pairAbsolute R U x)=
      ∑i:ι,∑k:ι,if R i k then (∫⁻x in B,ENNReal.ofReal (‖U i x‖*‖U k x‖)) else 0:=by
  unfold pairAbsolute
  rw [lintegral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [lintegral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k hk
      by_cases h:R i k <;> simp [h]
    · intro k hk
      by_cases h:R i k
      · simp only [h,if_true];exact ((hU i).norm.mul (hU k).norm).ennreal_ofReal
      · simp [h]
  · intro i hi
    apply Finset.measurable_sum
    intro k hk
    by_cases h:R i k
    · simp only [h,if_true];exact ((hU i).norm.mul (hU k).norm).ennreal_ofReal
    · simp [h]

lemma pairAbs_controls {ι:Type*}[Fintype ι](R:ι→ι→Prop)[DecidableRel R](U:ι→E→ℂ)(x:E):
    ENNReal.ofReal ‖∑i:ι,∑k:ι,if R i k then U i x*star (U k x) else 0‖≤pairAbsolute R U x:=by
  unfold pairAbsolute
  -- Direct norm triangle inequality before changing to extended reals.
  have he:(∑i:ι,∑k:ι,if R i k then ENNReal.ofReal (‖U i x‖*‖U k x‖) else 0)=
      ENNReal.ofReal (∑i:ι,∑k:ι,if R i k then ‖U i x‖*‖U k x‖ else 0):=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>by split <;> positivity))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>by split <;> positivity)]
    apply Finset.sum_congr rfl
    intro k hk
    by_cases h:R i k <;> simp [h]
  rw [he]
  have H:‖∑i:ι,∑k:ι,if R i k then U i x*star (U k x) else 0‖≤
      ∑i:ι,∑k:ι,if R i k then ‖U i x‖*‖U k x‖ else 0:=by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _=>?_))
    by_cases h:R i k <;> simp [h,norm_mul]
  exact ENNReal.ofReal_le_ofReal H

def sectorTotalConstant:ℝ:=16*sectorBilinearConstant+10*sectorSingleConstant
lemma sectorTotalConstant_pos:0<sectorTotalConstant:=by unfold sectorTotalConstant;(have hpos0:=sectorBilinearConstant_pos; have hpos1:=sectorSingleConstant_pos; positivity)

lemma separated_scale_budget (j h:ℕ)(hwh:meshStep j≤ (angularScale (h+1))^2)
    (R:ℝ)(hR:1≤R)(hRw:R+meshStep j≤2)
    {δ:ℝ}(hδ:0≤δ)(B:Set E)(hB:MeasurableSet B)
    (hDensity:∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))
    (s:Spectrum)(hs:∀ξ,¬ (R≤‖ξ‖∧‖ξ‖≤R+meshStep j)→s ξ=0):
    (∫⁻x in B,pairAbsolute (fun i k:Fin (2^(h+1))=>firstSeparated h i.val k.val)
        (sectorInv s (h+1)) x)≤
      ENNReal.ofReal (16*sectorBilinearConstant*Real.sqrt δ)*energy volume s.inverse:=by
  let A:=fun i:Fin (2^(h+1))=>energy volume (sectorSpectrum s (h+1) i).inverse
  let C:=ENNReal.ofReal (sectorBilinearConstant*Real.sqrt δ)
  rw [pairAbsolute_integral (fun i k:Fin (2^(h+1))=>firstSeparated h i.val k.val) (sectorInv s (h+1))
    (fun i=>(sectorSpectrum s (h+1) i).inverse_continuous.measurable) B]
  calc
    _≤∑i:Fin (2^(h+1)),∑k:Fin (2^(h+1)),C*(if firstSeparated h i.val k.val then A i+A k else 0):=by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro k hk
      by_cases hsep:firstSeparated h i.val k.val
      · simp only [hsep,if_true]
        exact actual_sparse_separated_sector j (h+1) i.val k.val i.isLt k.isLt hwh R hR hRw
          (firstSeparated_gap i.isLt k.isLt hsep.1 hsep.2) hδ B hB hDensity
          (sectorSpectrum s _ i) (sectorSpectrum s _ k)
          (sectorSpectrum_support s _ i hs) (sectorSpectrum_support s _ k hs)
      · simp [hsep]
    _=C*(∑i:Fin (2^(h+1)),∑k:Fin (2^(h+1)),if firstSeparated h i.val k.val then A i+A k else 0):=by
      simp_rw [Finset.mul_sum]
    _≤C*((2*(8:ℝ≥0∞))*∑i:Fin (2^(h+1)),A i):=
      mul_le_mul_left' (symmetric_pair_charge _ (fun i k=>firstSeparated_symm h i.val k.val)
        8 (firstSeparated_degree h) A) _
    _=_:=by
      unfold A C
      rw [spectrum_sector_energy]
      have he:ENNReal.ofReal (sectorBilinearConstant*Real.sqrt δ)*(2*(8:ℝ≥0∞))=
        ENNReal.ofReal (16*sectorBilinearConstant*Real.sqrt δ):=by
        have hC:0≤sectorBilinearConstant*Real.sqrt δ:=by
          have hpos0:=sectorBilinearConstant_pos
          positivity
        rw [show (2*(8:ℝ≥0∞))=ENNReal.ofReal (16:ℝ) by norm_num,
          ←ENNReal.ofReal_mul hC]
        congr 1;ring
      rw [←mul_assoc,he]

lemma deepest_scale_budget (j h:ℕ)(hwh:meshStep j≤ (angularScale h)^2)(hh:(angularScale h)^2≤2*meshStep j)
    (R:ℝ)(hR:1≤R)(hRw:R+meshStep j≤2)
    {δ:ℝ}(hδ:0≤δ)(B:Set E)(hB:MeasurableSet B)
    (hDensity:∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))
    (s:Spectrum)(hs:∀ξ,¬ (R≤‖ξ‖∧‖ξ‖≤R+meshStep j)→s ξ=0):
    (∫⁻x in B,pairAbsolute (fun i k:Fin (2^h)=>angularNear h i.val k.val)
        (sectorInv s h) x)≤
      ENNReal.ofReal (10*sectorSingleConstant*δ)*energy volume s.inverse:=by
  let A:=fun i:Fin (2^h)=>energy volume (sectorSpectrum s h i).inverse
  let C:=ENNReal.ofReal (sectorSingleConstant*δ)
  rw [pairAbsolute_integral (fun i k:Fin (2^h)=>angularNear h i.val k.val) (sectorInv s h)
    (fun i=>(sectorSpectrum s h i).inverse_continuous.measurable) B]
  have H (i:Fin (2^h)):(∫⁻x in B,ENNReal.ofReal (‖sectorInv s h i x‖^2))≤C*A i:=
    actual_sparse_deep_sector j h i.val i.isLt hwh hh R hR hRw hδ B hB hDensity
      (sectorSpectrum s h i) (sectorSpectrum_support s h i hs)
  calc
    _≤∑i:Fin (2^h),∑k:Fin (2^h),C*(if angularNear h i.val k.val then A i+A k else 0):=by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro k hk
      by_cases hnear:angularNear h i.val k.val
      · simp only [hnear,if_true]
        calc
          _≤∫⁻x in B,ENNReal.ofReal (‖sectorInv s h i x‖^2)+ENNReal.ofReal (‖sectorInv s h k x‖^2):=by
            apply lintegral_mono
            intro x
            change ENNReal.ofReal (‖sectorInv s h i x‖*‖sectorInv s h k x‖)≤
                ENNReal.ofReal (‖sectorInv s h i x‖^2)+ENNReal.ofReal (‖sectorInv s h k x‖^2)
            rw [←ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖sectorInv s h i x‖-‖sectorInv s h k x‖)])
          _= (∫⁻x in B,ENNReal.ofReal (‖sectorInv s h i x‖^2))+
              (∫⁻x in B,ENNReal.ofReal (‖sectorInv s h k x‖^2)):=by
            have hm:Measurable (fun x:E=>ENNReal.ofReal (‖sectorInv s h i x‖^2)):=
              ((sectorSpectrum s h i).inverse_continuous.measurable.norm.pow_const 2).ennreal_ofReal
            exact lintegral_add_left hm (fun x:E=>ENNReal.ofReal (‖sectorInv s h k x‖^2))
          _≤_:=by rw [mul_add];exact add_le_add (H i) (H k)
      · simp [hnear]
    _=C*(∑i:Fin (2^h),∑k:Fin (2^h),if angularNear h i.val k.val then A i+A k else 0):=by
      simp_rw [Finset.mul_sum]
    _≤C*((2*(5:ℝ≥0∞))*∑i:Fin (2^h),A i):=
      mul_le_mul_left' (symmetric_pair_charge _ (fun i k=>angularNear_symm h i.val k.val)
        5 (angularNear_degree h) A) _
    _=_:=by
      unfold A C
      rw [spectrum_sector_energy,←mul_assoc]
      congr 1
      have hC:0≤sectorSingleConstant*δ:=by
        have hpos0:=sectorSingleConstant_pos
        positivity
      rw [show (2*(5:ℝ≥0∞))=ENNReal.ofReal (10:ℝ) by norm_num,
        ←ENNReal.ofReal_mul hC]
      congr 1;ring

/-- Full sparse estimate for genuine bounded integrable Fourier spectra;
the next receiver passes to arbitrary actual L² inputs by approximation. -/
theorem sparse_spectrum_bound (j:ℕ)(R:ℝ)(hR:1≤R)(hRw:R+meshStep j≤2)
    {δ:ℝ}(hδ:0≤δ)(hδ1:δ≤1)(B:Set E)(hB:MeasurableSet B)
    (hDensity:∀q,volume (B∩gridSquare j q)≤ENNReal.ofReal (δ*(gridSide j)^2))
    (s:Spectrum)(hs:∀ξ,¬ (R≤‖ξ‖∧‖ξ‖≤R+meshStep j)→s ξ=0):
    (∫⁻x in B,ENNReal.ofReal (‖s.inverse x‖^2))≤
      ENNReal.ofReal (sectorTotalConstant*(1+(j:ℝ))*Real.sqrt δ)*energy volume s.inverse:=by
  let m:=angularDepth j
  let V:ℕ→E→ℝ≥0∞:=fun h=>pairAbsolute (fun i k:Fin (2^(h+1))=>firstSeparated h i.val k.val) (sectorInv s (h+1))
  let W:E→ℝ≥0∞:=pairAbsolute (fun i k:Fin (2^m)=>angularNear m i.val k.val) (sectorInv s m)
  have hm:∀h,Measurable (V h):=fun h=>pairAbsolute_measurable _ _ (fun i=>(sectorSpectrum s _ i).inverse_continuous.measurable)
  have hW:Measurable W:=pairAbsolute_measurable _ _ (fun i=>(sectorSpectrum s _ i).inverse_continuous.measurable)
  have hpoint:∀x:E,ENNReal.ofReal (‖s.inverse x‖^2)≤ (∑h∈Finset.range m,V h x)+W x:=by
    intro x
    have he:‖s.inverse x‖^2=‖s.inverse x*star (s.inverse x)‖:=by rw [norm_mul,norm_star,pow_two]
    rw [he,neighbor_telescoping s m]
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply add_le_add
    · refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
      exact Finset.sum_le_sum (fun h hh=>pairAbs_controls _ _ x)
    · exact pairAbs_controls _ _ x
  have hSum:(∑h∈Finset.range m,∫⁻x in B,V h x)≤
      (m:ℝ≥0∞)*ENNReal.ofReal (16*sectorBilinearConstant*Real.sqrt δ)*energy volume s.inverse:=by
    refine (Finset.sum_le_sum (fun h hh=>separated_scale_budget j h
      (depth_uncertainty j (h+1) (Nat.succ_le_of_lt (Finset.mem_range.mp hh))) R hR hRw hδ B hB hDensity s hs)).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ac_rfl
  have hDeep:=deepest_scale_budget j m (depth_uncertainty j m le_rfl) (deepest_uncertainty j)
    R hR hRw hδ B hB hDensity s hs
  have hδsqrt:δ≤Real.sqrt δ:=by
    have hx:Real.sqrt δ≤1:=by simpa using Real.sqrt_le_sqrt hδ1
    nlinarith [Real.sqrt_nonneg δ,Real.sq_sqrt hδ]
  have hmj:(m:ℝ)≤j:=by exact_mod_cast (Nat.div_le_self j 2)
  calc
    _≤∫⁻x in B,(∑h∈Finset.range m,V h x)+W x:=lintegral_mono hpoint
    _=(∑h∈Finset.range m,∫⁻x in B,V h x)+(∫⁻x in B,W x):=by
      rw [lintegral_add_left (Finset.measurable_sum _ (fun h _=>hm h)) _,lintegral_finset_sum _ (fun h _=>hm h)]
    _≤ (m:ℝ≥0∞)*ENNReal.ofReal (16*sectorBilinearConstant*Real.sqrt δ)*energy volume s.inverse+
          ENNReal.ofReal (10*sectorSingleConstant*δ)*energy volume s.inverse:=add_le_add hSum hDeep
    _≤_:=by
      rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg m),←add_mul,
        ←ENNReal.ofReal_add (by (have hpos0:=sectorBilinearConstant_pos; positivity)) (by (have hpos0:=sectorSingleConstant_pos; positivity))]
      apply mul_le_mul_right'
      apply ENNReal.ofReal_le_ofReal
      unfold sectorTotalConstant
      have hBpos:=sectorBilinearConstant_pos
      have hSpos:=sectorSingleConstant_pos
      nlinarith [mul_le_mul_of_nonneg_left hmj (by positivity:0≤16*sectorBilinearConstant*Real.sqrt δ),
        mul_le_mul_of_nonneg_left hδsqrt (by positivity:0≤10*sectorSingleConstant),
        mul_nonneg (by positivity:0≤16*sectorBilinearConstant) (Real.sqrt_nonneg δ),
        mul_nonneg (by positivity:0≤10*sectorSingleConstant*(j:ℝ)) (Real.sqrt_nonneg δ)]

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.AngularActualL2 -/

namespace PlanarFourier
open MeasureTheory Set Filter Complex R210.Actual
open scoped Classical ENNReal FourierTransform RealInnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000

def actualBandRep (U:ActualL2)(a b:ℝ):E→ℂ:=
  (radialBand a b).indicator ((Lp.aestronglyMeasurable (FT U)).mk (FT U))
lemma actualBandRep_measurable (U:ActualL2)(a b:ℝ):Measurable (actualBandRep U a b):=
  (Lp.aestronglyMeasurable (FT U)).stronglyMeasurable_mk.measurable.indicator (radialBand_measurable _ _)
lemma actualBandRep_ae {U:ActualL2}{a b:ℝ}
    (hs:∀ᵐ ξ∂ (volume:Measure E),ξ∉radialBand a b→FT U ξ=0):
    actualBandRep U a b=ᵐ[volume] FT U:=by
  filter_upwards [hs,(Lp.aestronglyMeasurable (FT U)).ae_eq_mk] with ξ hξ hm
  unfold actualBandRep
  by_cases h:ξ∈radialBand a b
  · rw [indicator_of_mem h,←hm]
  · rw [indicator_of_notMem h,hξ h]
lemma actualBandRep_integrable (U:ActualL2)(a b:ℝ):Integrable (actualBandRep U a b):=by
  have H:=bandInv_integrable (FT U) a b
  refine H.congr ?_
  filter_upwards [(Lp.aestronglyMeasurable (FT U)).ae_eq_mk] with ξ hξ
  rw [bandSymbol_at]
  unfold actualBandRep
  by_cases h:ξ∈radialBand a b
  · have hp:a<‖ξ‖∧‖ξ‖≤b:=h
    rw [if_pos hp,one_mul,indicator_of_mem h]
    exact hξ
  · have hp:¬(a<‖ξ‖∧‖ξ‖≤b):=h
    rw [if_neg hp,zero_mul,indicator_of_notMem h]
lemma actualBandRep_support (U:ActualL2)(a b:ℝ):
    ∀ξ∉radialBand a b,actualBandRep U a b ξ=0:=fun ξ h=>indicator_of_notMem h _
def boundedBandRep (U:ActualL2)(a b:ℝ)(n:ℕ):Spectrum where
  fn:={ξ:E|‖actualBandRep U a b ξ‖≤ (n:ℝ)}.indicator (actualBandRep U a b)
  meas:=(actualBandRep_measurable _ _ _).indicator
    (measurableSet_le (actualBandRep_measurable _ _ _).norm measurable_const)
  int:=(actualBandRep_integrable _ _ _).indicator
    (measurableSet_le (actualBandRep_measurable _ _ _).norm measurable_const)
  bound:=⟨n,fun ξ=>by
    by_cases h:ξ∈{z:E|‖actualBandRep U a b z‖≤ (n:ℝ)}
    · rw [indicator_of_mem h]
      exact h
    · rw [indicator_of_notMem h,norm_zero]
      exact Nat.cast_nonneg _⟩
lemma boundedBandRep_norm {U:ActualL2}{a b:ℝ}(n:ℕ)(ξ:E):
    ‖boundedBandRep U a b n ξ‖≤‖actualBandRep U a b ξ‖:=by
  change ‖{ξ:E|‖actualBandRep U a b ξ‖≤ (n:ℝ)}.indicator _ ξ‖≤_
  by_cases h:ξ∈{z:E|‖actualBandRep U a b z‖≤ (n:ℝ)}
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h,norm_zero]
    exact norm_nonneg _
lemma boundedBandRep_support {U:ActualL2}{a b:ℝ}(n:ℕ):
    ∀ξ∉radialBand a b,boundedBandRep U a b n ξ=0:=by
  intro ξ hξ
  have h:=actualBandRep_support U a b ξ hξ
  change {z:E|‖actualBandRep U a b z‖≤ (n:ℝ)}.indicator (actualBandRep U a b) ξ=0
  by_cases h0:ξ∈{z:E|‖actualBandRep U a b z‖≤ (n:ℝ)}
  · rw [indicator_of_mem h0,h]
  · exact indicator_of_notMem h0 (actualBandRep U a b)
lemma boundedBandRep_eventual (U:ActualL2)(a b:ℝ)(ξ:E):
    (fun n:ℕ=>boundedBandRep U a b n ξ)=ᶠ[atTop] fun _=>actualBandRep U a b ξ:=by
  obtain ⟨N,hN⟩:=exists_nat_ge ‖actualBandRep U a b ξ‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have H:‖actualBandRep U a b ξ‖≤ (n:ℝ):=hN.trans (by exact_mod_cast hn)
  exact indicator_of_mem (show ξ∈{z:E|‖actualBandRep U a b z‖≤(n:ℝ)} from H) (actualBandRep U a b)
lemma boundedBandRep_inverse_tendsto (U:ActualL2)(a b:ℝ)(x:E):
    Tendsto (fun n:ℕ=>(boundedBandRep U a b n).inverse x) atTop (𝓝 (𝓕⁻ (actualBandRep U a b) x)):=by
  simp_rw [Spectrum.inverse,Real.fourierIntegralInv_eq']
  let phase:E→ℂ:=fun ξ=>Complex.exp (↑ (2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hphase:Continuous phase:=by unfold phase;fun_prop
  have hpin:∀ξ,‖phase ξ‖=1:=by intro ξ;unfold phase;rw [Complex.norm_exp];simp
  apply tendsto_integral_of_dominated_convergence (fun ξ=>‖actualBandRep U a b ξ‖)
  · intro n
    exact hphase.measurable.aestronglyMeasurable.smul (boundedBandRep U a b n).meas.aestronglyMeasurable
  · exact (actualBandRep_integrable U a b).norm
  · intro n
    filter_upwards with ξ
    rw [norm_smul,hpin,one_mul]
    exact boundedBandRep_norm n ξ
  · filter_upwards with ξ
    exact tendsto_const_nhds.congr' ((boundedBandRep_eventual U a b ξ).mono (fun n hn=>by
      change boundedBandRep U a b n ξ=actualBandRep U a b ξ at hn
      change _=phase ξ • boundedBandRep U a b n ξ
      rw [hn]))
lemma actualBandRep_inverse_ae {U:ActualL2}{a b:ℝ}
    (hs:∀ᵐ ξ∂ (volume:Measure E),ξ∉radialBand a b→FT U ξ=0):
    (𝓕⁻ (actualBandRep U a b))=ᵐ[volume] U:=by
  have he:=actualBandRep_ae hs
  have h2:MemLp (actualBandRep U a b) 2 volume:=(Lp.memLp (FT U)).ae_eq he.symm
  have H:=R493.fupInverse_ae (actualBandRep_integrable U a b) h2
  have hLp:h2.toLp (actualBandRep U a b)=FT U:=by
    apply Lp.ext
    exact h2.coeFn_toLp.trans he
  rw [hLp,show (R493.actualFourierL2 2).symm (FT U)=U from FT.symm_apply_apply U] at H
  exact H

lemma boundedBandRep_energy_le {U:ActualL2}{a b:ℝ}
    (hs:∀ᵐ ξ∂ (volume:Measure E),ξ∉radialBand a b→FT U ξ=0)(n:ℕ):
    energy volume (boundedBandRep U a b n).inverse≤energy volume U:=by
  rw [spectrum_energy,←show energy volume (FT U)=energy volume U from by rw [energy_l2,energy_l2,FT.norm_map],
    ←energy_congr (actualBandRep_ae hs)]
  unfold energy
  exact lintegral_mono (fun ξ=>ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (boundedBandRep_norm n ξ) 2))

/-- Literal original Proposition 3.1 for all actual L² data, with no
boundedness or regularity assumed of its Fourier representative. -/
theorem manuscriptProp31 : ManuscriptProp31:=by
  refine ⟨sectorTotalConstant,sectorTotalConstant_pos,?_⟩
  intro j hj δ hδ hδ1 B hB hd U R hR hRw hs
  let b:=R+meshStep j
  let G:=actualBandRep U R b
  let C:=ENNReal.ofReal (sectorTotalConstant*(1+(j:ℝ))*Real.sqrt δ)
  have hSupport (n:ℕ):∀ξ,¬ (R≤‖ξ‖∧‖ξ‖≤b)→boundedBandRep U R b n ξ=0:=by
    intro ξ hξ
    apply boundedBandRep_support n
    intro h
    exact hξ ⟨h.1.le,h.2⟩
  have hBudget (n:ℕ):(∫⁻x in B,ENNReal.ofReal (‖ (boundedBandRep U R b n).inverse x‖^2))≤C*energy volume U:=by
    refine (sparse_spectrum_bound j R hR hRw hδ.le hδ1 B hB hd
      (boundedBandRep U R b n) (hSupport n)).trans ?_
    exact mul_le_mul_left' (boundedBandRep_energy_le hs n) _
  let f:ℕ→E→ℝ≥0∞:=fun n x=>ENNReal.ofReal (‖ (boundedBandRep U R b n).inverse x‖^2)
  have hlim:∀ᵐ x ∂ (volume.restrict B),Tendsto (fun n=>f n x) atTop (𝓝 (ENNReal.ofReal (‖U x‖^2))) :=by
    filter_upwards [ae_restrict_of_ae (actualBandRep_inverse_ae hs)] with x hx
    have H:=boundedBandRep_inverse_tendsto U R b x
    rw [hx] at H
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (H.norm.pow 2)
  have hFatou:=lintegral_liminf_le (μ:=volume.restrict B) (f:=f)
    (fun n=>((boundedBandRep U R b n).inverse_continuous.norm.pow 2).measurable.ennreal_ofReal)
  have hc:(∫⁻x in B,ENNReal.ofReal (‖U x‖^2))=
      ∫⁻x in B,liminf (fun n=>f n x) atTop:=lintegral_congr_ae (hlim.mono (fun _ h=>h.liminf_eq.symm))
  rw [hc]
  refine hFatou.trans ?_
  rw [liminf_eq_iSup_iInf_of_nat]
  apply iSup_le
  intro n
  exact iInf_le_of_le n (iInf_le_of_le (le_refl n) (hBudget n))

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.neighborValue_start
#print axioms PlanarFourier.neighborValue_step
#print axioms PlanarFourier.neighbor_telescoping
#print axioms PlanarFourier.pairAbsolute_measurable
#print axioms PlanarFourier.pairAbsolute_integral
#print axioms PlanarFourier.pairAbs_controls
#print axioms PlanarFourier.sectorTotalConstant_pos
#print axioms PlanarFourier.separated_scale_budget
#print axioms PlanarFourier.deepest_scale_budget
#print axioms PlanarFourier.sparse_spectrum_bound
#print axioms PlanarFourier.actualBandRep_measurable
#print axioms PlanarFourier.actualBandRep_ae
#print axioms PlanarFourier.actualBandRep_integrable
#print axioms PlanarFourier.actualBandRep_support
#print axioms PlanarFourier.boundedBandRep_norm
#print axioms PlanarFourier.boundedBandRep_support
#print axioms PlanarFourier.boundedBandRep_eventual
#print axioms PlanarFourier.boundedBandRep_inverse_tendsto
#print axioms PlanarFourier.actualBandRep_inverse_ae
#print axioms PlanarFourier.boundedBandRep_energy_le
#print axioms PlanarFourier.manuscriptProp31
