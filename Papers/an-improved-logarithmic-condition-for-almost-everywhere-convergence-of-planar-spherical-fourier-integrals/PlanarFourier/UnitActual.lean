import PlanarFourier.RadialBandIdentity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

/- Canonical consolidated source component: PlanarFourier.RadialUnitBound -/

namespace PlanarFourier
open MeasureTheory Filter Set Complex Metric Function
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
open Filter
open Function
noncomputable section

abbrev UnitRat:= {q:ℚ // 0≤q∧q≤1}

def unitRadialEnergy (g:ℝ×ℝ → ℂ)(n:ℕ)(y t:ℝ):ℝ≥0∞:=
  ⨆ q:UnitRat,ENNReal.ofReal (‖bandPair g (n+1) ((n+1)+(q.1:ℝ)) y t‖^2)

lemma bandPair_measurable {g:ℝ×ℝ → ℂ}(hg:Measurable g)(a b:ℝ):
    Measurable (fun z:ℝ×ℝ=>bandPair g a b z.1 z.2):=by
  have H:Measurable (fun z:(ℝ×ℝ)× (ℝ×ℝ)=>
      (pairBand a b).indicator
        (fun ξ=>cis2pi (z.1.1*ξ.1+z.1.2*ξ.2)*g ξ) z.2):=by
    change Measurable ((Prod.snd ⁻¹' pairBand a b).indicator
      (fun z:(ℝ×ℝ)× (ℝ×ℝ)=>cis2pi (z.1.1*z.2.1+z.1.2*z.2.2)*g z.2))
    exact ((show Measurable (fun z:(ℝ×ℝ)× (ℝ×ℝ)=>cis2pi (z.1.1*z.2.1+z.1.2*z.2.2)) from by unfold cis2pi;fun_prop).mul
      (hg.comp measurable_snd)).indicator (measurable_snd (pairBand_measurable a b))
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure (ℝ×ℝ)))).measurable

lemma unitRadialEnergy_measurable {g:ℝ×ℝ → ℂ}(hg:Measurable g)(n:ℕ):
    Measurable (fun z:ℝ×ℝ=>unitRadialEnergy g n z.1 z.2):=
  Measurable.iSup (fun q=>((bandPair_measurable hg _ _).norm.pow_const 2).ennreal_ofReal)

lemma unitInterval_CS (h:ℝ → ℂ)(h2:MemLp h 2 volume)
    {a b:ℝ}(hab:a≤b)(hb:b≤a+1):
    ENNReal.ofReal (‖∫ r in Ioc a b,h r‖^2) ≤
      ∫⁻r in Ioc a (a+1),ENNReal.ofReal (‖h r‖^2):=by
  let μ:= (volume:Measure ℝ).restrict (Ioc a b)
  haveI:IsFiniteMeasure μ:=⟨by dsimp [μ];rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc];exact ENNReal.ofReal_lt_top⟩
  have hm:MemLp h 2 μ:=h2.mono_measure Measure.restrict_le_self
  have hC:MemLp (fun _:ℝ=>(1:ℂ)) 2 μ:=memLp_const 1
  have hCS:=integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (E:=ℂ)
    (show Real.HolderConjugate 2 2 by norm_num [Real.holderConjugate_iff])
    (by simpa using hm) (by simpa using hC)
  have hM: μ univ=ENNReal.ofReal (b-a):=by
    simp [μ,Real.volume_Ioc]
  have hCS':(∫ r,‖h r‖ ∂μ)≤Real.sqrt (∫ r,‖h r‖^2 ∂μ)*Real.sqrt (b-a):=by
    simpa [Real.sqrt_eq_rpow,Real.rpow_two,norm_one,one_mul,mul_one,integral_const,hM,
      measureReal_def,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using hCS
  have hB:Real.sqrt (b-a)≤1:=by
    simpa using Real.sqrt_le_sqrt (by linarith : b-a≤1)
  have hI:0≤∫ r,‖h r‖^2∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have H:= (norm_integral_le_integral_norm (μ:=μ) h).trans (hCS'.trans
    (mul_le_of_le_one_right (Real.sqrt_nonneg _) hB))
  have H2: ‖∫ r,h r ∂μ‖^2≤∫ r,‖h r‖^2∂μ:=by
    nlinarith [Real.sq_sqrt hI,norm_nonneg (∫ r,h r ∂μ)]
  apply (ENNReal.ofReal_le_ofReal H2).trans
  rw [ofReal_integral_eq_lintegral_ofReal ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm)
    (Eventually.of_forall fun _=>sq_nonneg _)]
  exact lintegral_mono_set (Ioc_subset_Ioc_right hb)

lemma unitIntervals_disjoint : Pairwise (Disjoint on fun n:ℕ=>Ioc ((n:ℝ)+1) ((n:ℝ)+2)):=by
  intro n m h
  apply Set.disjoint_left.mpr
  intro x hn hm
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have H:((n:ℝ)+2)≤ (m:ℝ)+1:=by exact_mod_cast (by omega : n+2 ≤ m+1)
    exact (not_lt_of_ge (hn.2.trans H)) hm.1
  · have H:((m:ℝ)+2)≤ (n:ℝ)+1:=by exact_mod_cast (by omega : m+2 ≤ n+1)
    exact (not_lt_of_ge (hm.2.trans H)) hn.1

/-- Actual positive-cone unit-interval budget, after the radial Jacobian
and the transverse Plancherel. Holds for each t, with only the integral
in y taken. -/
theorem radialUnit_line_bound {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hc:∀ z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume)(t:ℝ):
    (∫⁻y,∑'n,unitRadialEnergy g n y t)≤
      ENNReal.ofReal (Real.sqrt 2)*energy volume g:=by
  have hSlice:=radialSlice_measurable hg t
  have hS:=radialSlice_energy hg hc h2 t
  have hK:(∫⁻ y,∫⁻r,ENNReal.ofReal (‖radialSlice g t r y‖^2))≤
      ENNReal.ofReal (Real.sqrt 2)*energy volume g:=by
    rw [←lintegral_prod_symm _ (hSlice.norm.pow_const 2).ennreal_ofReal.aemeasurable]
    exact hS
  have hFin:(∫⁻ y,∫⁻r,ENNReal.ofReal (‖radialSlice g t r y‖^2))≠∞:=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (energy_ne_top_of_mem2 h2)) hK
  have hAE:∀ᵐ y ∂ (volume:Measure ℝ), MemLp (fun r=>radialSlice g t r y) 2 volume:=by
    filter_upwards [ae_lt_top' ((hSlice.norm.pow_const 2).ennreal_ofReal.lintegral_prod_left').aemeasurable hFin] with y hy
    exact memLp2_of_energy (hSlice.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hy.ne
  have hDom:∀ᵐ y∂ (volume:Measure ℝ), (∑'n,unitRadialEnergy g n y t) ≤ ∫⁻r,ENNReal.ofReal (‖radialSlice g t r y‖^2):=by
    filter_upwards [hAE] with y hy
    have hEach (n:ℕ):unitRadialEnergy g n y t≤
        ∫⁻r in Ioc ((n:ℝ)+1) ((n:ℝ)+2),ENNReal.ofReal (‖radialSlice g t r y‖^2):=by
      apply iSup_le
      intro q
      have hq0:0≤ (q.1:ℝ):=by exact_mod_cast q.2.1
      have hq1:(q.1:ℝ)≤1:=by exact_mod_cast q.2.2
      rw [bandPair_radialSlice hg hc h2 (by positivity) (by linarith)]
      convert unitInterval_CS (fun r=>radialSlice g t r y) hy
        (a:=(n:ℝ)+1) (b:=(n:ℝ)+1+(q.1:ℝ)) (by linarith) (by linarith) using 2 <;> ring
    apply (ENNReal.tsum_le_tsum hEach).trans
    rw [←lintegral_iUnion (fun _=>measurableSet_Ioc) unitIntervals_disjoint]
    calc
      _≤∫⁻r in (Set.univ:Set ℝ),ENNReal.ofReal (‖radialSlice g t r y‖^2):=lintegral_mono_set (subset_univ _)
      _=_:=by rw [Measure.restrict_univ]
  exact (lintegral_mono_ae hDom).trans hK

/-- Rectangular strip budget. Since every Euclidean ball of radius T is
inside this strip, this yields the requisite positive-cone ball bound. -/
theorem radialUnit_strip_bound {g:ℝ×ℝ → ℂ}(hg:Measurable g)
    (hc:∀ z ∉ positiveCone,g z=0)(h2:MemLp g 2 volume){T:ℝ}(hT:0<T):
    (∑'n,∫⁻z in Set.univ ×ˢ Icc (-T) T,unitRadialEnergy g n z.1 z.2)
    ≤ENNReal.ofReal (2*Real.sqrt 2*T)*energy volume g:=by
  let μ:Measure (ℝ×ℝ):=volume.restrict (Set.univ ×ˢ Icc (-T) T)
  rw [←lintegral_tsum (fun n=>((unitRadialEnergy_measurable hg n).aemeasurable : AEMeasurable _ μ))]
  have hμ: μ=(volume:Measure ℝ).prod (volume.restrict (Icc (-T) T)):=by
    unfold μ
    rw [Measure.volume_eq_prod ℝ ℝ,←Measure.prod_restrict,Measure.restrict_univ]
  change (∫⁻z,∑'n,unitRadialEnergy g n z.1 z.2∂μ)≤_
  rw [hμ,lintegral_prod_symm _ (Measurable.ennreal_tsum fun n=>unitRadialEnergy_measurable hg n).aemeasurable]
  apply (lintegral_mono (fun t=>radialUnit_line_bound hg hc h2 t)).trans_eq
  rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc]
  calc
    _=ENNReal.ofReal (Real.sqrt 2*(T- -T))*energy volume g:=by
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      ac_rfl
    _=_:=by congr 2 <;> ring

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.FourCones -/

namespace PlanarFourier
open MeasureTheory Set Filter Complex Metric Function
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
open Filter
noncomputable section

abbrev Pair:=ℝ×ℝ

def flipSecond : Pair ≃ᵐ Pair where
  toFun:=fun z=>(z.1,-z.2)
  invFun:=fun z=>(z.1,-z.2)
  left_inv:=fun z=>by simp
  right_inv:=fun z=>by simp
  measurable_toFun:=measurable_fst.prodMk measurable_snd.neg
  measurable_invFun:=measurable_fst.prodMk measurable_snd.neg

lemma flipSecond_preserving :MeasurePreserving flipSecond (volume:Measure Pair) volume:=by
  exact (MeasurePreserving.id (volume:Measure ℝ)).prod (Measure.measurePreserving_neg (volume:Measure ℝ))

/-- Coordinate interchange and sign changes, preserving both physical and
frequency Lebesgue measures without a determinant factor. -/
def coneChart (i:Fin 4):Pair ≃ᵐ Pair:=
  if i=0 then MeasurableEquiv.refl Pair
  else if i=1 then flipSecond
  else if i=2 then MeasurableEquiv.prodComm
  else MeasurableEquiv.prodComm.trans flipSecond

lemma coneChart_preserving (i:Fin 4):MeasurePreserving (coneChart i) (volume:Measure Pair) volume:=by
  fin_cases i
  · simpa [coneChart] using (MeasurePreserving.id (volume:Measure Pair))
  · simpa [coneChart] using flipSecond_preserving
  · simpa [coneChart] using (Measure.measurePreserving_swap (μ:=(volume:Measure ℝ)) (ν:=volume))
  · simpa [coneChart] using flipSecond_preserving.comp (Measure.measurePreserving_swap (μ:=(volume:Measure ℝ)) (ν:=volume))

lemma coneChart_radius (i:Fin 4)(z:Pair):pairRadius (coneChart i z)=pairRadius z:=by
  fin_cases i <;> simp [coneChart,flipSecond,pairRadius,MeasurableEquiv.prodComm] <;> ring_nf

lemma coneChart_dot (i:Fin 4)(z x:Pair):
    (coneChart i z).1*(coneChart i x).1+(coneChart i z).2*(coneChart i x).2=
      z.1*x.1+z.2*x.2:=by
  fin_cases i <;> simp [coneChart,flipSecond,MeasurableEquiv.prodComm] <;> ring

/-- Assign the two diagonal tie boundaries to vertical cones. Origin is
irrelevant for all the bands with lower radius at least one and is
excluded from every spectral component. -/
def coneTag (z:Pair):Fin 4:=
  if |z.1|≤|z.2| then if 0≤z.2 then 0 else 1
  else if 0≤z.1 then 2 else 3

lemma coneTag_measurable :Measurable coneTag:=by
  unfold coneTag
  apply Measurable.ite (isClosed_le (_root_.continuous_abs.comp continuous_fst) (_root_.continuous_abs.comp continuous_snd)).measurableSet
  · exact Measurable.ite (isClosed_le continuous_const continuous_snd).measurableSet measurable_const measurable_const
  · exact Measurable.ite (isClosed_le continuous_const continuous_fst).measurableSet measurable_const measurable_const

lemma coneChart_own_positive {z:Pair}(h:0<pairRadius z):
    coneChart (coneTag z) z∈positiveCone:=by
  by_cases hv:|z.1|≤|z.2|
  · by_cases hs:0≤z.2
    · have hpos:0<z.2:=by
        by_contra hn
        have h0:z.2=0:=by linarith
        have h1:z.1=0:=by simpa [h0,abs_nonpos_iff] using hv
        simp [pairRadius,h0,h1] at h
      have htag:coneTag z=0:=by simp only [coneTag,if_pos hv,if_pos hs]
      rw [htag]
      change z∈positiveCone
      exact ⟨hpos,by simpa only [abs_of_nonneg hs] using hv⟩
    · have hlt:z.2<0:=lt_of_not_ge hs
      have htag:coneTag z=1:=by simp only [coneTag,if_pos hv,if_neg hs]
      rw [htag]
      change (z.1,-z.2)∈positiveCone
      exact ⟨neg_pos.mpr hlt,by simpa only [abs_of_neg hlt] using hv⟩
  · have hd:|z.2| < |z.1|:=lt_of_not_ge hv
    by_cases hs:0≤z.1
    · rw [abs_of_nonneg hs] at hd
      have htag:coneTag z=2:=by simp only [coneTag,if_neg hv,if_pos hs]
      rw [htag]
      change (z.2,z.1)∈positiveCone
      exact ⟨(abs_nonneg _).trans_lt hd,hd.le⟩
    · have hlt:z.1<0:=lt_of_not_ge hs
      rw [abs_of_neg hlt] at hd
      have htag:coneTag z=3:=by simp only [coneTag,if_neg hv,if_neg hs]
      rw [htag]
      change (z.2,-z.1)∈positiveCone
      exact ⟨neg_pos.mpr hlt,hd.le⟩

def conePart (g:Pair → ℂ)(i:Fin 4)(z:Pair):ℂ:=
  if coneTag z=i∧0<pairRadius z then g z else 0

def coneInput (g:Pair → ℂ)(i:Fin 4)(z:Pair):ℂ:=
  conePart g i ((coneChart i).symm z)

lemma conePart_measurable {g:Pair → ℂ}(hg:Measurable g)(i:Fin 4):Measurable (conePart g i):=by
  apply Measurable.ite
  · exact ((coneTag_measurable (measurableSet_singleton i)).inter (isOpen_lt continuous_const (show Continuous pairRadius by unfold pairRadius;fun_prop)).measurableSet)
  · exact hg
  · exact measurable_const

lemma coneInput_measurable {g:Pair → ℂ}(hg:Measurable g)(i:Fin 4):Measurable (coneInput g i):=
  (conePart_measurable hg i).comp (coneChart i).symm.measurable

lemma coneInput_support (g:Pair → ℂ)(i:Fin 4):∀z ∉ positiveCone,coneInput g i z=0:=by
  intro z hz
  unfold coneInput conePart
  rw [if_neg]
  intro h
  have hh:=coneChart_own_positive h.2
  rw [h.1,MeasurableEquiv.apply_symm_apply] at hh
  exact hz hh

lemma conePart_mem2 {g:Pair → ℂ}(hg:Measurable g)(h2:MemLp g 2 volume)(i:Fin 4):
    MemLp (conePart g i) 2 volume:=by
  apply h2.norm.mono' (conePart_measurable hg i).aestronglyMeasurable
  exact Eventually.of_forall fun z=>by unfold conePart;split <;> simp

lemma coneInput_mem2 {g:Pair → ℂ}(hg:Measurable g)(h2:MemLp g 2 volume)(i:Fin 4):
    MemLp (coneInput g i) 2 volume:=
  (conePart_mem2 hg h2 i).comp_measurePreserving (coneChart_preserving i).symm

lemma conePart_sum (g:Pair → ℂ)(z:Pair)(hz:0<pairRadius z):
    (∑ i:Fin 4,conePart g i z)=g z:=by
  simp [conePart,hz,Finset.sum_ite_eq',Finset.mem_univ]

lemma conePart_square_sum (g:Pair → ℂ)(z:Pair):
    (∑ i:Fin 4,ENNReal.ofReal (‖conePart g i z‖^2))≤ENNReal.ofReal (‖g z‖^2):=by
  by_cases hz:0<pairRadius z
  · have he(i:Fin 4):ENNReal.ofReal (‖conePart g i z‖^2)=
        (if coneTag z=i then ENNReal.ofReal (‖g z‖^2) else 0):=by
      unfold conePart
      by_cases hi:coneTag z=i <;> simp [hi,hz]
    simp_rw [he]
    simp [Finset.sum_ite_eq',Finset.mem_univ]
  · simp [conePart,hz]

theorem coneInput_energy_sum {g:Pair → ℂ}(hg:Measurable g):
    (∑ i:Fin 4,energy volume (coneInput g i))≤energy volume g:=by
  have H (i:Fin 4):energy volume (coneInput g i)=energy volume (conePart g i):=by
    unfold energy coneInput
    exact (coneChart_preserving i).symm.lintegral_comp_emb (coneChart i).symm.measurableEmbedding
      (fun z=>ENNReal.ofReal (‖conePart g i z‖^2))
  simp_rw [H,energy]
  rw [←lintegral_finset_sum _ (fun i _=>(conePart_measurable hg i).norm.pow_const 2 |>.ennreal_ofReal)]
  exact lintegral_mono (conePart_square_sum g)

lemma bandPair_cone_change (g:Pair → ℂ)(i:Fin 4)(a b:ℝ)(x:Pair):
    bandPair (conePart g i) a b x.1 x.2=
      bandPair (coneInput g i) a b (coneChart i x).1 (coneChart i x).2:=by
  unfold bandPair
  rw [← (coneChart_preserving i).integral_comp' (fun z:Pair=>(pairBand a b).indicator
    (fun ξ=>cis2pi ((coneChart i x).1*ξ.1+(coneChart i x).2*ξ.2)*coneInput g i ξ) z)]
  apply integral_congr_ae
  filter_upwards with z
  have hz:coneChart i z∈pairBand a b↔z∈pairBand a b:=by
    simp [pairBand,coneChart_radius]
  by_cases h:z∈pairBand a b
  · rw [indicator_of_mem h,indicator_of_mem (hz.mpr h)]
    simp only [coneInput,MeasurableEquiv.symm_apply_apply]
    have H: (coneChart i x).1*(coneChart i z).1+(coneChart i x).2*(coneChart i z).2=x.1*z.1+x.2*z.2:=
      coneChart_dot i x z
    rw [H]
  · simp [h,hz]

theorem bandPair_four_cones {g:Pair → ℂ}(hg:Measurable g)(h2:MemLp g 2 volume)
    {a b:ℝ}(ha:0≤a)(hab:a≤b)(x:Pair):
    bandPair g a b x.1 x.2=
      ∑i:Fin 4,bandPair (coneInput g i) a b (coneChart i x).1 (coneChart i x).2:=by
  simp_rw [←bandPair_cone_change]
  unfold bandPair
  rw [←integral_finset_sum _ (fun i _=>bandPair_integrable (conePart_mem2 hg h2 i) (ha.trans hab))]
  congr 1
  funext z
  by_cases hz:z∈pairBand a b
  · simp [hz,←Finset.mul_sum,conePart_sum g z (ha.trans_lt hz.1)]
  · simp [hz]

lemma norm_sum_four_sq (v:Fin 4 → ℂ):
    ‖∑i,v i‖^2≤4*∑i,‖v i‖^2:=by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin 4)) (fun _=>1:Fin 4 → ℝ) (fun i=>‖v i‖))

lemma unitRadialEnergy_four {g:Pair → ℂ}(hg:Measurable g)(h2:MemLp g 2 volume)(n:ℕ)(x:Pair):
    unitRadialEnergy g n x.1 x.2≤4*∑ i:Fin 4,
      unitRadialEnergy (coneInput g i) n (coneChart i x).1 (coneChart i x).2:=by
  apply iSup_le
  intro q
  have hq:0≤ (q.1:ℝ):=by exact_mod_cast q.2.1
  rw [bandPair_four_cones hg h2 (by positivity) (by linarith) x]
  apply (ENNReal.ofReal_le_ofReal (norm_sum_four_sq _)).trans
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_sum_of_nonneg (fun _ _=>sq_nonneg _)]
  have h4:(4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ):=by norm_num
  rw [←h4]
  apply mul_le_mul_left'
  apply Finset.sum_le_sum
  intro i hi
  exact le_iSup (fun r:UnitRat=>ENNReal.ofReal (‖bandPair (coneInput g i) (n+1) ((n+1)+(r.1:ℝ)) (coneChart i x).1 (coneChart i x).2‖^2)) q

end
end PlanarFourier

/- Canonical consolidated source component: PlanarFourier.UnitActual -/

namespace PlanarFourier
open R210.Actual MeasureTheory Set Filter Complex Metric Function
open scoped ENNReal FourierTransform Classical RealInnerProductSpace Topology BigOperators
noncomputable section

def pairBall (T:ℝ):Set Pair:={x|pairRadius x≤T}

lemma pairBall_measurable (T:ℝ):MeasurableSet (pairBall T):=
  (isClosed_le (show Continuous pairRadius by unfold pairRadius;fun_prop) continuous_const).measurableSet

lemma pairBall_in_strip (i:Fin 4){T:ℝ}{x:Pair}(hx:x∈pairBall T):
    coneChart i x∈Set.univ ×ˢ Icc (-T) T:=by
  have H:‖planeChart.symm (coneChart i x)‖≤T:=by
    rw [←pairRadius_eq_norm,coneChart_radius];exact hx
  refine ⟨mem_univ _,abs_le.mp ?_⟩
  simpa using (plane_coord_le_norm (planeChart.symm (coneChart i x)) 1).trans H

lemma cone_unit_ball_le_strip {g:Pair → ℂ}(i:Fin 4)(T:ℝ)(n:ℕ):
    (∫⁻x in pairBall T,unitRadialEnergy (coneInput g i) n (coneChart i x).1 (coneChart i x).2)
      ≤ ∫⁻x in Set.univ ×ˢ Icc (-T) T,unitRadialEnergy (coneInput g i) n x.1 x.2:=by
  let S:Set Pair:=Set.univ ×ˢ Icc (-T) T
  have hS:MeasurableSet S:=MeasurableSet.univ.prod measurableSet_Icc
  have hsub:pairBall T⊆coneChart i ⁻¹' S:=fun x hx=>pairBall_in_strip i hx
  apply (lintegral_mono_set hsub).trans_eq
  rw [←lintegral_indicator (hS.preimage (coneChart i).measurable),←lintegral_indicator hS]
  have H:=(coneChart_preserving i).lintegral_comp_emb (coneChart i).measurableEmbedding
    (S.indicator (fun z=>unitRadialEnergy (coneInput g i) n z.1 z.2))
  convert H using 2

theorem unitRadialEnergy_ball {g:Pair → ℂ}(hg:Measurable g)(h2:MemLp g 2 volume)
    {T:ℝ}(hT:0<T):
    (∑'n,∫⁻x in pairBall T,unitRadialEnergy g n x.1 x.2)
      ≤ ENNReal.ofReal (8*Real.sqrt 2*T)*energy volume g:=by
  have hc (n:ℕ): (∫⁻x in pairBall T,unitRadialEnergy g n x.1 x.2)≤
      4*∑i:Fin 4,∫⁻x in Set.univ ×ˢ Icc (-T) T,unitRadialEnergy (coneInput g i) n x.1 x.2:=by
    apply (lintegral_mono (unitRadialEnergy_four hg h2 n)).trans
    have hm(i:Fin 4):Measurable (fun z:Pair=>unitRadialEnergy (coneInput g i) n (coneChart i z).1 (coneChart i z).2):=
      (unitRadialEnergy_measurable (coneInput_measurable hg i) n).comp (coneChart i).measurable
    rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finset_sum _ (fun i _=>hm i)]
    exact mul_le_mul_left' (Finset.sum_le_sum (fun i _=>cone_unit_ball_le_strip i T n)) _
  apply (ENNReal.tsum_le_tsum hc).trans
  rw [ENNReal.tsum_mul_left]
  simp_rw [←tsum_fintype]
  rw [ENNReal.tsum_comm]
  simp_rw [tsum_fintype]
  have H (i:Fin 4): (∑'n,∫⁻x in Set.univ ×ˢ Icc (-T) T,unitRadialEnergy (coneInput g i) n x.1 x.2)
      ≤ ENNReal.ofReal (2*Real.sqrt 2*T)*energy volume (coneInput g i):=
    radialUnit_strip_bound (coneInput_measurable hg i) (coneInput_support g i) (coneInput_mem2 hg h2 i) hT
  apply (mul_le_mul_left' (Finset.sum_le_sum (fun i _=>H i)) _).trans
  rw [←Finset.mul_sum,←mul_assoc]
  have hEq:(4:ℝ≥0∞)*ENNReal.ofReal (2*Real.sqrt 2*T)=ENNReal.ofReal (8*Real.sqrt 2*T):=by
    have h4:(4:ℝ≥0∞)=ENNReal.ofReal (4:ℝ):=by norm_num
    rw [h4,←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
    congr 1
    ring
  rw [hEq]
  exact mul_le_mul_left' (coneInput_energy_sum hg) _

/-- A genuine measurable frequency representative in product
coordinates; changing the representative does not change any integral. -/
def fourierPair (f:ActualL2):Pair → ℂ:=
  ((Lp.aestronglyMeasurable (FT f)).mk (FT f))∘planeChart.symm

lemma fourierPair_measurable (f:ActualL2):Measurable (fourierPair f):=
  (Lp.aestronglyMeasurable (FT f)).stronglyMeasurable_mk.measurable.comp planeChart.symm.measurable

lemma fourierPair_ae (f:ActualL2):(fun x:E=>fourierPair f (planeChart x))=ᵐ[volume] FT f:=by
  simp only [fourierPair,Function.comp_apply,MeasurableEquiv.symm_apply_apply]
  exact (Lp.aestronglyMeasurable (FT f)).ae_eq_mk.symm

lemma fourierPair_mem2 (f:ActualL2):MemLp (fourierPair f) 2 volume:=by
  exact ((Lp.memLp (FT f)).ae_eq (Lp.aestronglyMeasurable (FT f)).ae_eq_mk).comp_measurePreserving planeChart_preserving.symm

lemma fourierPair_energy (f:ActualL2):energy volume (fourierPair f)=ENNReal.ofReal (‖f‖^2):=by
  calc
    energy volume (fourierPair f)=energy volume (fun x:E=>fourierPair f (planeChart x)):=by
      unfold energy
      exact (planeChart_preserving.lintegral_comp_emb planeChart.measurableEmbedding
        (fun z=>ENNReal.ofReal (‖fourierPair f z‖^2))).symm
    _=energy volume (FT f):=energy_congr (fourierPair_ae f)
    _=_:=by rw [energy_l2,FT.norm_map]

lemma bandPair_actual (f:ActualL2){a b:ℝ}(hab:a≤b)(x:E):
    bandPair (fourierPair f) a b (planeChart x).1 (planeChart x).2=S f b x-S f a x:=by
  rw [S_sub_eq_bandInv f hab,bandInv_eq_inverse,Real.fourierIntegralInv_eq']
  unfold bandPair
  rw [←planeChart_preserving.integral_comp']
  apply integral_congr_ae
  filter_upwards [fourierPair_ae f] with ξ hξ
  have hRad:pairRadius (planeChart ξ)=‖ξ‖:=by rw [pairRadius_eq_norm,MeasurableEquiv.symm_apply_apply]
  have hdot: (planeChart x).1*(planeChart ξ).1+(planeChart x).2*(planeChart ξ).2=inner ℝ ξ x:=by
    have H:=plane_inner_pair (planeChart ξ) (planeChart x)
    rw [MeasurableEquiv.symm_apply_apply,MeasurableEquiv.symm_apply_apply] at H
    linarith
  rw [bandSymbol_at]
  by_cases h:a<‖ξ‖∧‖ξ‖≤b
  · have H:planeChart ξ∈pairBand a b:=by simpa [pairBand,hRad] using h
    rw [indicator_of_mem H]
    simp only [if_pos h,one_mul,smul_eq_mul]
    rw [hdot,hξ]
    rfl
  · have H:planeChart ξ ∉ pairBand a b:=by simpa [pairBand,hRad] using h
    simp [H,h]

def actualUnitEnergy (f:ActualL2)(n:ℕ)(x:E):ℝ≥0∞:=
  ⨆ q:UnitRat,ENNReal.ofReal (‖S f ((n:ℝ)+1+(q.1:ℝ)) x-S f ((n:ℝ)+1) x‖^2)

lemma actualUnitEnergy_measurable (f:ActualL2)(n:ℕ):Measurable (actualUnitEnergy f n):=
  Measurable.iSup (fun q=>((S_continuous f _).sub (S_continuous f _)).measurable.norm.pow_const 2 |>.ennreal_ofReal)

lemma actualUnitEnergy_eq_pair (f:ActualL2)(n:ℕ)(x:E):
    actualUnitEnergy f n x=unitRadialEnergy (fourierPair f) n (planeChart x).1 (planeChart x).2:=by
  unfold actualUnitEnergy unitRadialEnergy
  congr 1
  funext q
  have hq:0≤ (q.1:ℝ):=by exact_mod_cast q.2.1
  rw [bandPair_actual f (by linarith) x]

/-- Countable rational supremum captures every point of the true closed unit
interval for any continuous ENNReal-valued function. -/
lemma continuous_le_unitRat_iSup (F:ℝ→ℝ≥0∞)(hF:Continuous F)(u:ℝ)
    (hu:0≤u)(hu':u≤1):F u≤⨆q:UnitRat,F (q.1:ℝ):=by
  by_cases h0:u=0
  · rw [h0]
    have hzero:=le_iSup (fun q:UnitRat=>F (q.1:ℝ)) (⟨0,by norm_num,by norm_num⟩:UnitRat)
    simpa only [Rat.cast_zero] using hzero
  have hupos:0<u:=lt_of_le_of_ne hu (Ne.symm h0)
  obtain ⟨q,_hqmono,hq,ht⟩:=Real.exists_seq_rat_strictMono_tendsto u
  have hlim:Tendsto (fun k:ℕ=>F (q k:ℝ)) atTop (𝓝 (F u)):=
    hF.continuousAt.tendsto.comp ht
  apply le_of_tendsto hlim
  have hposEv:∀ᶠ k:ℕ in atTop,0<(q k:ℝ):=ht.eventually (eventually_gt_nhds hupos)
  filter_upwards [hposEv] with k hk
  have hk':(q k:ℝ)<u:=hq k
  have hRat:0≤q k∧q k≤1:=⟨by exact_mod_cast hk.le,by exact_mod_cast hk'.le.trans hu'⟩
  exact le_iSup (fun q:UnitRat=>F (q.1:ℝ)) ⟨q k,hRat⟩

/-- The genuine unit-radius path used for the rational-density transfer. -/
def unitRadiusPath (f:ActualL2)(n:ℕ)(x:E)(v:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (‖S f ((n:ℝ)+1+v) x-S f ((n:ℝ)+1) x‖^2)

/-- Abstract continuous two-variable restriction; separating it from the
large actual Fourier integral avoids dependent elaboration of its formula. -/
lemma continuous_shifted_slice_energy {X : Type*} [TopologicalSpace X]
    (G : ℝ × X → ℂ) (hG : Continuous G) (a : ℝ) (x : X) :
    Continuous (fun v : ℝ => ENNReal.ofReal (‖G (a+v,x)-G (a,x)‖^2)) := by
  have ha : Continuous (fun v : ℝ => a+v) := continuous_const.add continuous_id
  have hb : Continuous (fun v : ℝ => (a+v,x)) := ha.prodMk continuous_const
  have hc : Continuous (fun v : ℝ => G (a+v,x)) := hG.comp hb
  exact ENNReal.continuous_ofReal.comp ((hc.sub continuous_const).norm.pow 2)

lemma unitRadiusPath_continuous (f:ActualL2)(n:ℕ)(x:E):
    Continuous (unitRadiusPath f n x):=by
  unfold unitRadiusPath
  exact continuous_shifted_slice_energy (fun z : ℝ × E => S f z.1 z.2)
    (S_jointContinuous f) ((n:ℝ)+1) x

lemma actualUnitEnergy_all_radii (f:ActualL2)(n:ℕ)(x:E){r:ℝ}
    (hr:((n:ℝ)+1)≤r)(hr':r≤((n:ℝ)+2)):
    ENNReal.ofReal (‖S f r x-S f ((n:ℝ)+1) x‖^2)≤actualUnitEnergy f n x:=by
  let u:=r-((n:ℝ)+1)
  have hu:0≤u:=by dsimp [u];linarith
  have hu':u≤1:=by dsimp [u];linarith
  calc
    _=unitRadiusPath f n x u:=by
      unfold unitRadiusPath u
      rw [show (n:ℝ)+1+(r-((n:ℝ)+1))=r by ring]
    _≤⨆q:UnitRat,unitRadiusPath f n x (q.1:ℝ):=
      continuous_le_unitRat_iSup (unitRadiusPath f n x) (unitRadiusPath_continuous f n x) u hu hu'
    _=actualUnitEnergy f n x:=rfl

/-- Literal all-real-radii version of the squared supremum in the
manuscript: the rational countable model is exactly equal pointwise. -/
theorem actualUnitEnergy_literal (f:ActualL2)(n:ℕ)(x:E):
    actualUnitEnergy f n x=
    ⨆ r:{r:ℝ // (n:ℝ)+1≤r∧r≤ (n:ℝ)+2},ENNReal.ofReal (‖S f r.1 x-S f ((n:ℝ)+1) x‖^2):=by
  apply le_antisymm
  · apply iSup_le
    intro q
    have h0:0≤ (q.1:ℝ):=by exact_mod_cast q.2.1
    have h1:(q.1:ℝ)≤1:=by exact_mod_cast q.2.2
    exact le_iSup (fun r:{r:ℝ // (n:ℝ)+1≤r∧r≤(n:ℝ)+2}=>ENNReal.ofReal (‖S f r.1 x-S f ((n:ℝ)+1) x‖^2)) ⟨ (n:ℝ)+1+(q.1:ℝ),by linarith,by linarith⟩
  · exact iSup_le (fun r=>actualUnitEnergy_all_radii f n x r.2.1 r.2.2)

theorem lemma52_unit_intervals (f:ActualL2){T:ℝ}(hT:0<T):
    (∑'n,∫⁻ x in closedBall (0:E) T,actualUnitEnergy f n x)
      ≤ENNReal.ofReal (8*Real.sqrt 2*T)*ENNReal.ofReal (‖f‖^2):=by
  have H (n:ℕ):
      (∫⁻x in closedBall (0:E) T,actualUnitEnergy f n x)
        =∫⁻z in pairBall T,unitRadialEnergy (fourierPair f) n z.1 z.2:=by
    simp_rw [actualUnitEnergy_eq_pair]
    rw [←lintegral_indicator measurableSet_closedBall,←lintegral_indicator (pairBall_measurable T)]
    convert planeChart_preserving.lintegral_comp_emb planeChart.measurableEmbedding
      ((pairBall T).indicator (fun z=>unitRadialEnergy (fourierPair f) n z.1 z.2)) using 2
    funext x
    have H:x∈closedBall (0:E) T↔planeChart x∈pairBall T:=by
      simp [pairBall,pairRadius_eq_norm,dist_zero_right]
    by_cases hx:x∈closedBall (0:E) T
    · simp [hx,H.mp hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem (fun hh=>hx (H.mpr hh))]
  simp_rw [H]
  rw [←fourierPair_energy]
  exact unitRadialEnergy_ball (fourierPair_measurable f) (fourierPair_mem2 f) hT

end
end PlanarFourier

/- Direct named kernel axiom audit, run in this canonical source build. -/
#print axioms PlanarFourier.bandPair_measurable
#print axioms PlanarFourier.unitRadialEnergy_measurable
#print axioms PlanarFourier.unitInterval_CS
#print axioms PlanarFourier.unitIntervals_disjoint
#print axioms PlanarFourier.radialUnit_line_bound
#print axioms PlanarFourier.radialUnit_strip_bound
#print axioms PlanarFourier.flipSecond_preserving
#print axioms PlanarFourier.coneChart_preserving
#print axioms PlanarFourier.coneChart_radius
#print axioms PlanarFourier.coneChart_dot
#print axioms PlanarFourier.coneTag_measurable
#print axioms PlanarFourier.coneChart_own_positive
#print axioms PlanarFourier.conePart_measurable
#print axioms PlanarFourier.coneInput_measurable
#print axioms PlanarFourier.coneInput_support
#print axioms PlanarFourier.conePart_mem2
#print axioms PlanarFourier.coneInput_mem2
#print axioms PlanarFourier.conePart_sum
#print axioms PlanarFourier.conePart_square_sum
#print axioms PlanarFourier.coneInput_energy_sum
#print axioms PlanarFourier.bandPair_cone_change
#print axioms PlanarFourier.bandPair_four_cones
#print axioms PlanarFourier.norm_sum_four_sq
#print axioms PlanarFourier.unitRadialEnergy_four
#print axioms PlanarFourier.pairBall_measurable
#print axioms PlanarFourier.pairBall_in_strip
#print axioms PlanarFourier.cone_unit_ball_le_strip
#print axioms PlanarFourier.unitRadialEnergy_ball
#print axioms PlanarFourier.fourierPair_measurable
#print axioms PlanarFourier.fourierPair_ae
#print axioms PlanarFourier.fourierPair_mem2
#print axioms PlanarFourier.fourierPair_energy
#print axioms PlanarFourier.bandPair_actual
#print axioms PlanarFourier.actualUnitEnergy_measurable
#print axioms PlanarFourier.actualUnitEnergy_eq_pair
#print axioms PlanarFourier.continuous_le_unitRat_iSup
#print axioms PlanarFourier.continuous_shifted_slice_energy
#print axioms PlanarFourier.unitRadiusPath_continuous
#print axioms PlanarFourier.actualUnitEnergy_all_radii
#print axioms PlanarFourier.actualUnitEnergy_literal
#print axioms PlanarFourier.lemma52_unit_intervals
