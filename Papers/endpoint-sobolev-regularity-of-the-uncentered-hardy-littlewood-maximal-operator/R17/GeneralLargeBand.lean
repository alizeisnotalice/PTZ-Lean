import R17.GeneralArbitraryBand
import R136.BVTranslationLimit
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]{B ρ δ:ℝ}
variable {I0:Type*}[Nonempty I0](F:I0→GeneralPair d B ρ δ)

lemma kernelAvg_BV_translation (k:GeneralDensity d B){g:X d→ℝ}(hg:Integrable g volume)
    (G:PolarGradient univ g)(c v:X d){r a:ℝ}(ha:0<a)(hr:a≤r):
    |kernelAvg k g (c+v) r-kernelAvg k g c r|≤
      (B/a^d)*‖v‖*(G.mass univ).toReal:=by
  let w:=fun y=>g (y+v)
  have hw:Integrable w volume:=((measurePreserving_add_right volume v).integrable_comp hg.1).mpr hg
  have he:kernelAvg k g (c+v) r=kernelAvg k w c r:=by
    unfold kernelAvg w
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    congr 1
    abel
  rw [he]
  have H:=bv_translation_lintegral hg.locallyIntegrable G v
  change (∫⁻ x,ENNReal.ofReal |w x-g x| ∂volume)≤ENNReal.ofReal ‖v‖*G.mass univ at H
  have hInt:Integrable (fun x=>|w x-g x|) volume:=(hw.sub hg).abs
  rw [←ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (norm_nonneg _)] at H
  have Hr:∫x,|w x-g x|≤‖v‖*(G.mass univ).toReal:=(ENNReal.ofReal_le_ofReal_iff (by positivity)).mp H
  have hB:0≤B:=(k.nonnegative 0).trans (k.bounded 0)
  exact (kernelAvg_L1_bound k hw hg c ha hr).trans
    ((mul_le_mul_of_nonneg_left Hr (div_nonneg hB (pow_nonneg ha.le _))).trans_eq (by ring))

/-- Actual arbitrary rough-family large-radius signed supremum:
a single Lipschitz coefficient and absolute bound hold over all radii
≥a, without a maximizing-pair or continuity-of-density assumption. -/
theorem generalBand_large_lipschitz (hρ:0≤ρ){J:Set ℝ}(hJn:J.Nonempty)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤r){g:X d→ℝ}(hg:Integrable g volume)(G:PolarGradient univ g):
    (∃ L:ℝ≥0,LipschitzWith L (generalBand F g J)) ∧
    ∃M:ℝ,0≤M ∧∀x,|generalBand F g J x|≤M:=by
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  let i:I0:=Classical.choice inferInstance
  have hB:0≤B:=((F i).κ.nonnegative 0).trans ((F i).κ.bounded 0)
  let L:ℝ≥0:=⟨(B/a^d)*(G.mass univ).toReal,by positivity⟩
  let M:ℝ:=(B/a^d)*(∫x,|g x|)
  have hM:0≤M:=by unfold M;positivity
  refine ⟨⟨L,?_⟩,M,hM,?_⟩
  · have hP(p:GeneralParameter F J)(x y:X d):
        |generalParameterValue F g x p-generalParameterValue F g y p|≤(L:ℝ)*dist x y:=by
      have H:=kernelAvg_BV_translation (F p.i).κ hg G (y-p.r • p.b) (x-y) ha (hJ p.r p.hr)
      unfold generalParameterValue pairValue
      rw [show y-p.r • p.b+(x-y)=x-p.r • p.b by abel] at H
      unfold L
      rw [dist_eq_norm]
      exact H.trans_eq (by simp;ring)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    apply abs_le.mpr
    have hSup(z w:X d):generalBand F g J z≤generalBand F g J w+(L:ℝ)*dist z w:=by
      unfold generalBand
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      have H:=hP p z w
      have H':=le_csSup (generalBand_value_bddAbove F hg ha hJ w) (mem_range_self p)
      linarith [le_abs_self (generalParameterValue F g z p-generalParameterValue F g w p)]
    have h:=hSup y x
    rw [dist_comm y x] at h
    exact ⟨by linarith,by linarith [hSup x y]⟩
  · intro x
    have hP(p:GeneralParameter F J):|generalParameterValue F g x p|≤M:=by
      have H:=generalParameterValue_L1_bound F hg (integrable_zero (X d) ℝ volume) ha hJ x p
      have he:generalParameterValue F (fun _=>0) x p=0:=by simp [generalParameterValue,pairValue,kernelAvg]
      rw [he,sub_zero] at H
      simpa [M] using H
    unfold generalBand
    apply abs_le.mpr
    refine ⟨?_,csSup_le (range_nonempty _) (fun z hz=>by obtain ⟨p,rfl⟩:=hz;exact (abs_le.mp (hP p)).2)⟩
    let p:GeneralParameter F J:=Classical.choice inferInstance
    exact (abs_le.mp (hP p)).1.trans (le_csSup (generalBand_value_bddAbove F hg ha hJ x) (mem_range_self p))

/-- Splitting a true radius interval into its small and large portions
gives the actual maximum of the two signed suprema at a.e. finite
points. No countability premise on the averaging family. -/
theorem generalBand_split_ae (hρ:0≤ρ){J:Set ℝ}(hJ:∀r∈J,0<r)
    {t:ℝ}(hL:(J∩Ioc 0 t).Nonempty)(hH:(J∩Ici t).Nonempty)
    {g:X d→ℝ}(hg:Integrable g volume):
    generalBand F g J=ᵐ[(volume:Measure (X d))]fun x=>max (generalBand F g (J∩Ioc 0 t) x) (generalBand F g (J∩Ici t) x):=by
  have hFin:∀ᵐ x ∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤:=
    apertureMax_ae_finite (by
      have H:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
      omega) (by norm_num) _ (by
        rw [←ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _=>abs_nonneg _)]
        exact ENNReal.ofReal_ne_top)
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ (hL.mono inter_subset_left)
  letI:Nonempty (GeneralParameter F (J∩Ioc 0 t)):=generalParameter_nonempty F hρ hL
  letI:Nonempty (GeneralParameter F (J∩Ici t)):=generalParameter_nonempty F hρ hH
  filter_upwards [hFin] with x hx
  have hB(T:Set ℝ)(hT:T⊆J):BddAbove (range (generalParameterValue F g x (J:=T))):=by
    refine ⟨generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact (le_abs_self _).trans (generalParameterValue_abs_le_max F hg (fun r hr=>hJ r (hT hr)) x p hx)
  change generalBand F g J x=max (generalBand F g (J∩Ioc 0 t) x) (generalBand F g (J∩Ici t) x)
  apply le_antisymm
  · unfold generalBand
    apply csSup_le (range_nonempty _)
    rintro _ ⟨p,rfl⟩
    by_cases h:p.r≤t
    · let q:GeneralParameter F (J∩Ioc 0 t):=⟨p.i,p.r,⟨p.hr,hJ p.r p.hr,h⟩,p.b,p.hb⟩
      exact (le_csSup (hB _ inter_subset_left) (mem_range_self q)).trans (le_max_left _ _)
    · let q:GeneralParameter F (J∩Ici t):=⟨p.i,p.r,⟨p.hr,le_of_lt (lt_of_not_ge h)⟩,p.b,p.hb⟩
      exact (le_csSup (hB _ inter_subset_left) (mem_range_self q)).trans (le_max_right _ _)
  · apply max_le
    · unfold generalBand
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      let q:GeneralParameter F J:=⟨p.i,p.r,p.hr.1,p.b,p.hb⟩
      exact le_csSup (hB _ (subset_refl _)) (mem_range_self q)
    · unfold generalBand
      apply csSup_le (range_nonempty _)
      rintro _ ⟨p,rfl⟩
      let q:GeneralParameter F J:=⟨p.i,p.r,p.hr.1,p.b,p.hb⟩
      exact le_csSup (hB _ (subset_refl _)) (mem_range_self q)

end
end R17
