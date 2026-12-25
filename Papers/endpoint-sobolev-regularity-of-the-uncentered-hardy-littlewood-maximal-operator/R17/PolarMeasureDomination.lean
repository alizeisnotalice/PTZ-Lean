import R17.CubeGeometryLocal
import R136.BVLevelLocality
namespace R17
open MeasureTheory MeasureTheory.Measure Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}[Nonempty (Fin d)]

/-- A weighted distribution test bound implies the same compact-set
bound on the actual coordinate vector measure. -/
theorem compact_polar_test_bound {u:X d→ℝ}(G:PolarGradient univ u)(μ:Measure (X d))
    [IsFiniteMeasure μ]{B:ℝ}(hB:0≤B)
    (hT:∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→∀v:X d,
      |∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass|≤B*‖v‖*(∫x,|φ x| ∂μ))
    {K:Set (X d)}(hK:IsCompact K)(v:X d):
    |∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass|≤B*‖v‖*(μ K).toReal:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let ν:=G.mass+μ
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  have H:∀ε:ℝ,0<ε→|∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass|≤
      B*‖v‖*(μ K).toReal+(B+1)*‖v‖*ε:=by
    intro ε hε
    obtain ⟨O,hKO,hO,_,hDiff⟩:=hK.measurableSet.exists_isOpen_diff_lt (μ:=ν)
      (measure_ne_top _ _) (ENNReal.ofReal_ne_zero_iff.mpr hε)
    obtain ⟨φ,hφ,hφK,hS,hRange,hOne⟩:=compact_smooth_cutoff hK hO hKO
    have hI:Integrable φ μ:=hφ.continuous.integrable_of_hasCompactSupport hφK
    have hA:(∫x,|φ x| ∂μ)≤(μ O).toReal:=by
      calc
        _≤∫x,O.indicator (fun _=>(1:ℝ)) x ∂μ:=by
          apply integral_mono hI.abs ((integrable_const 1).indicator hO.measurableSet)
          intro x
          change |φ x|≤O.indicator (fun _=>1) x
          by_cases hx:x∈O
          · rw [abs_of_nonneg (hRange x).1,indicator_of_mem hx]
            exact (hRange x).2
          · have hZ:φ x=0:=image_eq_zero_of_notMem_tsupport (fun h=>hx (hS h))
            simp [hZ,hx]
        _=_:=by rw [integral_indicator hO.measurableSet,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
    have hGdiff:(G.mass (O\K)).toReal≤ε:=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((show G.mass≤ν from Measure.le_add_right le_rfl) _ |>.trans hDiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have hMdiff:(μ (O\K)).toReal≤ε:=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((show μ≤ν from Measure.le_add_left le_rfl) _ |>.trans hDiff.le)).trans_eq (ENNReal.toReal_ofReal hε.le)
    have hMass: (μ O).toReal≤(μ K).toReal+ε:=by
      have H:=measure_diff_add_inter (μ:=μ) O hK.measurableSet
      rw [inter_eq_right.mpr hKO] at H
      rw [←H,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
      linarith
    have hX:=hT φ hφ hφK v
    have hY:=compact_test_inner_error G v hK.measurableSet hO.measurableSet hKO φ hφ.continuous hφK hS hRange hOne
    let X:ℝ:=∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass
    let Y:ℝ:=∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass
    change |Y|≤_
    have hXY:|Y|≤|X|+|X-Y|:=by
      calc
        _=|X-(X-Y)|:=by rw [sub_sub_cancel]
        _≤_:=abs_sub _ _
    exact hXY.trans (by
      have hX':|X|≤B*‖v‖*((μ K).toReal+ε):=hX.trans (mul_le_mul_of_nonneg_left (hA.trans hMass) (by positivity))
      have hY':|X-Y|≤‖v‖*ε:=hY.trans (mul_le_mul_of_nonneg_left hGdiff (norm_nonneg _))
      linarith [hX',hY'])
  have HT:Tendsto (fun n:ℕ=>B*‖v‖*(μ K).toReal+(B+1)*‖v‖*(1/((n:ℝ)+1))) atTop
      (𝓝 (B*‖v‖*(μ K).toReal)):=by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((B+1)*‖v‖))
  exact ge_of_tendsto' HT (fun n=>H _ (by positivity))

/-- On a measurable region where an actual polar direction has inner
product ≥1/d, the compact test bound dominates its mass quantitatively. -/
lemma polar_direction_mass_bound {u:X d→ℝ}(G:PolarGradient univ u)(μ:Measure (X d))
    [IsFiniteMeasure μ]{B:ℝ}(hB:0≤B)
    (hT:∀K:Set (X d),IsCompact K→∀v:X d,
      |∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass|≤B*‖v‖*(μ K).toReal)
    {A:Set (X d)}(hA:MeasurableSet A)(v:X d)(hv:‖v‖=1)
    (hDir:∀x∈A,1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) v):
    G.mass A≤ENNReal.ofReal ((d:ℝ)*B)*μ A:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  by_contra hn
  push_neg at hn
  obtain ⟨K,hKA,hK,hKmass⟩:=hA.exists_lt_isCompact hn
  have H:=hT K hK v
  rw [hv,mul_one] at H
  have hInt:(1/(d:ℝ))*(G.mass K).toReal≤∫x in K,@inner ℝ _ _ (G.polar x) v ∂G.mass:=by
    have H:=setIntegral_mono_on (integrableOn_const (C:=1/(d:ℝ)) (hs:=measure_ne_top _ _))
      (polar_inner_integrable G v).integrableOn hK.measurableSet (fun x hx=>hDir x (hKA hx))
    rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_comm] at H
    exact H
  have hRe:(G.mass K).toReal≤(d:ℝ)*B*(μ K).toReal:=by
    have hI:=hInt.trans ((le_abs_self _).trans H)
    rw [one_div_mul_eq_div] at hI
    exact ((div_le_iff₀ hd').mp hI).trans_eq (by ring)
  have hKle:G.mass K≤ENNReal.ofReal ((d:ℝ)*B)*μ K:=by
    rw [←ENNReal.ofReal_toReal (measure_ne_top G.mass K),←ENNReal.ofReal_toReal (measure_ne_top μ K),←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hRe
  exact (not_lt_of_ge (hKle.trans (mul_le_mul_left' (measure_mono hKA) _))) hKmass

/-- Quantitative measure domination from actual weighted directional
tests, with dimension-dependent coefficient (sufficient for all
endpoint estimates here). No BV structure axiom is used. -/
theorem polar_measure_domination {u:X d→ℝ}(G:PolarGradient univ u)(μ:Measure (X d))
    [IsFiniteMeasure μ]{B:ℝ}(hB:0≤B)
    (hT:∀(φ:X d→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→∀v:X d,
      |∫x,φ x*@inner ℝ _ _ (G.polar x) v ∂G.mass|≤B*‖v‖*(∫x,|φ x| ∂μ)):
    G.mass≤ENNReal.ofReal (2*(d:ℝ)^2*B) • μ:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hd:0<d:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty (Fin d)) |>.trans_eq (Fintype.card_fin d)
  have hd':0<(d:ℝ):=by exact_mod_cast hd
  let e:Fin d→X d:=fun i=>EuclideanSpace.single i 1
  have he(i:Fin d):‖e i‖=1:=by simp [e]
  have heI(x:X d)(i:Fin d):@inner ℝ _ _ x (e i)=x i:=by
    simp [e,EuclideanSpace.inner_single_right]
  let P:=fun i=>{x:X d|1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (e i)}
  let N:=fun i=>{x:X d|1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (-e i)}
  have hP(i:Fin d):MeasurableSet (P i):=measurableSet_le measurable_const (G.polar_measurable.inner measurable_const)
  have hN(i:Fin d):MeasurableSet (N i):=measurableSet_le measurable_const (G.polar_measurable.inner measurable_const)
  have hCover:∀ᵐ x ∂G.mass,x∈⋃i:Fin d,P i∪N i:=by
    filter_upwards [G.polar_unit] with x hx
    by_contra hn
    have hLt:∀i:Fin d,|(G.polar x) i|<1/(d:ℝ):=by
      intro i
      have hn':x∉P i∪N i:=fun H=>hn (mem_iUnion.mpr ⟨i,H⟩)
      have h1:¬ (1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (e i)):=fun H=>hn' (Or.inl H)
      have h2:¬ (1/(d:ℝ)≤@inner ℝ _ _ (G.polar x) (-e i)):=fun H=>hn' (Or.inr H)
      rw [heI] at h1
      rw [inner_neg_right,heI] at h2
      exact abs_lt.mpr ⟨by linarith [not_le.mp h2],not_le.mp h1⟩
    have H:(∑i:Fin d,|(G.polar x) i|)<∑i:Fin d,1/(d:ℝ):=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _=>hLt i)
    have HH:(∑i:Fin d,1/(d:ℝ))=1:=by simp;field_simp
    linarith [euclidean_norm_le_coord_sum (G.polar x)]
  apply Measure.le_iff.mpr
  intro A hA
  have hEq:A=ᵐ[G.mass]⋃i:Fin d,(A∩P i)∪(A∩N i):=by
    filter_upwards [hCover] with x hx
    change (x∈A)=(x∈⋃i:Fin d,(A∩P i)∪(A∩N i))
    apply propext
    constructor
    · intro ha
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨i,hi.elim (fun h=>Or.inl ⟨ha,h⟩) (fun h=>Or.inr ⟨ha,h⟩)⟩
    · intro H
      obtain ⟨i,hi⟩:=mem_iUnion.mp H
      exact hi.elim And.left And.left
  have hPC(i:Fin d):G.mass (A∩P i)≤ENNReal.ofReal ((d:ℝ)*B)*μ A:=
    (polar_direction_mass_bound G μ hB (fun _ hk=>compact_polar_test_bound G μ hB hT hk)
      (hA.inter (hP i)) (e i) (he i) (fun _ hx=>hx.2)).trans
      (mul_le_mul_left' (measure_mono inter_subset_left) _)
  have hNC(i:Fin d):G.mass (A∩N i)≤ENNReal.ofReal ((d:ℝ)*B)*μ A:=
    (polar_direction_mass_bound G μ hB (fun _ hk=>compact_polar_test_bound G μ hB hT hk)
      (hA.inter (hN i)) (-e i) (by rw [norm_neg,he]) (fun _ hx=>hx.2)).trans
      (mul_le_mul_left' (measure_mono inter_subset_left) _)
  rw [measure_congr hEq,Measure.smul_apply,smul_eq_mul]
  calc
    _≤∑'i:Fin d,G.mass ((A∩P i)∪(A∩N i)):=measure_iUnion_le _
    _≤∑'i:Fin d,(ENNReal.ofReal ((d:ℝ)*B)*μ A+ENNReal.ofReal ((d:ℝ)*B)*μ A):=
      ENNReal.tsum_le_tsum (fun i=>(measure_union_le _ _).trans (add_le_add (hPC i) (hNC i)))
    _=_:=by
      simp only [tsum_fintype,←two_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [←mul_assoc,←mul_assoc,show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_ofNat (n:=2)]
      rw [←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity)]
      congr 2
      ring
end
end R17
