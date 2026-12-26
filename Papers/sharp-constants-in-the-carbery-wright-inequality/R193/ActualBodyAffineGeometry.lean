import R193.ActualPrekopaLeindler

/-! Exact all-dimensional scalar degree-one branch for normalized uniform
convex-body measures. Uses proved actual Brunn–Minkowski, not localization. -/
namespace R193.Actual
open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise
noncomputable section

theorem affine_halfspace_mix {n : ℕ} {f : RealCoords n→ℝ} (hAff : IsActualAffine f)
    {u d : ℝ} (hd : 1<d) :
    let T := (1+d)/2
    let s := 1-1/T
    ((1-s) • {x | f x< -(d*u)}+s • {x | f x≤u} ⊆ {x | f x< -u}) ∧
    ((1-s) • {x | d*u<f x}+s • {x | -u≤f x} ⊆ {x | u<f x}) := by
  dsimp only
  let T := (1+d)/2
  let s := 1-1/T
  have hT : 1<T := by dsimp [T]; linarith
  have hT0 : 0<T := by linarith
  have hs : 0≤s := by dsimp [s]; have := (div_le_one hT0).2 hT.le; linarith
  have h1s : 0<1-s := by
    dsimp [s]
    have h : 0<1/T := by positivity
    linarith
  have he : (1-s)*(-(d*u))+s*u= -u := by dsimp [T,s]; field_simp <;> ring
  change ((1-s) • {x | f x< -(d*u)}+s • {x | f x≤u} ⊆ {x | f x< -u}) ∧
    ((1-s) • {x | d*u<f x}+s • {x | -u≤f x} ⊆ {x | u<f x})
  constructor
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hb
    change f ((1-s)•x+s•y)< -u
    rw [hAff]
    have h1 := mul_lt_mul_of_pos_left (show f x< -(d*u) from hx) h1s
    have h2 := mul_le_mul_of_nonneg_left (show f y≤u from hy) hs
    linarith
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hb
    change u<f ((1-s)•x+s•y)
    rw [hAff]
    have h1 := mul_lt_mul_of_pos_left (show d*u<f x from hx) h1s
    have h2 := mul_le_mul_of_nonneg_left (show -u≤f y from hy) hs
    linarith

/-- Algebra of positive concavity exponents; the right-tail denominator
is bounded using the total original two-sided tail. -/
theorem power_affine_tail_arithmetic {p q L α T : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hL : 0≤L) (hα : 0<α) (hsum : p+q≤1) (hV : 0<p+q) (hT : 1<T)
    (hgeo : (1/T)*L^α+(1-1/T)*(1-q)^α≤p^α) :
    L≤p/(p+q)*(max (1-T+T*(p+q)^α) 0)^(1/α) := by
  let V := p+q
  let z := p/V
  let c := max (1-T+T*V^α) 0
  have hz : 0≤z := div_nonneg hp hV.le
  have hq' : 0≤1-q := by linarith
  have hzq : z≤1-q := by
    apply (div_le_iff₀ hV).2
    change p≤(1-q)*(p+q)
    nlinarith [mul_nonneg hq (show 0≤1-p-q by linarith)]
  have hpow := Real.rpow_le_rpow hz hzq hα.le
  have hp' : p^α=z^α*V^α := by
    rw [←Real.mul_rpow hz hV.le]
    dsimp [z,V]
    rw [div_mul_cancel₀ p hV.ne']
  rw [hp'] at hgeo
  have h1 : T*1/T=1 := by field_simp
  have h2 : T*(1-1/T)=T-1 := by field_simp <;> ring
  have h3 := mul_le_mul_of_nonneg_left hgeo (show 0≤T by linarith)
  rw [mul_add,←mul_assoc T (1/T),←mul_assoc T (1-1/T),h2,show T*(1/T)=1 by field_simp,one_mul] at h3
  have h' : L^α≤z^α*(1-T+T*V^α) := by
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0≤T-1 by linarith)]
  have h'' : L^α≤z^α*c := h'.trans (mul_le_mul_of_nonneg_left (le_max_left _ (0:ℝ)) (Real.rpow_nonneg hz α))
  have hc : 0≤c := le_max_right _ _
  apply (Real.rpow_le_rpow_iff hL (mul_nonneg hz (Real.rpow_nonneg hc _)) hα).1
  change L^α≤(z*c^(1/α))^α
  rw [Real.mul_rpow hz (Real.rpow_nonneg hc _),←Real.rpow_mul hc,
    show 1/α*α=1 by field_simp,Real.rpow_one]
  exact h''

theorem actual_body_scalar_affine_tail {n : ℕ} (hn : 1≤n) {K : Set (RealCoords n)} (hK : IsConvexBody K)
    {f : RealCoords n→ℝ} (hf : Continuous f) (hAff : IsActualAffine f)
    {u d : ℝ} (hu : 0<u) (hd : 1<d) :
    (normalizedVolume K).real {x | d*u < |f x|}≤
      (max (1-(1+d)/2+(1+d)/2*((normalizedVolume K).real {x | u < |f x|})^(1/(n:ℝ))) 0)^n := by
  let μ := normalizedVolume K
  letI : IsProbabilityMeasure μ := normalizedVolume_probability hK
  let T : ℝ := (1+d)/2
  let s := 1-1/T
  let α := 1/(n:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hα : 0<α := by dsimp [α]; positivity
  have hT : 1<T := by dsimp [T]; linarith
  have hT0 : 0<T := by linarith
  have hs : 0≤s := by dsimp [s]; have := (div_le_one hT0).2 hT.le; linarith
  have hs1 : s≤1 := by
    dsimp [s]
    have h : 0≤1/T := by positivity
    linarith
  have hsα : 1-s=1/T := by dsimp [s]; ring
  let A := {x | f x< -u}
  let B := {x | u<f x}
  let AL := {x | f x< -(d*u)}
  let BR := {x | d*u<f x}
  let p := μ.real A
  let q := μ.real B
  let L := μ.real AL
  let R := μ.real BR
  let V := p+q
  let c := max (1-T+T*V^α) 0
  have hc : 0≤c := le_max_right _ _
  have hp : 0≤p := measureReal_nonneg
  have hq : 0≤q := measureReal_nonneg
  have hL : 0≤L := measureReal_nonneg
  have hR : 0≤R := measureReal_nonneg
  have hA : MeasurableSet A := measurableSet_lt hf.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf.measurable
  have hAL : MeasurableSet AL := measurableSet_lt hf.measurable measurable_const
  have hBR : MeasurableSet BR := measurableSet_lt measurable_const hf.measurable
  have htail : μ.real {x | u < |f x|}=V := affine_abs_tail_split hf hu.le
  have htailD : μ.real {x | d*u < |f x|}=L+R := affine_abs_tail_split hf (by positivity)
  have hV : V≤1 := by rw [←htail]; exact measureReal_le_one
  have hV0 : 0≤V := add_nonneg hp hq
  have hLp : L≤p := measureReal_mono (show AL⊆A from fun x hx=>by
    change f x< -(d*u) at hx
    change f x< -u
    nlinarith)
  have hRq : R≤q := measureReal_mono (show BR⊆B from fun x hx=>by
    change d*u<f x at hx
    change u<f x
    nlinarith)
  rw [show (normalizedVolume K).real {x | u < |f x|}=V from htail]
  rw [show (normalizedVolume K).real {x | d*u < |f x|}=L+R from htailD]
  change L+R≤c^n
  rcases eq_or_lt_of_le hV with hV|hV
  · have he : c=1 := by dsimp [c]; rw [hV,Real.one_rpow,mul_one,
      show 1-T+T=1 by ring,max_eq_left zero_le_one]
    rw [he,one_pow]
    rw [←htailD]
    exact measureReal_le_one
  rcases eq_or_lt_of_le hV0 with hz|hz
  · have he : V=0 := hz.symm
    have hsum : L+R≤0 := (add_le_add hLp hRq).trans_eq he
    exact hsum.trans (pow_nonneg hc _)
  have hmix := affine_halfspace_mix (u:=u) hAff hd
  change ((1-s) • AL+s • {x | f x≤u}⊆A) ∧ ((1-s) • BR+s • {x | -u≤f x}⊆B) at hmix
  have heA : {x | -u≤f x}=Aᶜ := by ext x; simp [A,not_lt]
  have heB : {x | f x≤u}=Bᶜ := by ext x; simp [B,not_lt]
  rw [heA,heB] at hmix
  have hcomplA : μ.real Aᶜ=1-p := by
    have h := measureReal_add_measureReal_compl (μ:=μ) hA
    rw [measureReal_univ_eq_one] at h
    change p+μ.real Aᶜ=1 at h
    linarith
  have hcomplB : μ.real Bᶜ=1-q := by
    have h := measureReal_add_measureReal_compl (μ:=μ) hB
    rw [measureReal_univ_eq_one] at h
    change q+μ.real Bᶜ=1 at h
    linarith
  have hLeft : L≤p/V*c^(1/α) := by
    rcases eq_or_lt_of_le hL with hL0|hL'
    · rw [←hL0]
      positivity
    · have hBpos : 0<μ.real Bᶜ := by rw [hcomplB]; dsimp [V] at hV; linarith
      have hg := actual_body_measurable_power_mix hn hK hAL hB.compl hL' hBpos hA hs hs1 hmix.1
      change (1-s)*L^α+s*(μ.real Bᶜ)^α≤p^α at hg
      rw [hsα,hcomplB] at hg
      exact power_affine_tail_arithmetic hp hq hL hα hV.le hz hT hg
  have hRight : R≤q/V*c^(1/α) := by
    rcases eq_or_lt_of_le hR with hR0|hR'
    · rw [←hR0]
      positivity
    · have hApos : 0<μ.real Aᶜ := by rw [hcomplA]; dsimp [V] at hV; linarith
      have hg := actual_body_measurable_power_mix hn hK hBR hA.compl hR' hApos hB hs hs1 hmix.2
      change (1-s)*R^α+s*(μ.real Aᶜ)^α≤q^α at hg
      rw [hsα,hcomplA] at hg
      have h := power_affine_tail_arithmetic hq hp hR hα (by dsimp [V] at hV; linarith)
        (by dsimp [V] at hz; linarith) hT hg
      simpa [add_comm,V,c] using h
  calc
    L+R≤p/V*c^(1/α)+q/V*c^(1/α) := add_le_add hLeft hRight
    _=c^(1/α) := by
      rw [←add_mul,←add_div,show (p+q)/V=1 by dsimp [V]; exact div_self hz.ne',one_mul]
    _=c^n := by
      rw [show 1/α=(n:ℝ) by dsimp [α]; field_simp,Real.rpow_natCast]

theorem actual_body_scalar_affine_bridge {n : ℕ} (hn : 1≤n) {K : Set (RealCoords n)}
    (hK : IsConvexBody K) (P : VectorPolynomial n ℝ) (hP : vpDegreeLE P 1)
    {u : ℝ} (hu : 0<u) :
    ∀ t>0, (normalizedVolume K).real {x | vpSize P x≤u}=(simplexLaw n).real (Iic t) →
      ∀ d≥1, normalizedVolume K {x | u*(chebT 1).eval d<vpSize P x}≤
        simplexLaw n (Ioi ((1+d)*t/2)) := by
  intro t ht hmass d hd
  let μ := normalizedVolume K
  letI : IsProbabilityMeasure μ := normalizedVolume_probability hK
  letI : IsProbabilityMeasure (simplexLaw n) := simplexLaw_probability hn
  have hlow : μ.real {x | u<vpSize P x}=(simplexLaw n).real (Ioi t) := by
    have h := measureReal_add_measureReal_compl (μ:=μ) (s:={x | vpSize P x≤u})
      (measurableSet_le (vpSize_measurable P) measurable_const)
    have h' := measureReal_add_measureReal_compl (μ:=simplexLaw n) (s:=Iic t) measurableSet_Iic
    rw [measureReal_univ_eq_one,show μ.real {x | vpSize P x≤u}=(simplexLaw n).real (Iic t) from hmass,
      show {x | vpSize P x≤u}ᶜ={x | u<vpSize P x} by ext x; simp [not_le]] at h
    rw [measureReal_univ_eq_one,compl_Iic] at h'
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top (simplexLaw n) _)).1
  change μ.real {x | u*(chebT 1).eval d<vpSize P x}≤(simplexLaw n).real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · rw [chebT_eval_one,mul_one,hlow,show (1+1)*t/2=t by ring]
  · rw [chebT_one,Polynomial.eval_X,mul_comm u d]
    have H := actual_body_scalar_affine_tail hn hK (vpEval_continuous P) (vpEval_real_affine hP) hu hd
    simp only [←Real.norm_eq_abs] at H
    refine H.trans_eq ?_
    change (max (1-(1+d)/2+(1+d)/2*(μ.real {x | u<vpSize P x})^(1/(n:ℝ))) 0)^n=_
    rw [hlow,simplexLaw_survival hn,simplexLaw_survival hn,
      simplexSurv_eq ht.le,simplexSurv_eq (by positivity),
      max_comm 0 (1-t/(n:ℝ)), max_comm 0 (1-(1+d)*t/2/(n:ℝ))]
    have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
    have hroot : ((max (1-t/(n:ℝ)) 0)^n)^(1/(n:ℝ))=max (1-t/(n:ℝ)) 0 := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (le_max_right _ _),
        show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one]
    rw [hroot]
    congr 1
    by_cases h : 0≤1-t/(n:ℝ)
    · rw [max_eq_left h]
      congr 1
      ring
    · rw [max_eq_right (le_of_not_ge h),mul_zero,add_zero,max_eq_right (by linarith)]
      symm
      apply max_eq_right
      have htn : 1≤t/(n:ℝ) := by linarith
      have hprod := mul_le_mul_of_nonneg_left htn (show 0≤(1+d)/2 by positivity)
      rw [show (1+d)*t/2/(n:ℝ)=(1+d)/2*(t/(n:ℝ)) by ring]
      linarith

/-- Complete scalar affine uniform-body R193 branch in every dimension. -/
theorem actual_body_scalar_affine_upper {n : ℕ} (hn : 1≤n) {K : Set (RealCoords n)}
    (hK : IsConvexBody K) (P : VectorPolynomial n ℝ) (hP : vpDegreeLE P 1)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) (normalizedVolume K))
    (hN : 0<momentNorm (normalizedVolume K) (vpSize P) r) :
    (normalizedVolume K).real {x | vpSize P x≤u}≤
      C_kr 1 r (simplexMoment n ((1:ℝ)*r))*(u/momentNorm (normalizedVolume K) (vpSize P) r)^(1/(1:ℝ)) := by
  letI := normalizedVolume_probability hK
  have hZ0 : ∀ x, 0≤vpSize P x := fun _=>norm_nonneg _
  simpa [C_kr_one] using actual_affine_simplex (normalizedVolume K) (vpSize_measurable P)
    hZ0 hn hr hu hPi hN (actual_body_scalar_affine_bridge hn hK P hP hu)

theorem actual_body_scalar_affine_isLeast {n : ℕ} (hn : 1≤n) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformBodyScalarBound n 1 r C} (C_kr 1 r (simplexMoment n ((1:ℝ)*r))) := by
  constructor
  · intro K hK P hP u hu hPi hN
    simpa using actual_body_scalar_affine_upper hn hK P hP hr hu hPi hN
  · intro C hC
    simpa using actual_fixed_dimension_least_constant hn (by norm_num) hr hC

end
end R193.Actual
