import R193.ActualExponentialDilation1D

/-! Independent scalar-affine part of the log-concave tail theorem in
every finite dimension. Compact-set log concavity extends to measurable
mixing by Radon inner regularity. Applying it to opposite half-lines
preserves the exact (1+d)/2 clock, even if the affine variable has atoms. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section

theorem logConcave_measurable_mix {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (hμ : LogConcaveMeasure μ) {A B C : Set (RealCoords n)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    {s : ℝ} (hs : 0<s) (hs1 : s<1)
    (hC : (1-s) • A + s • B ⊆ C) :
    (μ.real A)^(1-s)*(μ.real B)^s ≤ μ.real C := by
  have hex : ∀ (S : Set (RealCoords n)), MeasurableSet S → ∀ N : ℕ,
      ∃ K ⊆ S, IsCompact K ∧ μ.real S-1/((N:ℝ)+1)<μ.real K := by
    intro S hS N
    have hε : 0 < (1:ℝ)/((N:ℝ)+1) := by positivity
    obtain ⟨K,hKS,hK,hlt⟩ := hS.exists_isCompact_lt_add (μ:=μ) (measure_ne_top μ S)
      (ε:=ENNReal.ofReal (1/((N:ℝ)+1))) (by positivity)
    have hR := (ENNReal.toReal_lt_toReal (measure_ne_top μ S)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K,ENNReal.ofReal_ne_top⟩)).2 hlt
    rw [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε.le] at hR
    change μ.real S<μ.real K+1/((N:ℝ)+1) at hR
    exact ⟨K,hKS,hK,by linarith⟩
  choose KA hKA hKAc hKAl using hex A hA
  choose KB hKB hKBc hKBl using hex B hB
  have hlim : ∀ (S : Set (RealCoords n)) (K : ℕ→Set (RealCoords n)),
      (∀ N, K N⊆S) → (∀ N : ℕ, μ.real S-1/((N:ℝ)+1)<μ.real (K N)) →
      Tendsto (fun N=>μ.real (K N)) atTop (𝓝 (μ.real S)) := by
    intro S K hKS hKl
    have hlo : Tendsto (fun N : ℕ=>μ.real S-1/((N:ℝ)+1)) atTop (𝓝 (μ.real S)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=μ.real S)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    · exact fun N=>(hKl N).le
    · exact fun N=>measureReal_mono (hKS N)
  have hAl := hlim A KA hKA hKAl
  have hBl := hlim B KB hKB hKBl
  have hprod : Tendsto (fun N => (μ.real (KA N))^(1-s)*(μ.real (KB N))^s) atTop
      (𝓝 ((μ.real A)^(1-s)*(μ.real B)^s)) := by
    exact ((Real.continuous_rpow_const (by linarith : 0≤1-s)).continuousAt.tendsto.comp hAl).mul
      ((Real.continuous_rpow_const hs.le).continuousAt.tendsto.comp hBl)
  apply le_of_tendsto hprod
  apply Eventually.of_forall
  intro N
  refine (hμ (KA N) (KB N) (hKAc N) (hKBc N) s hs hs1).trans (measureReal_mono ?_)
  exact (add_subset_add (smul_set_mono (hKA N)) (smul_set_mono (hKB N))).trans hC

/-- Algebraic tail conversion without division by either tail probability,
except cancellation of the positive opposite-cumulative factor when the
total two-sided tail is strictly less than one. -/
theorem affine_tail_arithmetic {p q L T : ℝ} (hp : 0≤p) (hq : 0≤q)
    (hL : 0≤L) (hsum : p+q<1) (hT : 1<T)
    (hgeo : L^(1/T)*(1-q)^(1-1/T)≤p) :
    L≤p*(p+q)^(T-1) := by
  have hq0 : 0<1-q := by linarith
  have hT0 : 0<T := by linarith
  have hg := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hq0.le _)) hgeo hT0.le
  rw [Real.mul_rpow (Real.rpow_nonneg hL _) (Real.rpow_nonneg hq0.le _),
    ←Real.rpow_mul hL,←Real.rpow_mul hq0.le,
    show 1/T*T=1 by field_simp,Real.rpow_one,
    show (1-1/T)*T=T-1 by field_simp <;> ring] at hg
  have hpq : p≤(p+q)*(1-q) := by
    have := mul_nonneg hq (show 0≤1-p-q by linarith)
    nlinarith
  have hi := Real.rpow_le_rpow hp hpq (show 0≤T-1 by linarith)
  rw [Real.mul_rpow (add_nonneg hp hq) hq0.le] at hi
  have hP : p^T=p*p^(T-1) := by
    calc
      p^T=p^(1+(T-1)) := by congr 1; ring
      _=p^1*p^(T-1) := Real.rpow_add' hp (by linarith)
      _=p*p^(T-1) := by rw [Real.rpow_one]
  rw [hP] at hg
  apply (mul_le_mul_right (Real.rpow_pos_of_pos hq0 _)).mp
  exact hg.trans (by
    have h := mul_le_mul_of_nonneg_left hi hp
    convert h using 1 <;> ring)

def IsActualAffine {n : ℕ} (f : RealCoords n→ℝ) : Prop :=
  ∀ x y : RealCoords n, ∀ s : ℝ,
    f ((1-s) • x+s • y)=(1-s)*f x+s*f y

theorem affine_abs_tail_split {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {f : RealCoords n→ℝ} (hf : Continuous f) {u : ℝ} (hu : 0≤u) :
    μ.real {x | u < |f x|} = μ.real {x | f x< -u}+μ.real {x | u<f x} := by
  have heq : {x | u < |f x|} = {x | f x< -u}∪{x | u<f x} := by
    ext x
    simp only [mem_setOf_eq,mem_union]
    rcases le_total (f x) 0 with h|h
    · rw [abs_of_nonpos h]
      constructor <;> intro hh
      · exact Or.inl (by linarith)
      · rcases hh with h'|h' <;> linarith
    · rw [abs_of_nonneg h]
      constructor <;> intro hh
      · exact Or.inr hh
      · rcases hh with h'|h' <;> linarith
  have hdis : Disjoint {x | f x< -u} {x | u<f x} :=
    Set.disjoint_left.mpr (fun x hx hy=>by change f x < -u at hx; change u<f x at hy; linarith)
  rw [heq,measureReal_union hdis (measurableSet_lt measurable_const hf.measurable)]

/-- Sharp affine scalar geometric tail for every actual finite-dimensional
log-concave probability. The proof does not require atomfree projections:
each mixing uses one strict and one non-strict half-space. -/
theorem actual_scalar_affine_tail {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (hμ : LogConcaveMeasure μ) {f : RealCoords n→ℝ} (hf : Continuous f)
    (hAff : IsActualAffine f) {u d : ℝ} (hu : 0<u) (hd : 1<d) :
    μ.real {x | d*u < |f x|}≤(μ.real {x | u < |f x|})^((1+d)/2) := by
  let T : ℝ := (1+d)/2
  let s : ℝ := 1-1/T
  have hT : 1<T := by dsimp [T]; linarith
  have hT0 : 0<T := by linarith
  have hα : 0<1/T := by positivity
  have hα1 : 1/T<1 := (div_lt_one hT0).2 hT
  have hs : 0<s := by dsimp [s]; linarith
  have hs1 : s<1 := by dsimp [s]; linarith
  have hsα : 1-s=1/T := by dsimp [s]; ring
  let A := {x | f x< -u}
  let B := {x | u<f x}
  let AL := {x | f x< -(d*u)}
  let BR := {x | d*u<f x}
  let p := μ.real A
  let q := μ.real B
  let L := μ.real AL
  let R := μ.real BR
  have hp : 0≤p := measureReal_nonneg
  have hq : 0≤q := measureReal_nonneg
  have hL : 0≤L := measureReal_nonneg
  have hR : 0≤R := measureReal_nonneg
  have hA : MeasurableSet A := measurableSet_lt hf.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_lt measurable_const hf.measurable
  have hAL : MeasurableSet AL := measurableSet_lt hf.measurable measurable_const
  have hBR : MeasurableSet BR := measurableSet_lt measurable_const hf.measurable
  have htail : μ.real {x | u < |f x|}=p+q := affine_abs_tail_split hf hu.le
  have htailD : μ.real {x | d*u < |f x|}=L+R := affine_abs_tail_split hf (by positivity)
  have hsum : p+q≤1 := by rw [←htail]; exact measureReal_le_one
  rcases eq_or_lt_of_le hsum with hsum|hsum
  · rw [htail,hsum,Real.one_rpow]
    exact measureReal_le_one
  have hmixL : (1-s) • AL + s • Bᶜ⊆A := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hb
    change f ((1-s)•x+s•y)< -u
    rw [hAff]
    have hx' : f x< -(d*u) := hx
    have hy' : f y≤u := le_of_not_gt hy
    have h1 := mul_lt_mul_of_pos_left hx' (show 0<1-s by rw [hsα]; exact hα)
    have h2 := mul_le_mul_of_nonneg_left hy' hs.le
    have he : (1-s)*(-(d*u))+s*u= -u := by
      rw [hsα]
      dsimp [s,T]
      field_simp
      <;> ring
    linarith
  have hmixR : (1-s) • BR + s • Aᶜ⊆B := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hb
    change u<f ((1-s)•x+s•y)
    rw [hAff]
    have hx' : d*u<f x := hx
    have hy' : -u≤f y := le_of_not_gt hy
    have h1 := mul_lt_mul_of_pos_left hx' (show 0<1-s by rw [hsα]; exact hα)
    have h2 := mul_le_mul_of_nonneg_left hy' hs.le
    have he : (1-s)*(d*u)+s*(-u)=u := by
      rw [hsα]
      dsimp [s,T]
      field_simp
      <;> ring
    linarith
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
  have hgeoL := logConcave_measurable_mix hμ hAL hB.compl hs hs1 hmixL
  have hgeoR := logConcave_measurable_mix hμ hBR hA.compl hs hs1 hmixR
  rw [hcomplB,hsα] at hgeoL
  rw [hcomplA,hsα] at hgeoR
  have hLeft := affine_tail_arithmetic hp hq hL hsum hT hgeoL
  have hRight := affine_tail_arithmetic hq hp hR (by linarith) hT hgeoR
  rw [show q+p=p+q by ring] at hRight
  rw [htail,htailD]
  change L+R≤(p+q)^T
  calc
    L+R≤p*(p+q)^(T-1)+q*(p+q)^(T-1) := add_le_add hLeft hRight
    _=(p+q)^T := by
      rw [←add_mul]
      calc
        (p+q)*(p+q)^(T-1)=(p+q)^(1:ℝ)*(p+q)^(T-1) := by rw [Real.rpow_one]
        _=(p+q)^(1+(T-1)) := (Real.rpow_add' (add_nonneg hp hq) (by linarith)).symm
        _=(p+q)^T := by congr 1; ring

theorem vpEval_real_affine {n : ℕ} {P : VectorPolynomial n ℝ}
    (hP : vpDegreeLE P 1) : IsActualAffine (vpEval P) := by
  intro x y s
  let Q := vpScalarLine P x (y-x) (ContinuousLinearMap.id ℝ ℝ)
  have hQ := vpScalarLine_degree hP x (y-x) (ContinuousLinearMap.id ℝ ℝ)
  change Q.natDegree≤1 at hQ
  obtain ⟨a,b,he⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hQ
  have hline : ∀ t, Q.eval t=vpEval P ((1-t)•x+t•y) := by
    intro t
    rw [vpScalarLine_eval]
    change vpEval P (vpLine x (y-x) t)=_
    congr 1
    funext i
    simp [vpLine,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h0 : Q.eval 0=vpEval P x := by simpa using hline 0
  have h1 : Q.eval 1=vpEval P y := by simpa using hline 1
  rw [←hline s,←h0,←h1,he]
  simp
  ring

theorem actual_scalar_affine_polynomial_bridge {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ) (P : VectorPolynomial n ℝ) (hP : vpDegreeLE P 1)
    {u : ℝ} (hu : 0<u) :
    ∀ t>0, μ.real {x | vpSize P x≤u}=exponentialLaw.real (Iic t) →
      ∀ d≥1, μ {x | u*(chebT 1).eval d<vpSize P x} ≤
        exponentialLaw (Ioi ((1+d)*t/2)) := by
  intro t ht hmass d hd
  have hlow : μ.real {x | u<vpSize P x}=exponentialLaw.real (Ioi t) := by
    have h := measureReal_add_measureReal_compl (μ:=μ) (s:={x | vpSize P x≤u})
      (measurableSet_le (vpSize_measurable P) measurable_const)
    have h' := measureReal_add_measureReal_compl (μ:=exponentialLaw) (s:=Iic t) measurableSet_Iic
    rw [measureReal_univ_eq_one,hmass,show {x | vpSize P x≤u}ᶜ={x | u<vpSize P x} by ext x; simp [not_le]] at h
    rw [measureReal_univ_eq_one,compl_Iic] at h'
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top exponentialLaw _)).1
  change μ.real {x | u*(chebT 1).eval d<vpSize P x} ≤ exponentialLaw.real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · rw [chebT_eval_one,mul_one,hlow,show (1+1)*t/2=t by ring]
  · rw [chebT_one,Polynomial.eval_X,mul_comm u d]
    have H := actual_scalar_affine_tail hμ (vpEval_continuous P) (vpEval_real_affine hP) hu hd
    change μ.real {x | d*u<‖vpEval P x‖}≤_
    simp only [←Real.norm_eq_abs] at H
    refine H.trans_eq ?_
    change (μ.real {x | u<vpSize P x})^((1+d)/2)=_
    rw [hlow,exponentialLaw_survival,exponentialLaw_survival,expSurv_eq ht.le,expSurv_eq (by positivity),
      Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
    congr 1
    ring

/-- Entire R193 scalar-affine log-concave branch, in every actual finite
dimension, derived without the unproved localization theorem. -/
theorem actual_logconcave_scalar_affine_upper {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] (hμ : LogConcaveMeasure μ)
    (P : VectorPolynomial n ℝ) (hP : vpDegreeLE P 1) {r u : ℝ}
    (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) μ)
    (hN : 0<momentNorm μ (vpSize P) r) :
    μ.real {x | vpSize P x≤u} ≤
      C_kr 1 r (expMoment ((1:ℝ)*r)) *
        (u/momentNorm μ (vpSize P) r)^(1/(1:ℝ)) := by
  have hZ0 : ∀ x, 0≤vpSize P x := fun _=>norm_nonneg _
  simpa [C_kr_one] using actual_affine_exponential μ (vpSize_measurable P) hZ0 hr hu hPi hN
    (actual_scalar_affine_polynomial_bridge hμ P hP hu)

/-- Exact scalar degree-one constant over all true log-concave probabilities,
both necessity and sufficiency, unconditional. -/
theorem actual_logconcave_scalar_affine_isLeast {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformLogConcaveScalarBound 1 r C} (C_kr 1 r (expMoment ((1:ℝ)*r))) := by
  constructor
  · intro n μ hμ hlog P hP u hu hPi hN
    letI := hμ
    simpa using actual_logconcave_scalar_affine_upper hlog P hP hr hu hPi hN
  · intro C hC
    simpa using actual_logconcave_least_constant (by norm_num) hr hC

end
end R193.Actual
