import R193.ActualPowerLineLocalization
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous

/-! Extract an actual (σ/(1−σ))-concave density from the affine projection
of a positive-concavity probability. The right derivative of the genuine
CDF is obtained from the concavity of its σ-power. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 5000000

def needleCDF {n : ℕ} (μ : Measure (RealCoords n)) (c : RealCoords n→ℝ) : ℝ→ℝ :=
  halfspaceMass μ univ c

def needleInterior {n : ℕ} (μ : Measure (RealCoords n)) (c : RealCoords n→ℝ) : Set ℝ :=
  {x | 0<needleCDF μ c x ∧ needleCDF μ c x<1}

def needleDensity {n : ℕ} (μ : Measure (RealCoords n)) (c : RealCoords n→ℝ) (x : ℝ) : ℝ :=
  derivWithin (needleCDF μ c) (Ioi x) x

theorem needleCDF_mono {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (c : RealCoords n→ℝ) : Monotone (needleCDF μ c) := halfspaceMass_mono univ c

theorem needleCDF_nonneg {n : ℕ} (μ : Measure (RealCoords n)) (c : RealCoords n→ℝ) (x : ℝ) :
    0≤needleCDF μ c x := measureReal_nonneg

theorem needleCDF_le_one {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (c : RealCoords n→ℝ) (x : ℝ) : needleCDF μ c x≤1 := measureReal_le_one

theorem needleInterior_open {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {c : RealCoords n→ℝ} (hc : Measurable c) (hnull : ∀ t,μ {x | c x=t}=0) :
    IsOpen (needleInterior μ c) := by
  have hF : Continuous (needleCDF μ c) := affine_cdf_continuous hc hnull
  exact (isOpen_lt continuous_const hF).inter (isOpen_lt hF continuous_const)

theorem needleInterior_convex {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    (c : RealCoords n→ℝ) : Convex ℝ (needleInterior μ c) := by
  apply convex_iff_ordConnected.mpr
  refine ⟨?_⟩
  intro x hx y hy z hz
  exact ⟨hx.1.trans_le (needleCDF_mono c hz.1),(needleCDF_mono c hz.2).trans_lt hy.2⟩

theorem needleCDF_power_concave {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c) :
    ConcaveOn ℝ (needleInterior μ c) (fun x=>(needleCDF μ c x)^σ) := by
  refine ⟨needleInterior_convex c,?_⟩
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl|ha
  · have hb' : b=1 := by linarith
    simp [hb']
  rcases eq_or_lt_of_le hb with rfl|hb
  · have ha' : a=1 := by linarith
    simp [ha']
  let A := {z | c z≤x}
  let B := {z | c z≤y}
  let C := {z | c z≤a*x+b*y}
  have hA : MeasurableSet A := measurableSet_le hc.measurable measurable_const
  have hB : MeasurableSet B := measurableSet_le hc.measurable measurable_const
  have hC : MeasurableSet C := measurableSet_le hc.measurable measurable_const
  have hAp : 0<μ.real A := by simpa [needleCDF,halfspaceMass,A] using hx.1
  have hBp : 0<μ.real B := by simpa [needleCDF,halfspaceMass,B] using hy.1
  have hsub : (1-b)•A+b•B⊆C := by
    intro z hz
    obtain ⟨X,hX,Y,hY,rfl⟩ := mem_add.mp hz
    obtain ⟨X,hX',rfl⟩ := mem_smul_set.mp hX
    obtain ⟨Y,hY',rfl⟩ := mem_smul_set.mp hY
    change c ((1-b)•X+b•Y)≤a*x+b*y
    rw [hAff,show 1-b=a by linarith]
    exact add_le_add (mul_le_mul_of_nonneg_left hX' ha.le) (mul_le_mul_of_nonneg_left hY' hb.le)
  have H := hμ A B C hA hB hC hAp hBp b hb (by linarith) hsub
  rw [show 1-b=a by linarith] at H
  simpa [needleCDF,halfspaceMass,A,B,C,smul_eq_mul] using H

theorem needleCDF_exists_value {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {c : RealCoords n→ℝ} (hc : Measurable c) (hnull : ∀ t,μ {x | c x=t}=0)
    (hbd : ∃ R,∀ᵐ x ∂μ, |c x|≤R) {u : ℝ} (hu : 0≤u) (hu1 : u≤1) :
    ∃ x,needleCDF μ c x=u := by
  obtain ⟨R,hR⟩ := hbd
  let R':=|R|+1
  have hR' : 0<R' := by dsimp [R']; positivity
  have hF : Continuous (needleCDF μ c) := affine_cdf_continuous hc hnull
  have hlo : needleCDF μ c (-R')=0 := halfspaceMass_eq_zero_of_ae
    (hR.mono fun x hx=>by have H := (abs_le.mp hx).1; dsimp [R']; linarith [le_abs_self R])
  have hhi : needleCDF μ c R'=1 := by
    change halfspaceMass μ univ c R'=1
    rw [halfspaceMass_eq_mass_of_ae (hR.mono fun x hx=>by
      have H := (abs_le.mp hx).2
      dsimp [R']; linarith [le_abs_self R]),measureReal_univ_eq_one]
  have H := intermediate_value_Icc (show -R'≤R' by linarith) hF.continuousOn
  rw [hlo,hhi] at H
  obtain ⟨x,hx,hxu⟩ := H ⟨hu,hu1⟩
  exact ⟨x,hxu⟩

theorem needleInterior_nonempty {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {c : RealCoords n→ℝ} (hc : Measurable c) (hnull : ∀ t,μ {x | c x=t}=0)
    (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R) : (needleInterior μ c).Nonempty := by
  obtain ⟨x,hx⟩ := needleCDF_exists_value hc hnull hbd (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  refine ⟨x,?_⟩
  change 0<needleCDF μ c x∧needleCDF μ c x<1
  rw [hx]
  norm_num

theorem needleDensity_rightDeriv_positive {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {x : ℝ} (hx : x∈needleInterior μ c) :
    0<needleDensity μ c x∧HasDerivWithinAt (needleCDF μ c) (needleDensity μ c x) (Ioi x) x := by
  let F := needleCDF μ c
  let I := needleInterior μ c
  let G : ℝ→ℝ := fun z=>(F z)^σ
  have hI : IsOpen I := needleInterior_open hc.measurable hnull
  have hG : ConcaveOn ℝ I G := needleCDF_power_concave hμ hc hAff
  have hxI : x∈interior I := by rwa [hI.interior_eq]
  have hder := hG.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hxI
  let g:=-derivWithin (-G) (Ioi x) x
  have hdG : HasDerivWithinAt G g (Ioi x) x := by
    simpa [g] using hder.neg
  obtain ⟨y,hy⟩ := needleCDF_exists_value hc.measurable hnull hbd
    (show 0≤(F x+1)/2 by linarith [hx.1]) (show (F x+1)/2≤1 by linarith [hx.2])
  have hxy : x<y := by
    apply lt_of_not_ge
    intro h
    have H := needleCDF_mono (μ:=μ) c h
    change F y≤F x at H
    change F y=(F x+1)/2 at hy
    linarith [hx.2]
  have hyI : y∈I := by
    change 0<F y∧F y<1
    change F y=(F x+1)/2 at hy
    rw [hy]
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hGxy : G x<G y := by
    apply Real.rpow_lt_rpow hx.1.le _ hσ
    change F x<F y
    change F y=(F x+1)/2 at hy
    linarith [hx.2]
  have hgslope := hG.neg.rightDeriv_le_slope_of_mem_interior hxI hyI hxy
  rw [slope_def_field] at hgslope
  change derivWithin (-G) (Ioi x) x≤(-G y-(-G x))/(y-x) at hgslope
  have hg : 0<g := by
    have H : (-G y-(-G x))/(y-x)<0 := div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hxy)
    dsimp [g]
    linarith
  have hGpos : 0<G x := Real.rpow_pos_of_pos hx.1 σ
  have hInv := (Real.hasDerivAt_rpow_const (p:=1/σ) (Or.inl hGpos.ne')).comp_hasDerivWithinAt x hdG
  have he : (fun z=>(G z)^(1/σ))=F := by
    funext z
    unfold G
    rw [←Real.rpow_mul (needleCDF_nonneg μ c z),show σ*(1/σ)=1 by field_simp,Real.rpow_one]
  change HasDerivWithinAt (fun z=>(G z)^(1/σ)) ((1/σ)*(G x)^(1/σ-1)*g) (Ioi x) x at hInv
  rw [he] at hInv
  have hd : needleDensity μ c x=(1/σ)*(G x)^(1/σ-1)*g :=
    hInv.derivWithin (uniqueDiffWithinAt_Ioi x)
  have hpos : 0<needleDensity μ c x := by
    rw [hd]
    exact mul_pos (mul_pos (one_div_pos.mpr hσ) (Real.rpow_pos_of_pos hGpos _)) hg
  exact ⟨hpos,by rwa [hd]⟩

theorem needleCDF_interval_difference {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Measurable c)
    {a b : ℝ} (hab : a≤b) :
    μ.real {x | a<c x∧c x≤b}=needleCDF μ c b-needleCDF μ c a := by
  let A := {x | c x≤a}
  let B := {x | a<c x∧c x≤b}
  let C := {x | c x≤b}
  have hB : MeasurableSet B := (measurableSet_lt measurable_const hc).inter
    (measurableSet_le hc measurable_const)
  have hdis : Disjoint A B := disjoint_left.mpr fun x hx hy=>not_le_of_gt hy.1 hx
  have he : A∪B=C := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact hx.trans hab
      · exact hx.2
    · intro hx
      rcases le_or_gt (c x) a with h|h
      · exact Or.inl h
      · exact Or.inr ⟨h,hx⟩
  have h := measureReal_union (μ:=μ) hdis hB
  rw [he] at h
  change μ.real B=needleCDF μ c b-needleCDF μ c a
  have hAeq : μ.real A=needleCDF μ c a := by simp [needleCDF,halfspaceMass,A]
  have hCeq : μ.real C=needleCDF μ c b := by simp [needleCDF,halfspaceMass,C]
  rw [hAeq,hCeq] at h
  linarith

def needleScaledMass {n : ℕ} (μ : Measure (RealCoords n)) (c : RealCoords n→ℝ)
    (x l h : ℝ) : ℝ := μ.real {z | x<c z∧c z≤x+l*h}/h

theorem needleScaledMass_tendsto {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {c : RealCoords n→ℝ} (hc : Measurable c)
    {x l : ℝ} (hl : 0<l)
    (hd : HasDerivWithinAt (needleCDF μ c) (needleDensity μ c x) (Ioi x) x) :
    Tendsto (needleScaledMass μ c x l) (𝓝[>] (0:ℝ)) (𝓝 (needleDensity μ c x*l)) := by
  let v : ℝ→ℝ := fun h=>x+l*h
  have hv0 : v 0=x := by simp [v]
  have hv : HasDerivWithinAt v l (Ioi 0) 0 := by
    have H := ((hasDerivAt_id (0:ℝ)).const_mul l).const_add x
    simpa [v] using H.hasDerivWithinAt (s:=Ioi (0:ℝ))
  have hd' : HasDerivWithinAt (needleCDF μ c) (needleDensity μ c x) (Ioi x) (v 0) := by rwa [hv0]
  have hm : MapsTo v (Ioi 0) (Ioi x) := by
    intro t ht
    change x<x+l*t
    nlinarith [mul_pos hl (show 0<t from ht)]
  have H := hd'.comp (0:ℝ) hv hm
  rw [hasDerivWithinAt_iff_tendsto_slope,show Ioi (0:ℝ)\{0}=Ioi 0 by ext t; simp] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  unfold needleScaledMass
  rw [needleCDF_interval_difference hc (show x≤x+l*t by nlinarith [mul_pos hl ht'])]
  rw [slope_def_field]
  simp [v]

/-- Taking actual unequal-width shrinking intervals gives the exact
weighted power inequality for the true right-hand density. -/
theorem needleDensity_weighted_width {n : ℕ} {μ : Measure (RealCoords n)}
    [IsProbabilityMeasure μ] {σ : ℝ} (hσ : 0<σ) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {x y s l m : ℝ} (hx : x∈needleInterior μ c) (hy : y∈needleInterior μ c)
    (hs : 0<s) (hs1 : s<1) (hl : 0<l) (hm : 0<m) :
    (1-s)*(needleDensity μ c x*l)^σ+s*(needleDensity μ c y*m)^σ≤
      (needleDensity μ c ((1-s)*x+s*y)*((1-s)*l+s*m))^σ := by
  let z := (1-s)*x+s*y
  let L := (1-s)*l+s*m
  have hL : 0<L := add_pos (mul_pos (sub_pos.mpr hs1) hl) (mul_pos hs hm)
  have hz : z∈needleInterior μ c :=
    (needleInterior_convex c) hx hy (sub_nonneg.mpr hs1.le) hs.le (by ring)
  obtain ⟨hpx,hdx⟩ := needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hx
  obtain ⟨hpy,hdy⟩ := needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hy
  obtain ⟨hpz,hdz⟩ := needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hz
  have hxlim := needleScaledMass_tendsto hc.measurable hl hdx
  have hylim := needleScaledMass_tendsto hc.measurable hm hdy
  have hzlim := needleScaledMass_tendsto hc.measurable hL hdz
  have heX := hxlim.eventually (Ioi_mem_nhds (mul_pos hpx hl))
  have heY := hylim.eventually (Ioi_mem_nhds (mul_pos hpy hm))
  have heZ := hzlim.eventually (Ioi_mem_nhds (mul_pos hpz hL))
  have hl1 := (Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp hxlim
  have hl2 := (Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp hylim
  have hl3 := (Real.continuous_rpow_const hσ.le).continuousAt.tendsto.comp hzlim
  have hl := ((tendsto_const_nhds (x:=1-s)).mul hl1).add ((tendsto_const_nhds (x:=s)).mul hl2)
  apply le_of_tendsto_of_tendsto hl hl3
  filter_upwards [heX,heY,heZ,self_mem_nhdsWithin] with h hX hY hZ hh
  have hh' : 0<h := hh
  let A := {v | x<c v∧c v≤x+l*h}
  let B := {v | y<c v∧c v≤y+m*h}
  let C := {v | z<c v∧c v≤z+L*h}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)
  have hB : MeasurableSet B := (measurableSet_lt measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)
  have hC : MeasurableSet C := (measurableSet_lt measurable_const hc.measurable).inter
    (measurableSet_le hc.measurable measurable_const)
  have hAp : 0<μ.real A := by
    change 0<μ.real A/h at hX
    exact (div_pos_iff.mp hX).resolve_right (fun hx=>not_lt_of_ge hh'.le hx.2) |>.1
  have hBp : 0<μ.real B := by
    change 0<μ.real B/h at hY
    exact (div_pos_iff.mp hY).resolve_right (fun hx=>not_lt_of_ge hh'.le hx.2) |>.1
  have hsub : (1-s)•A+s•B⊆C := by
    intro v hv
    obtain ⟨X,hX',Y,hY',rfl⟩ := mem_add.mp hv
    obtain ⟨X,hX'',rfl⟩ := mem_smul_set.mp hX'
    obtain ⟨Y,hY'',rfl⟩ := mem_smul_set.mp hY'
    change z<c ((1-s)•X+s•Y)∧c ((1-s)•X+s•Y)≤z+L*h
    rw [hAff]
    constructor
    · dsimp [z]
      exact add_lt_add (mul_lt_mul_of_pos_left hX''.1 (sub_pos.mpr hs1)) (mul_lt_mul_of_pos_left hY''.1 hs)
    · have H1 := mul_le_mul_of_nonneg_left hX''.2 (sub_nonneg.mpr hs1.le)
      have H2 := mul_le_mul_of_nonneg_left hY''.2 hs.le
      dsimp [z,L]
      nlinarith
  have H := hμ A B C hA hB hC hAp hBp s hs hs1 hsub
  change (1-s)*(μ.real A/h)^σ+s*(μ.real B/h)^σ≤(μ.real C/h)^σ
  rw [Real.div_rpow measureReal_nonneg hh'.le,Real.div_rpow measureReal_nonneg hh'.le,
    Real.div_rpow measureReal_nonneg hh'.le]
  have H' := div_le_div_of_nonneg_right H (Real.rpow_nonneg hh'.le σ)
  convert H' using 1 <;> ring

theorem needleDensity_power_concave {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R) :
    ConcaveOn ℝ (needleInterior μ c) (fun x=>(needleDensity μ c x)^(σ/(1-σ))) := by
  let γ := σ/(1-σ)
  have hγ : 0<γ := div_pos hσ (sub_pos.mpr hσ1)
  refine ⟨needleInterior_convex c,?_⟩
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl|ha
  · have he : b=1 := by linarith
    simp [he]
  rcases eq_or_lt_of_le hb with rfl|hb
  · have he : a=1 := by linarith
    simp [he]
  let z:=a*x+b*y
  have hb1 : b<1 := by linarith
  have ha' : 1-b=a := by linarith
  have hz : z∈needleInterior μ c := (needleInterior_convex c) hx hy ha.le hb.le hab
  let p := needleDensity μ c
  have hpx := (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hx).1
  have hpy := (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hy).1
  have hpz := (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hz).1
  let l:=p x^γ
  let m:=p y^γ
  have hl : 0<l := Real.rpow_pos_of_pos hpx _
  have hm : 0<m := Real.rpow_pos_of_pos hpy _
  have H := needleDensity_weighted_width hσ hμ hc hAff hnull hbd hx hy hb hb1 hl hm
  rw [ha'] at H
  change a*(p x*l)^σ+b*(p y*m)^σ≤(p z*(a*l+b*m))^σ at H
  have heγ : (1+γ)*σ=γ := by
    unfold γ
    have hne : 1-σ≠0 := by linarith
    field_simp
    <;> ring
  have he1 : (p x*l)^σ=l := by
    unfold l
    calc
      (p x*(p x)^γ)^σ=((p x)^(1+γ))^σ := by rw [Real.rpow_add hpx,Real.rpow_one]
      _=(p x)^γ := by rw [←Real.rpow_mul hpx.le,heγ]
  have he2 : (p y*m)^σ=m := by
    unfold m
    calc
      (p y*(p y)^γ)^σ=((p y)^(1+γ))^σ := by rw [Real.rpow_add hpy,Real.rpow_one]
      _=(p y)^γ := by rw [←Real.rpow_mul hpy.le,heγ]
  rw [he1,he2] at H
  let L := a*l+b*m
  have hL : 0<L := add_pos (mul_pos ha hl) (mul_pos hb hm)
  change L≤(p z*L)^σ at H
  rw [Real.mul_rpow hpz.le hL.le] at H
  have HH := (div_le_iff₀ (Real.rpow_pos_of_pos hL σ)).2 H
  have he : L/L^σ=L^(1-σ) := by
    rw [Real.rpow_sub hL,Real.rpow_one]
  rw [he] at HH
  have H' := Real.rpow_le_rpow (Real.rpow_nonneg hL.le _) HH
    (one_div_nonneg.mpr (sub_nonneg.mpr hσ1.le))
  rw [←Real.rpow_mul hL.le,←Real.rpow_mul hpz.le,
    show (1-σ)*(1/(1-σ))=1 by field_simp [show 1-σ≠0 by linarith],Real.rpow_one,
    show σ*(1/(1-σ))=γ by unfold γ; ring] at H'
  exact H'

theorem needleDensity_continuousOn {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R) :
    ContinuousOn (needleDensity μ c) (needleInterior μ c) := by
  let γ:=σ/(1-σ)
  have hγ : 0<γ := div_pos hσ (sub_pos.mpr hσ1)
  have hcont : ContinuousOn (fun x=>(needleDensity μ c x)^γ) (needleInterior μ c) :=
    (needleDensity_power_concave hσ hσ1 hμ hc hAff hnull hbd).continuousOn
      (needleInterior_open hc.measurable hnull)
  have H := (Real.continuous_rpow_const (one_div_nonneg.mpr hγ.le)).comp_continuousOn hcont
  apply H.congr
  intro x hx
  have hp := (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd hx).1
  change needleDensity μ c x=(needleDensity μ c x^γ)^(1/γ)
  rw [←Real.rpow_mul hp.le,show γ*(1/γ)=1 by field_simp,Real.rpow_one]


theorem needleDensity_interval_integral {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {a b : ℝ} (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) (hab : a≤b) :
    ∫ x in a..b,needleDensity μ c x=needleCDF μ c b-needleCDF μ c a := by
  have hI : Icc a b⊆needleInterior μ c := (needleInterior_convex c).ordConnected.out ha hb
  have hcont : ContinuousOn (needleCDF μ c) (Icc a b) :=
    (affine_cdf_continuous hc.measurable hnull).continuousOn
  have hpc := (needleDensity_continuousOn hσ hσ1 hμ hc hAff hnull hbd).mono hI
  have hpc' : ContinuousOn (needleDensity μ c) (uIcc a b) := by rwa [uIcc_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hcont
    (fun x hx=>(needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd (hI (Ioo_subset_Icc_self hx))).2)
    hpc'.intervalIntegrable

theorem needleDensity_interval_measure {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {a b : ℝ} (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) (hab : a≤b) :
    (μ.map c) (Ioc a b)=ENNReal.ofReal (∫ x in a..b,needleDensity μ c x) := by
  rw [needleDensity_interval_integral hσ hσ1 hμ hc hAff hnull hbd ha hb hab,
    ←needleCDF_interval_difference hc.measurable hab,
    Measure.map_apply hc.measurable measurableSet_Ioc,
    measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rfl

def needleCutDensity {n : ℕ} (μ : Measure (RealCoords n)) (c : RealCoords n→ℝ) (a b : ℝ) : ℝ→ℝ :=
  (Icc a b).indicator (needleDensity μ c)

theorem needleCutDensity_measurable {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {a b : ℝ} (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) :
    Measurable (needleCutDensity μ c a b) := by
  classical
  have hI : Icc a b⊆needleInterior μ c := (needleInterior_convex c).ordConnected.out ha hb
  have H := ((needleDensity_continuousOn hσ hσ1 hμ hc hAff hnull hbd).mono hI).measurable_piecewise
    continuous_zero.continuousOn measurableSet_Icc
  convert H using 1
  funext x
  by_cases hx : x∈Icc a b <;> simp [needleCutDensity,Set.piecewise,hx]

theorem needleCutDensity_nonneg {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {a b : ℝ} (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) :
    ∀ x,0≤needleCutDensity μ c a b x := by
  have hI : Icc a b⊆needleInterior μ c := (needleInterior_convex c).ordConnected.out ha hb
  intro x
  unfold needleCutDensity
  by_cases hx : x∈Icc a b
  · rw [indicator_of_mem hx]
    exact (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd (hI hx)).1.le
  · rw [indicator_of_notMem hx]

theorem needleCutDensity_restricted_measure {n : ℕ} {μ : Measure (RealCoords n)} [IsProbabilityMeasure μ]
    {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1) (hμ : PowerConcaveMeasure σ μ)
    {c : RealCoords n→ℝ} (hc : Continuous c) (hAff : IsActualAffine c)
    (hnull : ∀ t,μ {x | c x=t}=0) (hbd : ∃ R,∀ᵐ x ∂μ,|c x|≤R)
    {a b : ℝ} (ha : a∈needleInterior μ c) (hb : b∈needleInterior μ c) (hab : a≤b) :
    realDensityLaw (needleCutDensity μ c a b)=(μ.map c).restrict (Icc a b) := by
  let ν := μ.map c
  let w := needleCutDensity μ c a b
  let p := needleDensity μ c
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hc.measurable.aemeasurable
  have hI : Icc a b⊆needleInterior μ c := (needleInterior_convex c).ordConnected.out ha hb
  have hw := needleCutDensity_measurable hσ hσ1 hμ hc hAff hnull hbd ha hb
  have hp := (needleDensity_continuousOn hσ hσ1 hμ hc hAff hnull hbd).mono hI
  have hnon : ∀ x∈Icc a b,0≤p x := fun x hx=>
    (needleDensity_rightDeriv_positive hσ hμ hc hAff hnull hbd (hI hx)).1.le
  have hνa : ν {a}=0 := by
    rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]
    exact hnull a
  have hνatom : ∀ t, ν {t}=0 := by
    intro t
    rw [Measure.map_apply hc.measurable (measurableSet_singleton _)]
    exact hnull t
  have hprefix : ∀ t∈Icc a b, (ν.restrict (Icc a b)) (Iic t)=realDensityLaw w (Iic t) := by
    intro t ht
    have hIcc : Iic t∩Icc a b=Icc a t := by
      ext x
      constructor
      · rintro ⟨hx,hx'⟩
        exact ⟨hx'.1,hx⟩
      · intro hx
        exact ⟨hx.2,hx.1,hx.2.trans ht.2⟩
    rw [Measure.restrict_apply measurableSet_Iic,hIcc,realDensityLaw_apply hw measurableSet_Iic]
    have hdiff : Ioc a t=Icc a t\{a} := by
      ext x
      constructor
      · intro hx
        exact ⟨⟨hx.1.le,hx.2⟩,fun h=>ne_of_gt hx.1 h⟩
      · rintro ⟨hx,hne⟩
        exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hne),hx.2⟩
    have hνdiff : ν (Ioc a t)=ν (Icc a t) := by
      apply measure_congr
      filter_upwards [measure_zero_iff_ae_notMem.mp hνa] with x hxa
      exact propext ⟨fun hx=>⟨hx.1.le,hx.2⟩,fun hx=>⟨lt_of_le_of_ne hx.1 (Ne.symm hxa),hx.2⟩⟩
    have H := needleDensity_interval_measure hσ hσ1 hμ hc hAff hnull hbd ha (hI ht) ht.1
    rw [hνdiff] at H
    rw [H,intervalIntegral.integral_of_le ht.1]
    have hpc : ContinuousOn p (Icc a t) := hp.mono (fun x hx=>⟨hx.1,hx.2.trans ht.2⟩)
    have hpi : IntegrableOn p (Ioc a t) :=
      by
        have hh : ContinuousOn p (uIcc a t) := by rwa [uIcc_of_le ht.1]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).1 hh.intervalIntegrable
    rw [ofReal_integral_eq_lintegral_ofReal hpi
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx=>hnon x ⟨hx.1.le,hx.2.trans ht.2⟩)]
    rw [←lintegral_indicator measurableSet_Ioc,←lintegral_indicator measurableSet_Iic]
    apply lintegral_congr_ae
    filter_upwards [measure_zero_iff_ae_notMem.mp (measure_singleton a : volume {a}=0)] with x hxa
    by_cases hx : x∈Ioc a t
    · have hxI : x∈Icc a b := ⟨hx.1.le,hx.2.trans ht.2⟩
      rw [indicator_of_mem hx,indicator_of_mem (show x∈Iic t from hx.2)]
      change ENNReal.ofReal (p x)=ENNReal.ofReal (needleCutDensity μ c a b x)
      rw [needleCutDensity,indicator_of_mem hxI]
    · rw [indicator_of_notMem hx]
      by_cases hxt : x∈Iic t
      swap
      · rw [indicator_of_notMem hxt]
      · have hxI : x∉Icc a b := fun h=>hx ⟨lt_of_le_of_ne h.1 (Ne.symm hxa),hxt⟩
        rw [indicator_of_mem hxt]
        change 0=ENNReal.ofReal (needleCutDensity μ c a b x)
        rw [needleCutDensity,indicator_of_notMem hxI,ENNReal.ofReal_zero]
  symm
  apply Measure.ext_of_Iic
  intro t
  rcases lt_or_ge t a with ht|hat
  · have h0 : Iic t∩Icc a b=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact not_le_of_gt ht (hx.2.1.trans hx.1)
    rw [Measure.restrict_apply measurableSet_Iic,h0,measure_empty,
      realDensityLaw_eq_const_on hw measurableSet_Iic (c:=0) (fun x hx=>by
        unfold needleCutDensity
        exact indicator_of_notMem (fun h=>not_le_of_gt ht (h.1.trans hx)) _)]
    simp
  rcases le_total t b with htb|hbt
  · exact hprefix t ⟨hat,htb⟩
  · have he : Iic t∩Icc a b=Iic b∩Icc a b := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.2.2,hx.2⟩
      · intro hx
        exact ⟨hx.1.trans hbt,hx.2⟩
    rw [Measure.restrict_apply measurableSet_Iic,he,←Measure.restrict_apply measurableSet_Iic]
    rw [hprefix b ⟨hab,le_rfl⟩]
    have H : realDensityLaw w (Iic t)=realDensityLaw w (Iic b) := by
      have H' := realDensityLaw_restrict_zero_outside hw measurableSet_Iic measurableSet_Iic
        (A:=Iic t) (J:=Iic b) (fun x hx=>by
          unfold needleCutDensity
          exact indicator_of_notMem (fun h=>hx.2 h.2) _)
      rw [inter_eq_right.mpr (fun _ hx=>hx.trans hbt)] at H'
      exact H'
    rw [H]


end
end R193.Actual
