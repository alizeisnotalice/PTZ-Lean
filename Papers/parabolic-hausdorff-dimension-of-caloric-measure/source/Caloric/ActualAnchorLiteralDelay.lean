import Caloric.ActualAnchorTrial

/-! Draft complete literal anchor delay inequality for any nonempty
compact one-dimensional spatial set, both directions of time, arbitrary
finite or infinite list of separated clocks. Finite physical targets
are enlarged relative to the infinite completion. The Laplace defect
equal to one at infinite exit also yields actual almost-sure finiteness.
-/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric

theorem actual_exitTime_domain_mono {n : ℕ} {c : Clock} {Ω Ω' : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hsub : Ω⊆Ω') (z : SpaceTime n) (p : SpatialPath n) :
    exitTime c Ω z p≤exitTime c Ω' z p := by
  by_cases h:exitTime c Ω' z p=⊤
  · rw [h];exact le_top
  · have hHit := (exitTime_isLeast hΩ' h).1
    have hIn : (exitTime c Ω' z p).toNNReal∈hitTimes c Ω z p := fun h=>hHit (hsub h)
    have hh := (exitTime_le_iff_hit hΩ z p (exitTime c Ω' z p).toNNReal).2 ⟨_,le_rfl,hIn⟩
    simpa [ENNReal.coe_toNNReal h] using hh

theorem actualExpectedDefect_domain_mono {n : ℕ} {c : Clock} {Ω Ω' : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hsub : Ω⊆Ω') (H : ℝ) (z : SpaceTime n) :
    actualExpectedDefect c Ω H z≤actualExpectedDefect c Ω' H z :=
  integral_mono (actualDefect_integrable (c:=c) hΩ H z) (actualDefect_integrable (c:=c) hΩ' H z)
    (fun p=>laplaceDefect_mono H (actual_exitTime_domain_mono hΩ hΩ' hsub z p))

theorem scalar_space_one_dist (x y : Spatial 1) : dist x y=|x 0-y 0| := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_one,Real.norm_eq_abs,sq_abs,Real.sqrt_sq_eq_abs]

/-- Every literal complete/finite common closed time target on a
compact spatial set, whose single-point fibers contain the original
infinite-window construction. The input geometric hypothesis permits
finite lists by adding arbitrary separated clocks; the return law is
still the actual first hit of the larger target. -/
theorem actual_anchor_delay_of_fibers {K : ℕ} (hK : 16≤K) (c : Clock)
    {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C : Set (Spatial 1)} (hC : IsCompact C) (hCn : C.Nonempty)
    {E : Set (SpaceTime 1)} (hE : IsClosed E)
    (hFib : ∀ x∈C,physicalAnchorTarget (2*K) a u x⊆E)
    (z : SpaceTime 1) {H : ℝ} (hH : 0<H) :
    actualExpectedDefect c Eᶜ H z≤min 1 (65536*(√(a:ℝ)+infDist z.1 C)/H) := by
  have hΩ := hE.isOpen_compl
  obtain ⟨x,hx,hxDist⟩ := hC.exists_isMinOn hCn
    (continuous_const.dist continuous_id).continuousOn (f:=fun y=>dist z.1 y)
  have hNearest : dist z.1 x=infDist z.1 C := by
    apply le_antisymm ((le_infDist hCn).mpr (fun _ hy=>hxDist hy)) (infDist_le_dist_of_mem hx)
  let R := physicalAnchorTarget (2*K) a u x
  have hR := (physicalAnchorTarget_closed (2*K) a u x).isOpen_compl
  have h1 := actualExpectedDefect_domain_mono (c:=c) hΩ hR (compl_subset_compl.mpr (hFib x hx)) H z
  have h2 := actual_defect_from_anchor_sup (c:=c) hR x hH z
  have h3 := actual_anchor_sup_defect hK c ha u x hSep hH
  rw [←scalar_space_one_dist, hNearest] at h2
  let L := √(a:ℝ)
  have hL : 0<L := Real.sqrt_pos.2 ha
  have hL2 : L^2=(a:ℝ) := Real.sq_sqrt a.coe_nonneg
  have hD : 0 ≤ infDist z.1 C := infDist_nonneg
  have hu := (actualExpectedDefect_mem_Icc (c:=c) hΩ H z).2
  refine le_min hu ?_
  by_cases hHL:L≤H
  · have hBound : actualExpectedDefect c Eᶜ H z≤
        infDist z.1 C/H+4096*(5*(a:ℝ)/H^2+4*L/H) :=
      h1.trans (h2.trans (add_le_add (le_refl _) h3))
    have hRatio : (a:ℝ)/H^2≤L/H := by
      rw [←hL2]
      have hA : L^2≤L*H := by nlinarith
      apply (div_le_div_iff₀ (sq_pos_of_pos hH) hH).2
      nlinarith [mul_le_mul_of_nonneg_right hA hH.le]
    apply hBound.trans
    apply (le_div_iff₀ hH).2
    have h0 := mul_le_mul_of_nonneg_right hRatio hH.le
    field_simp [hH.ne'] at h0 ⊢
    nlinarith
  · have hLH : H<L := lt_of_not_ge hHL
    apply hu.trans
    apply (le_div_iff₀ hH).2
    nlinarith

def compactAbsorbingTarget (C : Set (Spatial 1)) (B : ℕ) (a : ℝ)
    (u : ℕ→ℤ→ℝ) (N : Option ℕ) : Set (SpaceTime 1) :=
  {z | z.1∈C ∧ ∀ k, (match N with | none=>True | some j=>k<j) →
    timeValue z.2∉clockOpenWindows (a*anchorRad B k) (u k)}

theorem compactAbsorbingTarget_closed {C : Set (Spatial 1)} (hC : IsClosed C)
    (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (N : Option ℕ) :
    IsClosed (compactAbsorbingTarget C B a u N) := by
  let I : Set ℕ := {k|match N with | none=>True | some j=>k<j}
  have he : compactAbsorbingTarget C B a u N=Prod.fst ⁻¹' C ∩
      ⋂ k∈I,(fun z : SpaceTime 1=>timeValue z.2) ⁻¹'
        (clockOpenWindows (a*anchorRad B k) (u k))ᶜ := by
    ext z
    cases N <;> simp [compactAbsorbingTarget,I]
  rw [he]
  exact (hC.preimage continuous_fst).inter (isClosed_iInter fun k=>isClosed_iInter
    (fun _=>(clockOpenWindows_open _ _).isClosed_compl.preimage
      (continuous_timeValue.comp continuous_snd)))

theorem compactAbsorbingTarget_contains_fiber {C : Set (Spatial 1)} {x : Spatial 1}
    (hx : x∈C) (B : ℕ) (a : ℝ) (u : ℕ→ℤ→ℝ) (N : Option ℕ) :
    physicalAnchorTarget B a u x⊆compactAbsorbingTarget C B a u N := by
  rintro z ⟨h,zGood⟩
  exact ⟨h.symm ▸ hx,fun k _=>zGood k⟩

/-- Exact Eq. (laplace) in Lemma 5 for separated scales a/B^k,
finite or infinite list, either orientation, arbitrary nonempty
compact spatial target. -/
theorem actual_literal_anchor_delay {K : ℕ} (hK : 16≤K) (c : Clock)
    {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C : Set (Spatial 1)} (hC : IsCompact C) (hCn : C.Nonempty)
    (N : Option ℕ) (z : SpaceTime 1) {H : ℝ} (hH : 0<H) :
    actualExpectedDefect c (compactAbsorbingTarget C (2*K) a u N)ᶜ H z≤
      min 1 (65536*(√(a:ℝ)+infDist z.1 C)/H) :=
  actual_anchor_delay_of_fibers hK c ha u hSep hC hCn
    (compactAbsorbingTarget_closed hC.isClosed (2*K) a u N)
    (fun _ hx=>compactAbsorbingTarget_contains_fiber hx (2*K) a u N) z hH

theorem actual_literal_anchor_hit {K : ℕ} (hK : 16≤K) (c : Clock)
    {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C : Set (Spatial 1)} (hC : IsCompact C) {x : Spatial 1} (hx : x∈C)
    (N : Option ℕ) (T : ℝ) :
    (1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p | exitTime c (compactAbsorbingTarget C (2*K) a u N)ᶜ (x,timeMake T) p≤
        (5:ℝ≥0∞)*(a:ℝ≥0∞)} := by
  apply (actual_scaled_anchor_hit hK c T ha u x hSep).trans
  apply measure_mono
  intro p hp
  exact (actual_exitTime_domain_mono (compactAbsorbingTarget_closed hC.isClosed (2*K) a u N).isOpen_compl
    (physicalAnchorTarget_closed (2*K) a u x).isOpen_compl
    (compl_subset_compl.mpr (compactAbsorbingTarget_contains_fiber hx (2*K) a u N)) _ p).trans hp

theorem actual_defect_ge_infinite_mass {n : ℕ} {c : Clock} {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (H : ℝ) (z : SpaceTime n) :
    (wienerMeasure n).real {p|exitTime c Ω z p=⊤}≤actualExpectedDefect c Ω H z := by
  let P := wienerMeasure n
  let S := {p|exitTime c Ω z p=⊤}
  have hS : MeasurableSet S := measurableSet_eq_fun (exitTime_measurable hΩ z) measurable_const
  have hI : Integrable (S.indicator (fun _ : SpatialPath n=>(1:ℝ))) P :=
    (integrable_const _).indicator hS
  have h := integral_mono hI (actualDefect_integrable (c:=c) hΩ H z) (fun p=>by
    by_cases hp:p∈S
    · have he : exitTime c Ω z p=⊤ := hp
      simp [hp,laplaceDefect,he]
    · simpa [hp] using laplaceDefect_nonneg H (exitTime c Ω z p))
  rw [integral_indicator hS,integral_const,smul_eq_mul,mul_one] at h
  change ((P.restrict S) univ).toReal≤actualExpectedDefect c Ω H z at h
  rw [Measure.restrict_apply_univ] at h
  exact h

theorem actual_literal_anchor_finite_ae {K : ℕ} (hK : 16≤K) (c : Clock)
    {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (hSep : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C : Set (Spatial 1)} (hC : IsCompact C) (hCn : C.Nonempty)
    (N : Option ℕ) (z : SpaceTime 1) :
    ∀ᵐ p ∂wienerMeasure 1,exitTime c (compactAbsorbingTarget C (2*K) a u N)ᶜ z p≠⊤ := by
  let Ω := (compactAbsorbingTarget C (2*K) a u N)ᶜ
  let P := wienerMeasure 1
  let S := {p|exitTime c Ω z p=⊤}
  have hΩ : IsOpen Ω := (compactAbsorbingTarget_closed hC.isClosed (2*K) a u N).isOpen_compl
  have h : P.real S=0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! hp
    let H := (65536*(√(a:ℝ)+infDist z.1 C)+1)/(P.real S)
    have hNum : 0<65536*(√(a:ℝ)+infDist z.1 C)+1 := by
      have hD : 0 ≤ infDist z.1 C := infDist_nonneg
      positivity
    have hH : 0<H := div_pos hNum hp
    have he := (actual_defect_ge_infinite_mass hΩ H z).trans
      ((actual_literal_anchor_delay hK c ha u hSep hC hCn N z hH).trans (min_le_right _ _))
    change P.real S≤65536*(√(a:ℝ)+infDist z.1 C)/H at he
    have hh := (le_div_iff₀ hH).1 he
    unfold H at hh
    field_simp [hp.ne'] at hh
    nlinarith
  have hm : P S=0 := by
    rw [←ENNReal.ofReal_toReal (measure_ne_top P S)]
    change ENNReal.ofReal (P.real S)=0
    rw [h,ENNReal.ofReal_zero]
  exact ae_iff.mpr (by simpa [S] using hm)

/-- A finite list does not need an assumption on any untested level.
Complete the list by arbitrary properly separated onset sequences;
the physical finite target is unchanged. -/
theorem actual_anchor_finite_list {K N : ℕ} (hK : 16≤K) (c : Clock)
    {a : ℝ≥0} (ha : 0<a) (u : ℕ→ℤ→ℝ)
    (hSep : ∀ k<N,∀ i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C : Set (Spatial 1)} (hC : IsCompact C) (hCn : C.Nonempty) :
    (∀ x∈C,∀ T : ℝ,(1/4096:ℝ≥0∞)≤wienerMeasure 1
      {p|exitTime c (compactAbsorbingTarget C (2*K) a u (some N))ᶜ (x,timeMake T) p≤
        (5:ℝ≥0∞)*(a:ℝ≥0∞)}) ∧
    (∀ z : SpaceTime 1,∀ H>0,actualExpectedDefect c
      (compactAbsorbingTarget C (2*K) a u (some N))ᶜ H z≤
        min 1 (65536*(√(a:ℝ)+infDist z.1 C)/H)) ∧
    (∀ z : SpaceTime 1,∀ᵐ p ∂wienerMeasure 1,
      exitTime c (compactAbsorbingTarget C (2*K) a u (some N))ᶜ z p≠⊤) := by
  let v (k : ℕ) (j : ℤ) := if k<N then u k j else 26*(a:ℝ)*anchorRad (2*K) k*j
  have hSepV : ∀ k i j,i<j→26*(a:ℝ)*anchorRad (2*K) k≤v k j-v k i := by
    intro k i j hij
    by_cases hk:k<N
    · simpa [v,hk] using hSep k hk i j hij
    · simp only [v,hk,if_false]
      have hNat : (1:ℝ)≤(j:ℝ)-i := by exact_mod_cast (show (1:ℤ)≤j-i by omega)
      have hR := mul_le_mul_of_nonneg_left hNat
        (mul_nonneg (by positivity) (anchorRad_pos (by omega : 0<2*K) k).le)
      nlinarith
  have hEq : compactAbsorbingTarget C (2*K) a u (some N)=
      compactAbsorbingTarget C (2*K) a v (some N) := by
    ext z
    constructor <;> intro hz <;> refine ⟨hz.1,?_⟩ <;> intro k hk
    · simpa [v,hk] using hz.2 k hk
    · simpa [v,hk] using hz.2 k hk
  rw [hEq]
  exact ⟨fun x hx T=>actual_literal_anchor_hit hK c ha v hSepV hC hx (some N) T,
    fun z H hH=>actual_literal_anchor_delay hK c ha v hSepV hC hCn (some N) z hH,
    fun z=>actual_literal_anchor_finite_ae hK c ha v hSepV hC hCn (some N) z⟩

end Caloric.Actual
