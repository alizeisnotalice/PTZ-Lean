import AcuteSets.OuterLayer

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric Filter
open scoped InnerProductSpace Pointwise ENNReal Topology BigOperators
variable {n m : ℕ}

def exteriorFraction (C : Set (Point (n+1))) (s : ℝ) :=
  volume.real (outerParallel C s)/volume.real C

theorem outerParallel_zero (C : Set (Point (n+1))) : outerParallel C 0=C := by
  apply Subset.antisymm _ (body_subset_outerParallel C 0)
  rintro x ⟨y,hy,w,⟨z,hz,rfl⟩,rfl⟩
  simpa only [zero_smul,add_zero] using hy

theorem outerParallel_mono {C : Set (Point (n+1))} {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    outerParallel C a⊆outerParallel C b := by
  rcases eq_or_lt_of_le (ha.trans hab) with h|h
  · have ha0 : a=0 := by linarith
    rw [←h,ha0]
  rintro x ⟨y,hy,w,⟨z,hz,rfl⟩,rfl⟩
  refine ⟨y,hy,b • ((a/b) • z),⟨(a/b) • z,?_,rfl⟩,?_⟩
  · rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha h.le)]
    have hzn : ‖z‖≤1 := by simpa only [mem_closedBall,dist_zero_right] using hz
    exact (mul_le_mul_of_nonneg_left hzn (div_nonneg ha h.le)).trans (by rw [mul_one];exact (div_le_one h).mpr hab)
  · rw [smul_smul,show b*(a/b)=a by field_simp]

theorem exteriorFraction_zero (C : Set (Point (n+1))) (hpos : 0<volume.real C) :
    exteriorFraction C 0=1 := by rw [exteriorFraction,outerParallel_zero,div_self hpos.ne']

theorem exteriorFraction_mono {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    {a b : ℝ} (ha : 0≤a) (hab : a≤b) : exteriorFraction C a≤exteriorFraction C b :=
  div_le_div_of_nonneg_right (measureReal_mono (outerParallel_mono ha hab) (outerParallel_compact hC b).measure_ne_top) hpos.le

theorem exteriorFraction_ge_one {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    {s : ℝ} (hs : 0≤s) : 1≤exteriorFraction C s := by
  rw [←exteriorFraction_zero C hpos]
  exact exteriorFraction_mono hC hpos le_rfl hs

theorem exteriorFraction_from_zero {C : Set (Point (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hpos : 0<volume.real C) {s a : ℝ} (hs : 0≤s) (ha : 0<a) (ha1 : a<1) :
    (exteriorFraction C s)^a≤exteriorFraction C (a*s) := by
  let k := (volume.real C)⁻¹
  have hk : 0<k := inv_pos.mpr hpos
  have hBM := outerParallel_BM hC hconv (r:=0) (s:=s) (a:=1-a) (b:=a) le_rfl hs (sub_pos.mpr ha1) ha (by ring)
  rw [mul_zero,zero_add] at hBM
  have hh := mul_le_mul_of_nonneg_left hBM hk.le
  have he : k*((volume.real (outerParallel C 0))^(1-a)*(volume.real (outerParallel C s))^a)=
      (k*volume.real (outerParallel C 0))^(1-a)*(k*volume.real (outerParallel C s))^a := by
    rw [Real.mul_rpow hk.le measureReal_nonneg,Real.mul_rpow hk.le measureReal_nonneg]
    symm
    calc
      _ = (k^(1-a)*k^a)*((volume.real (outerParallel C 0))^(1-a)*(volume.real (outerParallel C s))^a) := by ring
      _ = _ := by rw [←Real.rpow_add_of_nonneg hk.le (sub_nonneg.mpr ha1.le) ha.le,show (1:ℝ)-a+a=1 by ring,Real.rpow_one]
  rw [he] at hh
  have he0 : k*volume.real (outerParallel C 0)=1 := by
    rw [outerParallel_zero]; exact inv_mul_cancel₀ hpos.ne'
  rw [he0,Real.one_rpow,one_mul] at hh
  unfold exteriorFraction
  simpa only [div_eq_mul_inv,mul_comm] using hh

theorem halfspaceBody_convex (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) :
    Convex ℝ (halfspaceBody N b) := by
  intro x hx y hy a c ha hc hac i
  change ⟪N i,a • x+c • y⟫_ℝ≤b i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    _ ≤ a*b i+c*b i := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hc)
    _ = _ := by rw [←add_mul,hac,one_mul]

/-- The independent genuine exterior first-order upper estimate and
Brunn–Minkowski yield V(s)≤exp(s), all s≥0, by secants and a limit. -/
theorem exteriorFraction_exp_bound (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (hpos : 0<volume.real (halfspaceBody N b)) (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {s : ℝ} (hs : 0≤s) :
    exteriorFraction (halfspaceBody N b) s≤Real.exp s := by
  let C := halfspaceBody N b
  let V := exteriorFraction C
  rcases eq_or_lt_of_le hs with h0|hs0
  · rw [←h0,exteriorFraction_zero C hpos,Real.exp_zero]
  let D := fun j=>(∑ i,volume.real (wideFacetBase N b i (B i) (2*radiusEpsilon j)))/volume.real C
  have hlim : Tendsto D atTop (𝓝 1) := by
    have hh := tendsto_finset_sum Finset.univ (fun i _=>wideFacetBase_limit N b hN hC hb hp i (B i) (hB i))
    have hh' := hh.div_const (volume.real C)
    change Tendsto D atTop (𝓝 (facetArea N b B/volume.real C)) at hh'
    rw [hA,div_self hpos.ne'] at hh'
    exact hh'
  have hsmall := radiusEpsilon_limit.eventually_lt_const hs0
  have hineq : ∀ᶠ j in atTop, Real.log (V s)/s≤D j := by
    filter_upwards [hsmall] with j hj
    let e := radiusEpsilon j
    have he : 0<e := radiusEpsilon_pos j
    have hea : 0<e/s := div_pos he hs0
    have hea1 : e/s<1 := (div_lt_one hs0).mpr hj
    have hsV : 0<V s := zero_lt_one.trans_le (exteriorFraction_ge_one hC hpos hs)
    have heV : 0<V e := zero_lt_one.trans_le (exteriorFraction_ge_one hC hpos he.le)
    have hh := exteriorFraction_from_zero hC (halfspaceBody_convex N b) hpos hs hea hea1
    rw [div_mul_cancel₀ _ hs0.ne'] at hh
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hsV (e/s)) hh
    rw [Real.log_rpow hsV] at hlog
    have hlog' : Real.log (V e)≤V e-1 := Real.log_le_sub_one_of_pos heV
    have hlayer := outer_layer_upper N b hN hC hb B hB he.le
    have hve : V e-1≤e*D j := by
      change volume.real (outerParallel C e)/volume.real C-1≤e*((∑ i,volume.real (wideFacetBase N b i (B i) (2*e)))/volume.real C)
      rw [←mul_div_assoc,show volume.real (outerParallel C e)/volume.real C-1=(volume.real (outerParallel C e)-volume.real C)/volume.real C by field_simp [hpos.ne']]
      exact (div_le_div_iff_of_pos_right hpos).mpr (by simpa only [one_mul] using hlayer)
    have ht : e*(Real.log (V s)/s)≤e*D j := by
      calc
        _ = e/s*Real.log (V s) := by ring
        _ ≤ _ := hlog.trans (hlog'.trans hve)
    exact (mul_le_mul_left he).mp ht
  have hlog := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hineq
  have hl := (div_le_iff₀ hs0).mp hlog
  rw [one_mul] at hl
  have hh := Real.exp_le_exp.mpr hl
  rw [Real.exp_log (zero_lt_one.trans_le (exteriorFraction_ge_one hC hpos hs))] at hh
  exact hh

/-- Exact increment bound. It covers all real nonnegative parameters
without a smoothness or Steiner-polynomial assumption. -/
theorem exteriorFraction_increment (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (hpos : 0<volume.real (halfspaceBody N b)) (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {a s : ℝ} (ha : 0≤a) (has : a≤s) :
    exteriorFraction (halfspaceBody N b) s-exteriorFraction (halfspaceBody N b) a≤Real.exp s-Real.exp a := by
  let C := halfspaceBody N b
  let V := exteriorFraction C
  have hs : 0≤s := ha.trans has
  have hAexp := exteriorFraction_exp_bound N b hN hC hb hpos hp B hB hA ha
  have hSexp := exteriorFraction_exp_bound N b hN hC hb hpos hp B hB hA hs
  rcases eq_or_lt_of_le ha with h0|ha0
  · rw [←h0,exteriorFraction_zero C hpos,Real.exp_zero]
    exact sub_le_sub_right hSexp _
  rcases eq_or_lt_of_le has with heq|hstrict
  · rw [heq,sub_self,sub_self]
  have hs0 : 0<s := ha0.trans hstrict
  have hvs : 0<V s := zero_lt_one.trans_le (exteriorFraction_ge_one hC hpos hs)
  have hva : 0<V a := zero_lt_one.trans_le (exteriorFraction_ge_one hC hpos ha)
  have hh := exteriorFraction_from_zero hC (halfspaceBody_convex N b) hpos hs
    (div_pos ha0 hs0) ((div_lt_one hs0).mpr hstrict)
  rw [div_mul_cancel₀ _ hs0.ne'] at hh
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hvs (a/s)) hh
  rw [Real.log_rpow hvs] at hl
  have hla := Real.log_le_log hva hAexp
  rw [Real.log_exp] at hla
  have h1 : Real.log (V s)≤(s/a)*Real.log (V a) := by
    have hz := mul_le_mul_of_nonneg_left hl (div_nonneg hs ha)
    rw [←mul_assoc,show (s/a)*(a/s)=1 by field_simp,one_mul] at hz
    exact hz
  have h2 : Real.log (V s)-Real.log (V a)≤s-a := by
    have h := mul_le_mul_of_nonneg_left hla (div_nonneg (sub_nonneg.mpr has) ha)
    have he : (s-a)/a*a=s-a := div_mul_cancel₀ _ ha0.ne'
    rw [he] at h
    have heq : (s/a)*Real.log (V a)-Real.log (V a)=((s-a)/a)*Real.log (V a) := by field_simp;ring
    calc
      _ ≤ _ := sub_le_sub_right h1 _
      _ = _ := heq
      _ ≤ _ := h
  rw [←Real.log_div hvs.ne' hva.ne'] at h2
  have h3 := Real.exp_le_exp.mpr h2
  rw [Real.exp_log (div_pos hvs hva)] at h3
  have h4 := (div_le_iff₀ hva).mp h3
  have h5 : V s-V a≤V a*(Real.exp (s-a)-1) := by linarith
  have hnon : 0≤Real.exp (s-a)-1 := sub_nonneg.mpr (by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (sub_nonneg.mpr has))
  calc
    _ ≤ V a*(Real.exp (s-a)-1) := h5
    _ ≤ Real.exp a*(Real.exp (s-a)-1) := mul_le_mul_of_nonneg_right hAexp hnon
    _ = _ := by rw [mul_sub,←Real.exp_add,show a+(s-a)=s by ring,mul_one]

end AcuteSets
