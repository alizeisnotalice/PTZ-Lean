import R427.VectorHardy

/-! Low-mass Hardy receiver with the actual two balancing radii retaining
their profile upper bounds. -/
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
lemma first_low_radius {s a : ℝ} (hs : 0<s) (hs1 : s≤1) (ha0 : 0≤a) (ha : a≤s) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ ((a+s*u+u^2)/u)^2 ≤ 9*(a+s^2) ∧ a+s*u+u^2≤3*s := by
  by_cases hz : a=0
  · refine ⟨s/2,by linarith,by linarith,?_⟩
    constructor
    · rw [hz]
      have hh : (0+s*(s/2)+(s/2)^2)/(s/2)=1.5*s := by field_simp [ne_of_gt hs]; ring
      rw [hh]; nlinarith [sq_nonneg s]
    · rw [hz]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  · let u := Real.sqrt a/2
    have hu : 0<u := div_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne ha0 (Ne.symm hz))) (by norm_num)
    have hu1 : u<1 := by
      have h := (Real.sqrt_le_one).mpr (ha.trans hs1)
      dsimp [u]; linarith
    have hh : (a+s*u+u^2)/u=5*u+s := by
      have hsq : a=4*u^2 := by dsimp [u]; nlinarith [Real.sq_sqrt ha0]
      rw [hsq]; field_simp [ne_of_gt hu]; ring
    refine ⟨u,hu,hu1,?_⟩
    have hsq : a=4*u^2 := by dsimp [u]; nlinarith [Real.sq_sqrt ha0]
    constructor
    · rw [hh]; nlinarith [sq_nonneg (u-s)]
    · nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hu1.le)]

lemma second_low_radius {s b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : s≤b) :
    ∃ u : ℝ, 0<u ∧ u<1 ∧ ((s+b*u^2+u^4)/u)^2/s ≤ 9*(b+Real.sqrt s) ∧ s+b*u^2+u^4≤3*s := by
  let v := s^(1/4:ℝ)
  let u0 := min v (Real.sqrt (s/b))
  let u := u0/2
  have hb0 : 0<b := hs.trans_le hb
  have hv0 : 0<v := Real.rpow_pos_of_pos hs _
  have hv1 : v≤1 := Real.rpow_le_one hs.le hs1 (by norm_num)
  have hu0 : 0<u0 := lt_min hv0 (Real.sqrt_pos.mpr (div_pos hs hb0))
  have hu : 0<u := div_pos hu0 (by norm_num)
  have hu1 : u<1 := by have hh : u0≤v := min_le_left _ _; dsimp [u]; linarith
  have hv2 : v^2=Real.sqrt s := by
    dsimp [v]; rw [← Real.rpow_natCast,← Real.rpow_mul hs.le,Real.sqrt_eq_rpow]; norm_num
  have hsqrt : 0<Real.sqrt s := Real.sqrt_pos.mpr hs
  have hterm : u^3/Real.sqrt s ≤ v/8 := by
    apply (div_le_iff₀ hsqrt).mpr
    have hdu : u≤v/2 := by dsimp [u,u0]; linarith [min_le_left v (Real.sqrt (s/b))]
    have h := pow_le_pow_left₀ hu.le hdu 3
    have hv3 : v^3=Real.sqrt s*v := by rw [pow_succ,hv2]
    nlinarith only [h,hv3]
  -- Use the two branches of the balancing radius, each strictly within the disk.
  have hrewrite : ((s+b*u^2+u^4)/u)^2/s =
      (Real.sqrt s/u + b*u/Real.sqrt s + u^3/Real.sqrt s)^2 := by
    have hsq := Real.sq_sqrt hs.le
    have heq : (s+b*u^2+u^4)/(u*Real.sqrt s)=
        Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s := by
      field_simp [ne_of_gt hu,ne_of_gt hsqrt]; nlinarith
    rw [← heq]
    simp only [div_pow,mul_pow,hsq,div_div]
  refine ⟨u,hu,hu1,?_⟩
  constructor
  swap
  · have huv : u≤v := by dsimp [u,u0]; linarith [min_le_left v (Real.sqrt (s/b))]
    have hus : u≤Real.sqrt (s/b) := by dsimp [u,u0]; linarith [min_le_right v (Real.sqrt (s/b)),Real.sqrt_nonneg (s/b)]
    have hB : b*u^2≤s := by
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hus 2) hb0.le
      rw [Real.sq_sqrt (div_nonneg hs.le hb0.le),mul_div_cancel₀ _ (ne_of_gt hb0)] at hh
      exact hh
    have hV : u^4≤s := by
      have hh := pow_le_pow_left₀ hu.le huv 4
      have hv4 : v^4=s := by dsimp [v]; rw [← Real.rpow_natCast,← Real.rpow_mul hs.le]; norm_num
      exact hh.trans_eq hv4
    linarith
  rw [hrewrite]
  have hnon : 0≤Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s := by positivity
  by_cases hbs : b≤Real.sqrt s
  · have hEq : u=v/2 := by
      dsimp [u,u0]
      rw [min_eq_left]
      rw [← Real.sqrt_sq hv0.le,hv2]
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hb0]
      nlinarith [Real.sq_sqrt hs.le]
    have h1 : Real.sqrt s/u=2*v := by rw [hEq,← hv2]; field_simp [ne_of_gt hv0]; ring
    have h2 : b*u/Real.sqrt s≤v/2 := by
      rw [hEq,div_le_iff₀ hsqrt]
      nlinarith [mul_le_mul_of_nonneg_right hbs hv0.le]
    have he : Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s≤3*v := by linarith
    calc
      _ ≤ (3*v)^2 := by gcongr
      _ ≤ _ := by rw [mul_pow,hv2]; linarith
  · have hbs' := lt_of_not_ge hbs
    have hEq : u=Real.sqrt (s/b)/2 := by
      dsimp [u,u0]
      rw [min_eq_right]
      rw [← Real.sqrt_sq hv0.le,hv2]
      apply Real.sqrt_le_sqrt
      rw [div_le_iff₀ hb0]
      nlinarith [Real.sq_sqrt hs.le]
    have hbS : 0<Real.sqrt b := Real.sqrt_pos.mpr hb0
    have h1 : Real.sqrt s/u=2*Real.sqrt b := by
      rw [hEq,Real.sqrt_div hs.le]
      field_simp [ne_of_gt hsqrt,ne_of_gt hbS] <;> ring
    have h2 : b*u/Real.sqrt s=Real.sqrt b/2 := by
      rw [hEq,Real.sqrt_div hs.le]
      field_simp [ne_of_gt hsqrt,ne_of_gt hbS]
      nlinarith [Real.sq_sqrt hb0.le]
    have hvb : v≤Real.sqrt b := by
      rw [← Real.sqrt_sq hv0.le,hv2]
      exact Real.sqrt_le_sqrt hbs'.le
    have he : Real.sqrt s/u+b*u/Real.sqrt s+u^3/Real.sqrt s≤3*Real.sqrt b := by linarith
    calc
      _ ≤ (3*Real.sqrt b)^2 := by gcongr
      _ ≤ _ := by rw [mul_pow,Real.sq_sqrt hb0.le]; linarith

theorem actual_low_weighted_prefix_energy (s y : ℕ → ℝ) (K : ℕ) (θ : ℝ)
    (hs : Monotone s) (hs0 : ∀ n, 0≤s n) (hs1 : ∀ n, s n ≤ 1) (hy : ∀ n, 0≤y n)
    (h0 : 0<s 0 → s 0<θ → y 0/s 0≤1)
    (hprefix : ∀ n, 1 ≤ n → 0<s n → s n<θ →
      (∑ j ∈ range (n+1),y j)/s n ≤ 9*(min (s (n/2)/s n) (s (2*n))+Real.sqrt (s n))) :
    ∑ d ∈ (range K).filter (fun n=>0<s n ∧ s n<θ),y d/s d ≤ 289 := by
  classical
  let A := (range K).filter (fun n => 0<s n ∧ s n<θ)
  have hm' : ∀ n, ∃ m, (n∈A → InMassLayer (s n) m) := by
    intro n
    by_cases hn : n∈A
    · obtain ⟨m,hm⟩ := exists_mass_layer (mem_filter.mp hn).2.1 (hs1 n)
      exact ⟨m,fun _=>hm⟩
    · exact ⟨0,fun h=>False.elim (hn h)⟩
  choose m hm using hm'
  let M := A.image m
  let J := fun l => A.filter (fun n => m n=l)
  have hne : ∀ l ∈ M,(J l).Nonempty := by
    intro l hl
    obtain ⟨d,hd,he⟩ := mem_image.mp hl
    exact ⟨d,mem_filter.mpr ⟨hd,he⟩⟩
  let n := fun l => if h:(J l).Nonempty then (J l).max' h else 0
  have hn : ∀ l ∈ M,n l ∈ J l := by
    intro l hl
    dsimp [n]; rw [dif_pos (hne l hl)]
    exact max'_mem _ _
  have hnA : ∀ l ∈ M,n l ∈ A := fun l hl => (mem_filter.mp (hn l hl)).1
  have hml : ∀ l ∈ M, InMassLayer (s (n l)) l := by
    intro l hl
    have hh := hm (n l) (hnA l hl)
    rw [(mem_filter.mp (hn l hl)).2] at hh
    exact hh
  have hks : ∀ l, ∃ k, (l∈M → InMassLayer (s (2*n l)) k) := by
    intro l
    by_cases hl : l∈M
    · have hsn0 := (halfPow_pos (l+1)).trans (hml l hl).1
      have hh : 0<s (2*n l) := hsn0.trans_le (hs (by omega))
      obtain ⟨k,hk⟩ := exists_mass_layer hh (hs1 _)
      exact ⟨k,fun _=>hk⟩
    · exact ⟨0,fun h=>False.elim (hl h)⟩
  choose k hk using hks
  let V := M.filter (fun l => 1 ≤ n l)
  let W := M.filter (fun l => ¬ (1 ≤ n l))
  have hV : ∑ l ∈ V, ∑ d ∈ J l,y d/s d ≤ 288 := by
    have hb := actual_mass_layer_bracket_bound s hs V n k (fun l hl=>hml l (mem_filter.mp hl).1)
      (fun l hl => hk l (mem_filter.mp hl).1) hs0
    have hroot := actual_mass_layer_square_root_bound s V n (fun l hl=>hml l (mem_filter.mp hl).1)
    have hpoint : ∀ l ∈ V,∑ d ∈ J l,y d/s d ≤
        18*(min (s (n l/2)/s (n l)) (s (2*n l))+Real.sqrt (s (n l))) := by
      intro l hl
      have hlM := (mem_filter.mp hl).1
      have hnl := (mem_filter.mp hl).2
      have hsN : 0<s (n l) := (mem_filter.mp (hnA l hlM)).2.1
      have hbound : ∀ d ∈ J l,s (n l)/2<s d := by
        intro d hd
        have hdA := (mem_filter.mp hd).1
        have hh := hm d hdA
        rw [(mem_filter.mp hd).2] at hh
        have h' := (hml l hlM).2
        have hh1 := hh.1
        rw [halfPow_succ] at hh1
        linarith
      have hsubset : J l⊆range (n l+1) := by
        intro d hd
        have hh : d≤n l := by
          dsimp [n]; rw [dif_pos (hne l hlM)]; exact le_max' _ _ hd
        exact mem_range.mpr (by omega)
      calc
        _ ≤ ∑ d ∈ J l, (2/s (n l))*y d := by
          apply sum_le_sum
          intro d hd
          have hp : 0<s d := (mem_filter.mp (mem_filter.mp hd).1).2.1
          rw [div_eq_mul_inv,mul_comm (y d)]
          exact mul_le_mul_of_nonneg_right (by
            rw [← one_div,div_le_div_iff₀ hp hsN]
            linarith [hbound d hd]) (hy d)
        _ ≤ (2/s (n l))*(∑ d ∈ range (n l+1),y d) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _=>hy d))
            (div_nonneg (by norm_num) hsN.le)
        _ ≤ _ := by
          have hh := hprefix (n l) hnl hsN (mem_filter.mp (hnA l hlM)).2.2
          have hhs := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)
          rw [show (2/s (n l))*(∑ d ∈ range (n l+1),y d)=
            2*((∑ d ∈ range (n l+1),y d)/s (n l)) by ring]
          linarith only [hhs]
    refine (sum_le_sum hpoint).trans ?_
    rw [← mul_sum,sum_add_distrib]
    linarith
  have hW : ∑ l ∈ W,∑ d ∈ J l,y d/s d ≤ 1 := by
    have hh : ∀ l ∈ W,n l=0 := fun l hl => by have := (mem_filter.mp hl).2; omega
    have hcard : W.card ≤ 1 := card_le_one.mpr (fun a ha b hb => by
      have hna := mem_filter.mp (hn a (mem_filter.mp ha).1)
      have hnb := mem_filter.mp (hn b (mem_filter.mp hb).1)
      rw [hh a ha] at hna; rw [hh b hb] at hnb; exact hna.2.symm.trans hnb.2)
    calc
      _ ≤ ∑ _l ∈ W,(1:ℝ) := by
        apply sum_le_sum
        intro l hl
        have hnil := hn l (mem_filter.mp hl).1
        have hsubset : J l⊆{0} := by
          intro d hd
          have hlM := (mem_filter.mp hl).1
          have hp := hne l hlM
          have hle := le_max' (J l) d hd
          have hn' : n l=(J l).max' hp := by
            simp only [n, dif_pos hp]
          rw [← hn',hh l hl] at hle
          simpa using Nat.eq_zero_of_le_zero hle
        have hspos : 0<s 0 := by
          have h0 := hnA l (mem_filter.mp hl).1
          rw [hh l hl] at h0; exact (mem_filter.mp h0).2.1
        exact (sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _=>div_nonneg (hy d) (hs0 d))).trans (by
          have ht := hnA l (mem_filter.mp hl).1
          rw [hh l hl] at ht
          simpa using h0 hspos (mem_filter.mp ht).2.2)
      _ ≤ _ := by simpa using (show (W.card:ℝ)≤1 by exact_mod_cast hcard)
  change ∑ d ∈ A,y d/s d ≤ _
  rw [← sum_fiberwise_of_maps_to (g:=m) (t:=M) (fun d hd=>mem_image_of_mem m hd)]
  rw [← sum_filter_add_sum_filter_not M (fun l=>1 ≤ n l)]
  exact (add_le_add hV hW).trans (by norm_num)

lemma profile_power_compression {A u L p : ℝ} (hA : 0≤A) (hu : 0<u) (hL : A≤L) (hp : 2≤p) :
    (A^(p/2)/u)^2≤(A/u)^2*L^(p-2) := by
  rcases eq_or_lt_of_le hA with h|h
  · subst A
    have he : p/2≠0 := by linarith
    simp [Real.zero_rpow he]
  · have hpow : (A^(p/2))^2=A^2*A^(p-2) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul h.le,← Real.rpow_natCast,
        ← Real.rpow_add h]
      congr 1
      push_cast; ring
    rw [div_pow,hpow,div_pow,show A^2*A^(p-2)/u^2=(A^2/u^2)*A^(p-2) by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h.le hL (by linarith)) (by positivity)

section LowMass
variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

theorem vector_radial_low_prefix {τ : ℂ→(E→L[ℂ] W)} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    {p θ : ℝ} (hp : 2≤p) (hθ : 0<θ)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤(radialProfile w ‖z‖)^(p/2))
    (h : ℕ→E) (n m : ℕ) (hn : 1≤n) (hs : 0<cumulativeMass w n) (hst : cumulativeMass w n<θ) :
    (∑ j∈range (n+1),‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2)/
        cumulativeMass w n ≤
      9*(min (cumulativeMass w (n/2)/cumulativeMass w n) (cumulativeMass w (2*n))+
        Real.sqrt (cumulativeMass w n))*((3*θ)^(p-2)*vectorFiniteHardyEnergy h m) := by
  let s := cumulativeMass w n
  let a := cumulativeMass w (n/2)
  let b := cumulativeMass w (2*n)
  let E0 := vectorFiniteHardyEnergy h m
  let C := (3*θ)^(p-2)
  let Y := ∑ j∈range (n+1),‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2
  have hs1 : s≤1 := (hws.sum_le_tsum _ (fun j _=>hw j)).trans htotal
  have ha0 : 0≤a := cumulativeMass_nonneg w hw _
  have ha : a≤s := cumulativeMass_mono w hw (by omega)
  have hb : s≤b := cumulativeMass_mono w hw (by omega)
  have hE : 0≤E0 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hC : 0≤C := Real.rpow_nonneg (by linarith) _
  have hCE : 0≤C*E0 := mul_nonneg hC hE
  have test : ∀ u : ℝ,0 < u → u < 1 → ∃ r : ℝ,0<r ∧ r<1 ∧ r^n=u ∧
      Y≤((radialProfile w r)^(p/2)/u)^2*E0 := by
    intro u hu hu1
    obtain ⟨r,hr0,hr1,hru⟩ := exists_positive_radius_pow hn hu hu1
    have hA0 : 0≤radialProfile w r := tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
    have hh := vector_prefix_compression hτ h n m hr0 hr1 (Real.rpow_nonneg hA0 _)
      (fun z hz=>by simpa [hz] using hgate z ((mem_unitDisk_iff _).mpr (hz ▸ hr1)))
    rw [hru] at hh
    exact ⟨r,hr0,hr1,hru,hh⟩
  have hFirst : Y/s≤9*(a/s+s)*(C*E0) := by
    obtain ⟨u,hu,hu1,hsmall,hbound⟩ := first_low_radius hs hs1 ha0 ha
    obtain ⟨r,hr0,hr1,hru,ht⟩ := test u hu hu1
    have hh := radialProfile_first w hw hws htotal n hr0.le hr1.le
    rw [hru] at hh
    have hA0 : 0≤radialProfile w r := tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
    have hA : radialProfile w r≤3*θ := hh.trans (hbound.trans (by linarith))
    have hsq := profile_power_compression hA0 hu hA hp
    have hdiv := div_le_div_of_nonneg_right hh hu.le
    have hsq2 : (radialProfile w r/u)^2≤((a+s*u+u^2)/u)^2 := by
      nlinarith [div_nonneg hA0 hu.le]
    apply (div_le_iff₀ hs).mpr
    calc
      Y ≤ ((radialProfile w r/u)^2*C)*E0 := ht.trans (mul_le_mul_of_nonneg_right hsq hE)
      _ ≤ 9*(a+s^2)*(C*E0) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsq2.trans hsmall) hCE
      _ = _ := by field_simp [ne_of_gt hs]; ring
  have hSecond : Y/s≤9*(b+Real.sqrt s)*(C*E0) := by
    obtain ⟨u,hu,hu1,hsmall,hbound⟩ := second_low_radius hs hs1 hb
    obtain ⟨r,hr0,hr1,hru,ht⟩ := test u hu hu1
    have hh := radialProfile_second w hw hws htotal n hr0.le hr1.le
    rw [hru] at hh
    have hA0 : 0≤radialProfile w r := tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
    have hA : radialProfile w r≤3*θ := hh.trans (hbound.trans (by linarith))
    have hsq := profile_power_compression hA0 hu hA hp
    have hdiv := div_le_div_of_nonneg_right hh hu.le
    have hsq2 : (radialProfile w r/u)^2≤((s+b*u^2+u^4)/u)^2 := by
      nlinarith [div_nonneg hA0 hu.le]
    have hh' := (div_le_iff₀ hs).mp hsmall
    apply (div_le_iff₀ hs).mpr
    calc
      Y ≤ ((radialProfile w r/u)^2*C)*E0 := ht.trans (mul_le_mul_of_nonneg_right hsq hE)
      _ ≤ (9*(b+Real.sqrt s)*s)*(C*E0) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hsq2.trans hh') hCE
      _ = _ := by ring
  have hss : s≤Real.sqrt s := by
    nlinarith [Real.sqrt_nonneg s,Real.sq_sqrt hs.le,mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  change Y/s≤9*(min (a/s) b+Real.sqrt s)*(C*E0)
  rcases le_total (a/s) b with h|h
  · rw [min_eq_left h]
    exact hFirst.trans (mul_le_mul_of_nonneg_right (by linarith) hCE)
  · rw [min_eq_right h]
    exact hSecond

lemma vector_radial_degree_zero {τ : ℂ→(E→L[ℂ] W)} (w : ℕ→ℝ) (hw : ∀ i,0≤w i)
    (hws : Summable w) (htotal : ∑' i,w i≤1) {p θ : ℝ} (hp : 2≤p)
    (hθ : 0<θ) (hgate : ∀ z∈unitDisk,‖τ z‖≤(radialProfile w ‖z‖)^(p/2))
    (h : ℕ→E) (m : ℕ) (hs : 0<cumulativeMass w 0) (ht : cumulativeMass w 0<θ) :
    ‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) 0‖^2/cumulativeMass w 0 ≤
      (3*θ)^(p-2)*vectorFiniteHardyEnergy h m := by
  have hs0 : cumulativeMass w 0=w 0 := by simp [cumulativeMass]
  have hs' : 0<w 0 := hs0 ▸ hs
  have hs1 : w 0≤1 := (by
    have H := (hws.sum_le_tsum {0} (fun i _=>hw i)).trans htotal
    simpa using H)
  have ht' : w 0≤3*θ := by rw [hs0] at ht; linarith
  have hτ := hgate 0 (by simp [unitDisk])
  rw [norm_zero,radialProfile_zero] at hτ
  rw [vectorTaylorCoeff_zero,vectorFiniteHardyPolynomial_at_zero,hs0]
  have hnorm := (τ 0).le_of_opNorm_le hτ (h 0)
  have hn : ‖τ 0 (h 0)‖^2≤((w 0)^(p/2))^2*‖h 0‖^2 := by
    rw [← mul_pow]
    nlinarith [norm_nonneg (τ 0 (h 0)),mul_nonneg (Real.rpow_nonneg hs'.le (p/2)) (norm_nonneg (h 0))]
  have H := profile_power_compression (A:=w 0) (u:=1) hs'.le (by norm_num) ht' hp
  simp only [div_one] at H
  have hcoeff : ‖h 0‖^2≤vectorFiniteHardyEnergy h m :=
    single_le_sum (f:=fun j=>‖h j‖^2) (fun _ _=>sq_nonneg _) (mem_range.mpr (by omega))
  have hC : 0≤(3*θ)^(p-2) := Real.rpow_nonneg (by linarith) _
  apply (div_le_iff₀ hs').mpr
  calc
    _ ≤ (w 0)^2*(3*θ)^(p-2)*‖h 0‖^2 := hn.trans (mul_le_mul_of_nonneg_right H (sq_nonneg _))
    _ ≤ w 0*((3*θ)^(p-2)*‖h 0‖^2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hs'.le (sub_nonneg.mpr hs1)]) (mul_nonneg hC (sq_nonneg _))
    _ ≤ _ := by rw [mul_comm _ (w 0)]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeff hC) hs'.le

theorem vector_low_mass_energy {τ : ℂ→(E→L[ℂ] W)} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    {p θ : ℝ} (hp : 2≤p) (hθ : 0<θ)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤(radialProfile w ‖z‖)^(p/2))
    (h : ℕ→E) (m K : ℕ) :
    ∑ j∈(range K).filter (fun n=>0<cumulativeMass w n ∧ cumulativeMass w n<θ),
      ‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2/cumulativeMass w j ≤
        289*(3*θ)^(p-2)*vectorFiniteHardyEnergy h m := by
  classical
  let s := cumulativeMass w
  let y := fun j=>‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2
  let E0 := vectorFiniteHardyEnergy h m
  let C := (3*θ)^(p-2)
  let e := C*E0
  have hC : 0<C := Real.rpow_pos_of_pos (by linarith) _
  have hE : 0≤E0 := sum_nonneg (fun _ _=>sq_nonneg _)
  have hs0 : ∀ j,0≤s j := cumulativeMass_nonneg w hw
  have hs1 : ∀ j,s j≤1 := fun j=>(hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
  by_cases hz : E0=0
  · have hcontract : ∀ z∈unitDisk,‖τ z‖≤1 := by
      intro z hz
      have ha0 : 0≤radialProfile w ‖z‖ := tsum_nonneg (fun j=>mul_nonneg (hw j) (pow_nonneg (norm_nonneg _) _))
      have ha1 : radialProfile w ‖z‖≤1 := ((radialProfile_summable w hw hws (norm_nonneg _) ((mem_unitDisk_iff _).mp hz).le).tsum_le_tsum
        (fun j=>mul_le_of_le_one_right (hw j) (pow_le_one₀ (norm_nonneg _) ((mem_unitDisk_iff _).mp hz).le)) hws).trans htotal
      exact (hgate z hz).trans (Real.rpow_le_one ha0 ha1 (by linarith))
    have hy : ∀ j,y j=0 := by
      intro j
      have H := vector_contractive_prefix_energy hτ hcontract h j m
      change ∑ i∈range (j+1),y i≤E0 at H
      have hle : y j≤E0 := (single_le_sum (f:=y) (fun _ _=>sq_nonneg _) (mem_range.mpr (by omega))).trans H
      rw [hz] at hle
      exact le_antisymm hle (sq_nonneg _)
    change ∑ j∈(range K).filter (fun n=>0<s n ∧ s n<θ),y j/s j ≤ 289*C*E0
    simp [hy,hz]
  · have he : 0<e := mul_pos hC (lt_of_le_of_ne hE (Ne.symm hz))
    let a := fun j=>y j/e
    have h0 : 0<s 0 → s 0<θ →a 0/s 0≤1 := by
      intro hs ht
      have H := vector_radial_degree_zero w hw hws htotal hp hθ hgate h m hs ht
      change y 0/s 0≤e at H
      dsimp [a]; rw [div_div,mul_comm e (s 0),← div_div]
      exact (div_le_one he).mpr H
    have hpre : ∀ n,1≤n → 0<s n → s n<θ →
        (∑ j∈range (n+1),a j)/s n≤9*(min (s (n/2)/s n) (s (2*n))+Real.sqrt (s n)) := by
      intro n hn hs ht
      have H := vector_radial_low_prefix hτ w hw hws htotal hp hθ hgate h n m hn hs ht
      change (∑ j∈range (n+1),y j)/s n≤9*(min (s (n/2)/s n) (s (2*n))+Real.sqrt (s n))*e at H
      dsimp [a]; rw [← sum_div,div_div,mul_comm e (s n),← div_div]
      exact (div_le_iff₀ he).mpr H
    have H := actual_low_weighted_prefix_energy s a K θ (cumulativeMass_mono w hw) hs0 hs1
      (fun j=>div_nonneg (sq_nonneg _) he.le) h0 hpre
    have hh : ∑ j∈(range K).filter (fun n=>0<s n ∧ s n<θ),a j/s j =
      (∑ j∈(range K).filter (fun n=>0<s n ∧ s n<θ),y j/s j)/e := by
      rw [sum_div]; apply sum_congr rfl; intro i _; dsimp [a]; ring
    rw [hh] at H
    change ∑ j∈(range K).filter (fun n=>0<s n ∧ s n<θ),y j/s j ≤ 289*C*E0
    simpa [e,mul_assoc] using (div_le_iff₀ he).mp H

theorem vector_zero_mass_outputs {τ : ℂ→(E→L[ℂ] W)} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    {p : ℝ} (hp : 2≤p)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤(radialProfile w ‖z‖)^(p/2))
    (h : ℕ→E) (m n : ℕ) (hs : cumulativeMass w n=0) :
    vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) n=0 := by
  let e := vectorFiniteHardyEnergy h m
  let Y := ∑ j∈range (n+1),‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2
  have he : 0≤e := sum_nonneg (fun _ _=>sq_nonneg _)
  have hY0 : 0≤Y := sum_nonneg (fun _ _=>sq_nonneg _)
  have hY : Y=0 := by
    by_contra! hh
    have hy : 0<Y := lt_of_le_of_ne hY0 (Ne.symm hh)
    let r := min (1/2:ℝ) (Y/(2*(e+1)))
    have hr0 : 0<r := lt_min (by norm_num) (div_pos hy (by positivity))
    have hr1 : r<1 := (min_le_left _ _).trans_lt (by norm_num)
    have hrY : r≤Y/(2*(e+1)) := min_le_right _ _
    have hbound : ∀ z,‖z‖=r → ‖τ z‖≤r^(2*(n+1)) := by
      intro z hz
      have hzD : z∈unitDisk := (mem_unitDisk_iff z).mpr (by rwa [hz])
      have hh := hgate z hzD
      rw [hz] at hh
      have h0 : 0≤radialProfile w r := tsum_nonneg (fun i=>mul_nonneg (hw i) (pow_nonneg hr0.le _))
      have h1 := actual_profile_zero_mass w hw hws htotal n hs hr0.le hr1.le
      have hx : (radialProfile w r)^(p/2)≤(radialProfile w r)^(1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' h0 (h1.trans (pow_le_one₀ hr0.le hr1.le)) (by norm_num) (by linarith)
      rw [Real.rpow_one] at hx
      exact hh.trans (hx.trans h1)
    have hcomp := vector_prefix_compression hτ h n m hr0 hr1 (pow_nonneg hr0.le _) hbound
    change Y≤(r^(2*(n+1))/r^n)^2*e at hcomp
    have hx : r^(2*(n+1))/r^n=r^(n+2) := by
      rw [show 2*(n+1)=n+(n+2) by omega,pow_add,mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_of_gt hr0))]
    rw [hx,← pow_mul] at hcomp
    have hpow : r^((n+2)*2)≤r := by simpa using pow_le_pow_of_le_one hr0.le hr1.le (by omega : 1≤(n+2)*2)
    have hYr : Y≤r*e := hcomp.trans (mul_le_mul_of_nonneg_right hpow he)
    have hR := (le_div_iff₀ (show 0<2*(e+1) by positivity)).mp hrY
    nlinarith [mul_nonneg hr0.le he]
  have hh : ‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) n‖^2≤Y :=
    single_le_sum (f:=fun j=>‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2)
      (fun _ _=>sq_nonneg _) (mem_range.mpr (by omega : n<n+1))
  exact norm_eq_zero.mp (by rw [hY] at hh; nlinarith [norm_nonneg (vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) n)])

theorem vector_common_profile_energy {τ : ℂ→(E→L[ℂ] W)} (hτ : DifferentiableOn ℂ τ unitDisk)
    (w : ℕ→ℝ) (hw : ∀ i,0≤w i) (hws : Summable w) (htotal : ∑' i,w i≤1)
    (hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖)
    (h : ℕ→E) (m K : ℕ) :
    weightedPrefixEnergy (cumulativeMass w)
      (fun j=>‖vectorTaylorCoeff (fun z=>τ z (vectorFiniteHardyPolynomial h m z)) j‖^2) K ≤
        289*vectorFiniteHardyEnergy h m := by
  have hgate' : ∀ z∈unitDisk,‖τ z‖≤(radialProfile w ‖z‖)^((2:ℝ)/2) := by
    intro z hz; simpa using hgate z hz
  have H := vector_low_mass_energy hτ w hw hws htotal (p:=2) (θ:=2) (by norm_num) (by norm_num) hgate' h m K
  have hset : (range K).filter (fun n=>0<cumulativeMass w n ∧ cumulativeMass w n<2)=
      (range K).filter (fun n=>0<cumulativeMass w n) := by
    ext n
    have hs1 : cumulativeMass w n≤1 := (hws.sum_le_tsum _ (fun i _=>hw i)).trans htotal
    simp [show cumulativeMass w n<2 by linarith]
  rw [hset] at H
  simpa [weightedPrefixEnergy] using H

end LowMass

end
end R427
