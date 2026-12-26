import R427.ActualRadialSharpness

/-! Actual finite dyadic mass-layer combinatorial bound for arbitrary monotone
profile. The summation is independent of any analytic operator assumption. -/
namespace R427
open Set Filter Finset Topology
open scoped BigOperators
noncomputable section

def halfPow (n : ℕ) : ℝ := (1/2:ℝ)^n
def InMassLayer (s : ℝ) (m : ℕ) : Prop := halfPow (m+1)<s ∧ s≤halfPow m

lemma halfPow_pos (n : ℕ) : 0 < halfPow n := by unfold halfPow; positivity
lemma halfPow_succ (n : ℕ) : halfPow (n+1)=halfPow n/2 := by unfold halfPow; rw [pow_succ]; ring
lemma halfPow_antitone : Antitone halfPow := by
  intro a b hab
  unfold halfPow
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hab
lemma halfPow_strictAnti : StrictAnti halfPow := by
  intro a b hab
  unfold halfPow
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab

lemma massLayer_order {a b : ℝ} {m k : ℕ} (ha : InMassLayer a m) (hb : InMassLayer b k)
    (hab : a ≤ b) : k ≤ m := by
  by_contra! h
  have hh := halfPow_antitone (show m+1≤k by omega)
  linarith [ha.1,hb.2]

lemma halfPow_div_sub {a b : ℕ} (h : a ≤ b) :
    halfPow b/halfPow a = halfPow (b-a) := by
  unfold halfPow
  rw [← show a+(b-a)=b by omega, pow_add]
  field_simp <;> ring

/-- A finite sum with the pointwise minimum of two decay envelopes. -/
lemma min_geom_sum_bound (k : ℕ) (S : Finset ℕ) :
    ∑ r ∈ S, min (2*halfPow r) (halfPow k) ≤ (k+3:ℝ)*halfPow k := by
  let A := S.filter (fun r => r ≤ k+1)
  let B := S.filter (fun r => ¬ (r ≤ k+1))
  have hA : ∑ r ∈ A,min (2*halfPow r) (halfPow k) ≤ (k+2:ℝ)*halfPow k := by
    have hsub : A⊆range (k+2) := fun r hr => mem_range.mpr (by have := (mem_filter.mp hr).2; omega)
    have hc : (A.card:ℝ)≤k+2 := by exact_mod_cast ((card_le_card hsub).trans_eq (card_range _))
    calc
      _ ≤ ∑ _r ∈ A,halfPow k := sum_le_sum (fun _ _ => min_le_right _ _)
      _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc (halfPow_pos _).le
  have hB : ∑ r ∈ B,min (2*halfPow r) (halfPow k) ≤ halfPow k := by
    have hpoint : ∀ r ∈ B, 2*halfPow r = halfPow k*halfPow (r-(k+2))/2 := by
      intro r hr
      have hh := (mem_filter.mp hr).2
      have h : r=k+2+(r-(k+2)) := by omega
      unfold halfPow
      rw [h,pow_add,pow_add]
      -- avoid rewriting the subtracted index in the right-hand side
      have he : k+2+(r-(k+2))-(k+2)=r-(k+2) := by omega
      rw [he]; norm_num; ring
    have hinj : Set.InjOn (fun r : ℕ => r-(k+2)) B := by
      intro a ha b hb he
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      dsimp at he; omega
    calc
      _ ≤ ∑ r ∈ B,2*halfPow r := sum_le_sum (fun _ _ => min_le_left _ _)
      _ = ∑ r ∈ B,(halfPow k/2)*halfPow (r-(k+2)) := sum_congr rfl (fun r hr => by rw [hpoint r hr]; ring)
      _ ≤ _ := by
        rw [← mul_sum,← sum_image hinj]
        have hsum : Summable halfPow := summable_geometric_of_norm_lt_one (by norm_num)
        have ht := hsum.sum_le_tsum (B.image (fun r => r-(k+2))) (fun r _ => (halfPow_pos r).le)
        have ht' : (∑' n,halfPow n)=2 := by unfold halfPow; rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        rw [ht'] at ht
        have hh := mul_le_mul_of_nonneg_left ht (div_nonneg (halfPow_pos k).le (by norm_num : (0:ℝ)≤2))
        linarith
  rw [← sum_filter_add_sum_filter_not S (fun r => r ≤ k+1)]
  exact (add_le_add hA hB).trans (by ring_nf; rfl)

/-- Finite layers chosen from any one monotone cumulative profile. For each m
the selected degree is genuinely in its mass layer; this allows arbitrary
finite endpoint sets and does not assume the desired sum bound. -/
theorem actual_mass_layer_bracket_bound (s : ℕ → ℝ) (hs : Monotone s)
    (M : Finset ℕ) (n : ℕ → ℕ) (k : ℕ → ℕ)
    (hm : ∀ m ∈ M, InMassLayer (s (n m)) m)
    (hk : ∀ m ∈ M, InMassLayer (s (2*n m)) (k m))
    (hs0 : ∀ j, 0 ≤ s j) :
    ∑ m ∈ M,min (s (n m/2)/s (n m)) (s (2*n m)) ≤ 12 := by
  let a := fun m => s (n m/2)
  let d := fun m => s (n m)
  let b := fun m => s (2*n m)
  let f := fun m => min (a m/d m) (b m)
  have horder : ∀ m ∈ M, k m ≤ m := fun m hm' =>
    massLayer_order (hm m hm') (hk m hm') (hs (by omega))
  have hgroup : ∀ j : ℕ, ∑ m ∈ M.filter (fun m => k m=j),f m ≤ (j+5:ℝ)*halfPow j := by
    intro j
    let S := M.filter (fun m => k m=j)
    let A := S.filter (fun m => m ≤ j+1)
    let B := S.filter (fun m => ¬ (m ≤ j+1))
    have hS : ∀ m ∈ S, m∈M ∧ k m=j := fun m hm' => mem_filter.mp hm'
    have hb : ∀ m ∈ S,b m≤halfPow j := by
      intro m hm'
      have hh := hk m (hS m hm').1
      rw [(hS m hm').2] at hh
      exact hh.2
    have hb0 : ∀ m ∈ S,halfPow (j+1)<b m := by
      intro m hm'
      have hh := hk m (hS m hm').1
      rw [(hS m hm').2] at hh
      exact hh.1
    have hA : ∑ m ∈ A,f m≤2*halfPow j := by
      have hsub : A⊆{j,j+1} := by
        intro m hm'
        have hs' := (mem_filter.mp hm').1
        have h := horder m (hS m hs').1
        rw [(hS m hs').2] at h
        have hh := (mem_filter.mp hm').2
        simp; omega
      have hcard : A.card≤2 := (card_le_card hsub).trans (by
        exact (card_insert_le j {j+1}).trans (by simp))
      calc
        _ ≤ ∑ _m ∈ A,halfPow j := sum_le_sum (fun m hm' => (min_le_right _ _).trans (hb m (mem_filter.mp hm').1))
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (halfPow_pos _).le
    have hB : ∑ m ∈ B,f m ≤ (j+3:ℝ)*halfPow j := by
      by_cases hne : B.Nonempty
      · let mstar := B.max' hne
        have hstar : mstar∈B := max'_mem B hne
        have hstars : mstar∈S := (mem_filter.mp hstar).1
        have hmstar : mstar∈M := (hS _ hstars).1
        have hpoint : ∀ m ∈ B, f m ≤ min (2*halfPow (mstar-m)) (halfPow j) := by
          intro m hm'
          have hms : m∈S := (mem_filter.mp hm').1
          have hmM : m∈M := (hS _ hms).1
          have hmle : m ≤ mstar := le_max' B _ hm'
          have hml : j+2 ≤ m := by have := (mem_filter.mp hm').2; omega
          have hdl : d m≤halfPow (j+2) := (hm m hmM).2.trans (halfPow_antitone hml)
          have hbgt : d m < b mstar := by
            have hx := hb0 mstar hstars
            have hx' := halfPow_antitone (by omega : j+1≤j+2)
            linarith
          have hnlt : n m < 2*n mstar := by
            by_contra! h
            exact (not_lt_of_ge (hs h)) hbgt
          have ha : a m ≤ halfPow mstar := (hs (by omega : n m/2 ≤ n mstar)).trans (hm mstar hmstar).2
          have hdpos : 0 < d m := (halfPow_pos (m+1)).trans (hm m hmM).1
          have hdiv : a m/d m≤2*halfPow (mstar-m) := by
            calc
              _ ≤ halfPow mstar / halfPow (m+1) := div_le_div₀ (halfPow_pos _).le ha
                (halfPow_pos _) (hm m hmM).1.le
              _ = _ := by rw [halfPow_succ,div_div_eq_mul_div,show halfPow mstar*2/halfPow m=2*(halfPow mstar/halfPow m) by ring,halfPow_div_sub hmle]
          exact le_min (min_le_left _ _ |>.trans hdiv) (min_le_right _ _ |>.trans (hb m hms))
        have hinj : Set.InjOn (fun m : ℕ => mstar-m) B := by
          intro a ha b hb he
          have ha' := le_max' B _ ha
          have hb' := le_max' B _ hb
          dsimp at he; omega
        exact (sum_le_sum hpoint).trans (by rw [← sum_image (f:=fun r => min (2*halfPow r) (halfPow j)) hinj]; exact min_geom_sum_bound j _)
      · have h0 : B=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [h0,sum_empty]
        exact mul_nonneg (by positivity) (halfPow_pos _).le
    change ∑ m ∈ S,f m ≤ _
    rw [← sum_filter_add_sum_filter_not S (fun m => m ≤ j+1)]
    exact (add_le_add hA hB).trans (by ring_nf; rfl)
  change ∑ m ∈ M,f m ≤ _
  rw [← sum_fiberwise_of_maps_to (g:=k) (t:=M.image k) (fun m hm => mem_image_of_mem k hm)]
  refine (sum_le_sum (fun j _ => hgroup j)).trans ?_
  by_cases hmI : (M.image k).Nonempty
  · let J := (M.image k).max' hmI+1
    exact (sum_le_sum_of_subset_of_nonneg
      (show M.image k⊆range J from fun m hm' => mem_range.mpr (by have := le_max' _ _ hm'; dsimp [J]; omega))
      (fun j _ _ => mul_nonneg (by positivity) (halfPow_pos j).le)).trans (sum_layer_arith_geom_le J)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hmI,sum_empty]; norm_num

def cumulativeMass (w : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1),w j
def radialProfile (w : ℕ → ℝ) (r : ℝ) : ℝ := ∑' j, w j*r^(2*j)

lemma cumulativeMass_mono (w : ℕ → ℝ) (hw : ∀ j, 0≤w j) : Monotone (cumulativeMass w) :=
  fun n m h => sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun j _ _ => hw j)

lemma cumulativeMass_nonneg (w : ℕ → ℝ) (hw : ∀ j, 0≤w j) (n : ℕ) :
    0 ≤ cumulativeMass w n := sum_nonneg (fun j _ => hw j)

lemma radialProfile_summable (w : ℕ → ℝ) (hw : ∀ j, 0≤w j) (hws : Summable w)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r≤1) : Summable (fun j => w j*r^(2*j)) := by
  apply Summable.of_nonneg_of_le
    (fun j => mul_nonneg (hw j) (pow_nonneg hr0 _))
    (fun j => mul_le_of_le_one_right (hw j) (pow_le_one₀ hr0 hr1)) hws

lemma radialProfile_split (w : ℕ → ℝ) (hw : ∀ j, 0≤w j) (hws : Summable w)
    (htotal : ∑' j,w j≤1)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r≤1) (a b d e : ℕ) (hab : a≤b)
    (hda : d≤2*(a+1)) (heb : e≤2*(b+1)) :
    radialProfile w r ≤ cumulativeMass w a + cumulativeMass w b*r^d + r^e := by
  have hf := radialProfile_summable w hw hws hr0 hr1
  apply le_of_tendsto hf.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro K
  let S := range K
  let A := S.filter (fun j => j ≤ a)
  let B := (S.filter (fun j => ¬ (j ≤ a))).filter (fun j => j ≤ b)
  let C := (S.filter (fun j => ¬ (j ≤ a))).filter (fun j => ¬ (j ≤ b))
  have hA : ∑ j ∈ A,w j*r^(2*j) ≤ cumulativeMass w a := by
    refine (sum_le_sum (fun j hj => mul_le_of_le_one_right (hw j) (pow_le_one₀ hr0 hr1))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (by have := (mem_filter.mp hj).2; omega))
      (fun j _ _ => hw j)
  have hB : ∑ j ∈ B,w j*r^(2*j) ≤ cumulativeMass w b*r^d := by
    refine (sum_le_sum (f:=fun j => w j*r^(2*j)) (g:=fun j => w j*r^d) (fun j hj => ?_)).trans ?_
    · have hja := (mem_filter.mp (mem_filter.mp hj).1).2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (by omega)) (hw j)
    · rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr
        (by have := (mem_filter.mp hj).2; omega)) (fun j _ _ => hw j)) (pow_nonneg hr0 _)
  have hC : ∑ j ∈ C,w j*r^(2*j) ≤ r^e := by
    refine (sum_le_sum (f:=fun j => w j*r^(2*j)) (g:=fun j => w j*r^e) (fun j hj => ?_)).trans ?_
    · have hjb := (mem_filter.mp hj).2
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 (by omega)) (hw j)
    · rw [← sum_mul]
      exact mul_le_of_le_one_left (pow_nonneg hr0 _) ((hws.sum_le_tsum _ (fun j _ => hw j)).trans htotal)
  change ∑ j ∈ S,_ ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun j => j ≤ a),
    ← sum_filter_add_sum_filter_not (S.filter (fun j => ¬ (j ≤ a))) (fun j => j ≤ b)]
  change ∑ j ∈ A,_+(∑ j ∈ B,_+∑ j ∈ C,_) ≤ _
  linarith

lemma radialProfile_first (w : ℕ → ℝ) (hw : ∀ j, 0≤w j) (hws : Summable w)
    (htotal : ∑' j,w j≤1) (n : ℕ) {r : ℝ} (hr0 : 0≤r) (hr1 : r≤1) :
    radialProfile w r≤cumulativeMass w (n/2)+cumulativeMass w n*r^n+(r^n)^2 := by
  rw [← pow_mul,show n*2=2*n by omega]
  exact radialProfile_split w hw hws htotal hr0 hr1 (n/2) n n (2*n) (by omega) (by omega) (by omega)

lemma radialProfile_second (w : ℕ → ℝ) (hw : ∀ j, 0≤w j) (hws : Summable w)
    (htotal : ∑' j,w j≤1) (n : ℕ) {r : ℝ} (hr0 : 0≤r) (hr1 : r≤1) :
    radialProfile w r≤cumulativeMass w n+cumulativeMass w (2*n)*(r^n)^2+(r^n)^4 := by
  rw [← pow_mul,← pow_mul,show n*2=2*n by omega,show n*4=4*n by omega]
  exact radialProfile_split w hw hws htotal hr0 hr1 n (2*n) (2*n) (4*n) (by omega) (by omega) (by omega)

/-- Finite coefficient energies (over any actual finite output prefix), with
dyadic grouping using true mass layers, not arbitrary synthetic estimates. -/
def weightedPrefixEnergy (s : ℕ → ℝ) (y : ℕ → ℝ) (K : ℕ) : ℝ :=
  ∑ n ∈ (range K).filter (fun n => 0<s n),y n/s n

lemma exists_mass_layer {s : ℝ} (h0 : 0<s) (h1 : s≤1) : ∃ m, InMassLayer s m := by
  have hu : Tendsto halfPow atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hev := hu.eventually_lt_const h0
  obtain ⟨N,hN⟩ := eventually_atTop.mp hev
  have hex : ∃ n : ℕ, halfPow (n+1)<s := ⟨N,hN (N+1) (Nat.le_succ _)⟩
  let m := Nat.find hex
  have hm : halfPow (m+1)<s := Nat.find_spec hex
  refine ⟨m,hm,?_⟩
  by_cases h : m=0
  · rw [h]; exact h1
  · have hh : ¬ halfPow ((m-1)+1)<s := Nat.find_min hex (by omega)
    rwa [show m-1+1=m by omega,not_lt] at hh

lemma halfPow_sqrt (m : ℕ) : Real.sqrt (halfPow m) = (1/Real.sqrt 2)^m := by
  induction m with
  | zero => norm_num [halfPow]
  | succ m ih =>
    rw [halfPow_succ,Real.sqrt_div (halfPow_pos m).le,ih,pow_succ]
    ring

theorem actual_mass_layer_square_root_bound (s : ℕ → ℝ) (M : Finset ℕ) (n : ℕ → ℕ)
    (hm : ∀ m ∈ M, InMassLayer (s (n m)) m) :
    ∑ m ∈ M, Real.sqrt (s (n m)) ≤ 4 := by
  have h := sum_le_sum (s:=M) (fun m hm' => Real.sqrt_le_sqrt (hm m hm').2)
  refine h.trans ?_
  by_cases hne : M.Nonempty
  · let N := M.max' hne+1
    have hs := sum_le_sum_of_subset_of_nonneg
      (show M⊆range N from fun m hm' => mem_range.mpr (by have := le_max' _ _ hm'; dsimp [N]; omega))
      (f:=fun m => Real.sqrt (halfPow m)) (fun m _ _ => Real.sqrt_nonneg _)
    refine hs.trans ?_
    simp only [halfPow_sqrt]
    exact (sum_layer_sqrt_lt_four N).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,sum_empty]; norm_num

/-- No compression bound is asserted here. Given a rigorously derived bound
for every prefix and actual monotone profile, the full weighted *finite*
output energy follows from the explicit mass-layer argument with constant
289. The proof charges each actual degree once. -/
theorem actual_weighted_prefix_energy (s y : ℕ → ℝ) (K : ℕ)
    (hs : Monotone s) (hs0 : ∀ n, 0≤s n) (hs1 : ∀ n, s n ≤ 1) (hy : ∀ n, 0≤y n)
    (h0 : 0<s 0 → y 0/s 0≤1)
    (hprefix : ∀ n, 1 ≤ n → 0<s n →
      (∑ j ∈ range (n+1),y j)/s n ≤ 9*(min (s (n/2)/s n) (s (2*n))+Real.sqrt (s n))) :
    weightedPrefixEnergy s y K ≤ 289 := by
  classical
  let A := (range K).filter (fun n => 0<s n)
  have hm' : ∀ n, ∃ m, (n∈A → InMassLayer (s n) m) := by
    intro n
    by_cases hn : n∈A
    · obtain ⟨m,hm⟩ := exists_mass_layer (mem_filter.mp hn).2 (hs1 n)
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
      have hsN : 0<s (n l) := (mem_filter.mp (hnA l hlM)).2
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
          have hp : 0<s d := (mem_filter.mp (mem_filter.mp hd).1).2
          rw [div_eq_mul_inv,mul_comm (y d)]
          exact mul_le_mul_of_nonneg_right (by
            rw [← one_div,div_le_div_iff₀ hp hsN]
            linarith [hbound d hd]) (hy d)
        _ ≤ (2/s (n l))*(∑ d ∈ range (n l+1),y d) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _=>hy d))
            (div_nonneg (by norm_num) hsN.le)
        _ ≤ _ := by
          have hh := hprefix (n l) hnl hsN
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
          rw [hh l hl] at h0; exact (mem_filter.mp h0).2
        exact (sum_le_sum_of_subset_of_nonneg hsubset (fun d _ _=>div_nonneg (hy d) (hs0 d))).trans (by simpa using h0 hspos)
      _ ≤ _ := by simpa using (show (W.card:ℝ)≤1 by exact_mod_cast hcard)
  unfold weightedPrefixEnergy
  change ∑ d ∈ A,y d/s d ≤ _
  rw [← sum_fiberwise_of_maps_to (g:=m) (t:=M) (fun d hd=>mem_image_of_mem m hd)]
  rw [← sum_filter_add_sum_filter_not M (fun l=>1 ≤ n l)]
  exact (add_le_add hV hW).trans (by norm_num)

end
end R427
