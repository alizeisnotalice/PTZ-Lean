import GridSqrt.Scalar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Literal finite grid site cardinality and disjoint last-level receivers.
Draft source; no assumed overlap/mass/transfer theorem. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Set Real Finset
open scoped BigOperators ENNReal

theorem mem_sites {m : ℕ} {d b x : ℝ} {k : Fin m} :
    k∈sites m d b x ↔ (k.val:ℝ)*d∈Set.Icc (x-b/2) (x+b/2) := by
  simp [sites]

theorem cube_measurable {n : ℕ} (b : ℝ) (x : Point n) :
    MeasurableSet (cube b x) := by
  unfold cube
  exact MeasurableSet.univ_pi fun i => measurableSet_Icc

theorem capture_mono {m : ℕ} {d b c x : ℝ} (hbc : b≤c) :
    capture m d b x ≤ capture m d c x := by
  apply Finset.card_le_card
  intro k hk
  rw [mem_sites] at hk ⊢
  exact ⟨by linarith [hk.1],by linarith [hk.2]⟩

/-- Two captured labels cannot differ by two or more when b<2*d. -/
theorem sites_index_gap {m : ℕ} {d b x : ℝ} (hd : 0<d) (hb : b<2*d)
    {k l : Fin m} (hk : k∈sites m d b x) (hl : l∈sites m d b x) :
    k.val≤l.val+1 ∧ l.val≤k.val+1 := by
  rw [mem_sites] at hk hl
  constructor
  · by_contra! h
    have h' : (l.val:ℝ)+2 ≤ k.val := by exact_mod_cast (show l.val+2≤k.val by omega)
    have hm := mul_le_mul_of_nonneg_right h' hd.le
    linarith [hk.2,hl.1,show ((l.val:ℝ)+2)*d=(l.val:ℝ)*d+2*d by ring]
  · by_contra! h
    have h' : (k.val:ℝ)+2 ≤ l.val := by exact_mod_cast (show k.val+2≤l.val by omega)
    have hm := mul_le_mul_of_nonneg_right h' hd.le
    linarith [hl.2,hk.1,show ((k.val:ℝ)+2)*d=(k.val:ℝ)*d+2*d by ring]

theorem capture_le_two {m : ℕ} {d b x : ℝ} (hd : 0<d) (hb : b<2*d) :
    capture m d b x≤2 := by
  classical
  let f (k : Fin m) : Fin 2 := ⟨k.val%2,Nat.mod_lt _ (by norm_num)⟩
  have hinj : Set.InjOn f (sites m d b x : Set (Fin m)) := by
    intro k hk l hl he
    have hp : k.val%2=l.val%2 := congrArg Fin.val he
    have hg := sites_index_gap hd hb hk hl
    apply Fin.ext
    omega
  have hcard := Finset.card_le_card_of_injOn f
    (show Set.MapsTo f (sites m d b x) (Finset.univ : Finset (Fin 2)) from fun _ _=>Finset.mem_univ _) hinj
  simpa [capture] using hcard

/-- Actual coordinate box membership gives exactly the product of
coordinate site sets, not a surrogate cardinality. -/
def capturedLabels {n m : ℕ} (d : Point n) (b : ℝ) (x : Point n) :
    Finset (Label n m) :=
  Finset.univ.filter (fun k => gridPoint d k∈cube b x)

theorem mem_capturedLabels {n m : ℕ} {d : Point n} {b : ℝ} {x : Point n}
    (k : Label n m) :
    k∈capturedLabels d b x ↔ ∀ i, k i∈sites m (d i) b (x i) := by
  rw [capturedLabels,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  constructor
  · intro h i
    exact (mem_sites).mpr (h i (Set.mem_univ _))
  · intro h i _
    exact (mem_sites).mp (h i)

theorem capturedLabels_card {n m : ℕ} (d : Point n) (b : ℝ) (x : Point n) :
    (capturedLabels (m:=m) d b x).card=∏ i, capture m (d i) b (x i) := by
  classical
  let E : {k : Label n m // k∈capturedLabels d b x} ≃
      (∀ i : Fin n, {k : Fin m // k∈sites m (d i) b (x i)}) :=
    { toFun := fun k i => ⟨k.val i,(mem_capturedLabels k.val).mp k.property i⟩
      invFun := fun k => ⟨fun i => (k i).val,
        (mem_capturedLabels _).mpr (fun i=>(k i).property)⟩
      left_inv := by intro k;apply Subtype.ext;rfl
      right_inv := by intro k;funext i;apply Subtype.ext;rfl }
  have h := Fintype.card_congr E
  simpa [Fintype.card_pi,Fintype.card_coe,capture] using h

theorem gridMeasure_cube {n : ℕ} (m : ℕ) (d : Point n) (b : ℝ) (x : Point n) :
    gridMeasure m d (cube b x) =
      weight n m * (∏ i, capture m (d i) b (x i) : ℕ) := by
  classical
  have hm := cube_measurable b x
  unfold gridMeasure
  rw [FunLike.coe_sum,Finset.sum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply' _ hm,smul_eq_mul,
    Set.indicator_apply,mul_ite,mul_one,mul_zero]
  rw [←capturedLabels_card d b x]
  rw [←Finset.sum_filter]
  simp only [Pi.one_apply,mul_one]
  change (∑ k∈capturedLabels d b x, weight n m)=_
  simp [mul_comm]

theorem gridMeasure_univ {n : ℕ} {m : ℕ} (hm : 0<m) (d : Point n) :
    gridMeasure m d Set.univ=1 := by
  classical
  have hmr : (0:ℝ)<m := by exact_mod_cast hm
  unfold gridMeasure
  rw [FunLike.coe_sum,Finset.sum_apply]
  simp_rw [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  have hcard : Fintype.card (Label n m)=m^n := by simp [Label,Fintype.card_fun]
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcard]
  unfold weight
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (by positivity)]
  rw [Nat.cast_pow,←mul_pow,mul_inv_cancel₀ hmr.ne',one_pow,ENNReal.ofReal_one]

def spatialDoubleCoords {n : ℕ} (m : ℕ) (d : Point n) (b : ℝ) (x : Point n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => capture m (d i) b (x i)=2)

theorem product_capture_pow {n : ℕ} {m : ℕ} {d : Point n} {b : ℝ} {x : Point n}
    (hlo : ∀ i,1≤capture m (d i) b (x i))
    (hhi : ∀ i,capture m (d i) b (x i)≤2) :
    (∏ i,capture m (d i) b (x i))=2^(spatialDoubleCoords m d b x).card := by
  classical
  have he (i : Fin n) : capture m (d i) b (x i)=
      if capture m (d i) b (x i)=2 then 2 else 1 := by
    have h1 := hlo i
    have h2 := hhi i
    split <;> omega
  calc
    _ = ∏ i, if capture m (d i) b (x i)=2 then 2 else 1 :=
      Finset.prod_congr rfl (fun i _=>he i)
    _ = _ := by
      rw [Finset.prod_ite]
      simp [spatialDoubleCoords]

theorem side_pow {n j : ℕ} (hn : 0<n) : side n j ^ n=(2:ℝ)^j := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  unfold side
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2),
    div_mul_cancel₀ _ hnr.ne',Real.rpow_natCast]

theorem side_pos (n j : ℕ) : 0<side n j := Real.rpow_pos_of_pos (by norm_num) _

theorem side_lt_two {n m j : ℕ} (hn : 0<n) (hm : 4≤m)
    (hj : j≤lastScale n m) : side n j<2 := by
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hh : (0:ℝ)≤(n:ℝ)*P m := mul_nonneg hnr.le (P_pos hm).le
  have hj' : (j:ℝ)≤(n:ℝ)*P m :=
    (by exact_mod_cast hj : (j:ℝ)≤(lastScale n m:ℝ)).trans (Nat.floor_le hh)
  have hp : (j:ℝ)/(n:ℝ)<1 := by
    apply (div_lt_iff₀ hnr).mpr
    have h := mul_lt_mul_of_pos_left (P_lt_one hm) hnr
    linarith
  unfold side
  calc
    _ < (2:ℝ)^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hp
    _ = 2 := Real.rpow_one _

theorem spatial_capture_le_two {n m j : ℕ} {d x : Point n}
    (hn : 0<n) (hm : 4≤m) (hd : validSpacing m d)
    (hj : j≤lastScale n m) (i : Fin n) :
    capture m (d i) (side n j) (x i)≤2 :=
  capture_le_two (lt_of_lt_of_le zero_lt_one (hd i).1)
    (lt_of_lt_of_le (side_lt_two hn hm hj) (by linarith [(hd i).1]))

/-- On positive grid averages the product count is exactly 2^K. -/
theorem positive_gridAverage_formula {n m j : ℕ} {d x : Point n}
    (hn : 0<n) (hm : 4≤m) (hd : validSpacing m d) (hj : j≤lastScale n m)
    (hpos : 0<measureAverage (gridMeasure m d) (side n j) x) :
    measureAverage (gridMeasure m d) (side n j) x=
      weight n m * (2:ℝ≥0∞)^(spatialDoubleCoords m d (side n j) x).card / (2:ℝ≥0∞)^j := by
  have hlo (i : Fin n) : 1≤capture m (d i) (side n j) (x i) := by
    by_contra! hc
    have hz : capture m (d i) (side n j) (x i)=0 := by omega
    have hh : (∏ k,capture m (d k) (side n j) (x k))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    unfold measureAverage at hpos
    rw [gridMeasure_cube,hh,Nat.cast_zero,mul_zero,ENNReal.zero_div] at hpos
    exact (lt_irrefl 0 hpos).elim
  have hhi := spatial_capture_le_two (x:=x) hn hm hd hj
  unfold measureAverage
  rw [gridMeasure_cube,product_capture_pow hlo hhi,side_pow hn]
  push_cast
  simp [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]

theorem lateEvent_disjoint {n m : ℕ} (d : Point n) {j k : ℕ}
    (hj : j<k) (hk : k≤lastScale n m) :
    Disjoint (lateEvent (m:=m) j d) (lateEvent (m:=m) k d) := by
  rw [Set.disjoint_left]
  intro x hxj hxk
  have hx := hxj.2.2 (k-j) (by omega) (by omega)
  rw [show j+(k-j)=k by omega,hxk.2.1] at hx
  omega

theorem lateEvent_subset_level {n m j : ℕ} {d : Point n}
    (hn : 0<n) (hm : 4≤m) (hd : validSpacing m d) (hj : j≤lastScale n m) :
    lateEvent (m:=m) j d⊆gridLevel m d := by
  intro x hx
  have he := positive_gridAverage_formula hn hm hd hj hx.1
  have hcount : (spatialDoubleCoords m d (side n j) x).card=j := hx.2.1
  rw [hcount] at he
  have h2 : (2:ℝ≥0∞)^j≠0 := by positivity
  have htop : (2:ℝ≥0∞)^j≠∞ := by finiteness
  refine ⟨j,hj,?_⟩
  rw [he,mul_div_assoc,ENNReal.div_self h2 htop,mul_one]

end GridSqrt
