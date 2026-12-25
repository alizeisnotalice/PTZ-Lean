import Gilbert.SphereUniform
import Gilbert.SphereHoeffding
import Gilbert.JointLowerEmpirical
open Set Filter MeasureTheory Metric
open scoped BigOperators RealInnerProductSpace ENNReal
noncomputable section
namespace GS.SphericalEmpirical
open GS.JointLower
set_option maxHeartbeats 2000000

def sphY {q:ℕ} (v:Fin q→ℝ) (w:UnitSphere q) : ℝ :=
  Real.sqrt q * ∑ i,v i*(w:Space q) i
def sphPositive {q:ℕ} (v:Fin q→ℝ) (b:ℝ) (w:UnitSphere q) :=
  max (sphY v w-b) 0
def sphPair {q:ℕ} (v:Fin q→ℝ) (b:ℝ) (w:UnitSphere q) :=
  (sphPositive v b w+sphPositive v b (sphereNeg w))/2
def sphMean {q:ℕ} (v:Fin q→ℝ) (b:ℝ) :=
  ∫ w,sphPositive v b w ∂uniformSphere q

lemma sphere_coord_bound {q:ℕ} (w:UnitSphere q) (j:Fin q) :
    |(w:Space q) j| ≤ 1 := by
  rw [←Real.norm_eq_abs,←sphere_norm w]
  exact PiLp.norm_apply_le _ _
lemma sphY_cont {q:ℕ} (v:Fin q→ℝ) : Continuous (sphY v) := by
  unfold sphY
  apply continuous_const.mul
  apply continuous_finset_sum
  intro i _
  exact continuous_const.mul ((continuous_apply i).comp ((EuclideanSpace.equiv (Fin q) ℝ).continuous.comp continuous_subtype_val))
lemma sphPositive_cont {q:ℕ} (v:Fin q→ℝ) (b:ℝ) : Continuous (sphPositive v b) :=
  ((sphY_cont v).sub continuous_const).max continuous_const
lemma sphPair_cont {q:ℕ} (v:Fin q→ℝ) (b:ℝ) : Continuous (sphPair v b) :=
  ((sphPositive_cont v b).add ((sphPositive_cont v b).comp sphereNeg_cont)).div_const 2

lemma sqrt_nat_upper {q:ℕ} (hq:0<q) : Real.sqrt q ≤ (q:ℝ) := by
  have H:(1:ℝ) ≤ q := by exact_mod_cast hq
  exact (Real.sqrt_le_left (Nat.cast_nonneg q)).mpr (by nlinarith)

lemma sphY_bound {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) (w:UnitSphere q) :
    |sphY v w| ≤ (q:ℝ)^2 := by
  have h : |∑ i,v i*(w:Space q) i| ≤ q := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i:Fin q,(1:ℝ) := Finset.sum_le_sum (fun i _=>by
        rw [abs_mul];exact mul_le_one₀ (hv i) (abs_nonneg _) (sphere_coord_bound w i))
      _ = _ := by simp
  unfold sphY
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),sq]
  exact mul_le_mul (sqrt_nat_upper hq) h (abs_nonneg _) (Nat.cast_nonneg _)

lemma sphPositive_bound {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) {b B:ℝ}
    (hb:|b| ≤ B) (w:UnitSphere q) : sphPositive v b w∈Icc (0:ℝ) ((q:ℝ)^2+B) := by
  have h:=abs_le.mp (sphY_bound hq hv w)
  have hB:=abs_le.mp hb
  have B0:(0:ℝ) ≤ B := (abs_nonneg b).trans hb
  unfold sphPositive
  exact ⟨le_max_right _ _,max_le (by linarith [h.2,hB.1]) (by positivity)⟩

lemma sphPair_bound {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) {b B:ℝ}
    (hb:|b| ≤ B) (w:UnitSphere q) : sphPair v b w∈Icc (0:ℝ) ((q:ℝ)^2+B) := by
  have h:=sphPositive_bound hq hv hb w
  have h':=sphPositive_bound hq hv hb (sphereNeg w)
  unfold sphPair
  exact ⟨by linarith [h.1,h'.1],by linarith [h.2,h'.2]⟩

lemma sphere_mean_pair {q:ℕ} (hq:0<q) {v:Fin q→ℝ} (hv:∀ j,|v j| ≤ 1) (b:ℝ) :
    ∫ w,sphPair v b w ∂uniformSphere q = sphMean v b := by
  letI := uniform_probability hq
  have hI : Integrable (sphPositive v b) (uniformSphere q) :=
    bounded_integrable (uniformSphere q) (sphPositive_cont v b).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPositive_bound hq hv (by rfl) w).1]
      exact (sphPositive_bound hq hv (by rfl) w).2)
  have hIN : Integrable (fun w=>sphPositive v b (sphereNeg w)) (uniformSphere q) :=
    bounded_integrable (uniformSphere q) ((sphPositive_cont v b).comp sphereNeg_cont).measurable _ (fun w=>by
      rw [abs_of_nonneg (sphPositive_bound hq hv (by rfl) (sphereNeg w)).1]
      exact (sphPositive_bound hq hv (by rfl) (sphereNeg w)).2)
  have hEq : (∫ w,sphPositive v b (sphereNeg w) ∂uniformSphere q)=sphMean v b := by
    rw [←integral_map sphereNeg_cont.measurable.aemeasurable (sphPositive_cont v b).measurable.aestronglyMeasurable,uniform_neg_map]
    rfl
  change (∫ w,(sphPositive v b w+sphPositive v b (sphereNeg w))/2 ∂uniformSphere q)=_
  rw [integral_div,integral_add hI hIN,hEq]
  change (sphMean v b+sphMean v b)/2=sphMean v b
  ring

lemma sphY_diff {q:ℕ} (hq:0<q) {v v':Fin q→ℝ} {δ:ℝ}
    (hδ:0 ≤ δ) (hv:∀ i,|v i-v' i| ≤ δ) (w:UnitSphere q) :
    |sphY v w-sphY v' w| ≤ (q:ℝ)^2*δ := by
  unfold sphY
  rw [←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),←Finset.sum_sub_distrib]
  have H := Finset.abs_sum_le_sum_abs (s:=Finset.univ) (f:=fun i=>v i*(w:Space q) i-v' i*(w:Space q) i)
  have H' : ∑ i,|v i*(w:Space q) i-v' i*(w:Space q) i| ≤ (q:ℝ)*δ := by
    calc
      _ ≤ ∑ _i:Fin q,δ := Finset.sum_le_sum (fun i _=>by
        rw [←sub_mul,abs_mul];exact (mul_le_mul (hv i) (sphere_coord_bound w i) (abs_nonneg _) hδ).trans_eq (mul_one _))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ Real.sqrt q*((q:ℝ)*δ) := mul_le_mul_of_nonneg_left (H.trans H') (Real.sqrt_nonneg _)
    _ ≤ (q:ℝ)*((q:ℝ)*δ) := mul_le_mul_of_nonneg_right (sqrt_nat_upper hq) (by positivity)
    _ = _ := by ring

lemma sphPair_diff {q:ℕ} (hq:0<q) {v v':Fin q→ℝ} {b b' δ δb:ℝ} (hδ:0 ≤ δ)
    (hv:∀ i,|v i-v' i| ≤ δ) (hb:|b-b'| ≤ δb) (w:UnitSphere q) :
    |sphPair v b w-sphPair v' b' w| ≤ (q:ℝ)^2*δ+δb := by
  have hp (x:UnitSphere q) : |sphPositive v b x-sphPositive v' b' x| ≤ (q:ℝ)^2*δ+δb := by
    have H:=positivePart_lip (sphY v x-b) (sphY v' x-b')
    change |sphPositive v b x-sphPositive v' b' x| ≤ _ at H
    apply H.trans
    rw [show sphY v x-b-(sphY v' x-b')=(sphY v x-sphY v' x)-(b-b') by ring]
    exact (abs_sub _ _).trans (add_le_add (sphY_diff hq hδ hv x) hb)
  unfold sphPair
  rw [←sub_div,abs_div,abs_of_nonneg (by norm_num:0 ≤ (2:ℝ))]
  apply (div_le_iff₀ (by norm_num:0<(2:ℝ))).mpr
  rw [show sphPositive v b w+sphPositive v b (sphereNeg w)-(sphPositive v' b' w+sphPositive v' b' (sphereNeg w))=
      (sphPositive v b w-sphPositive v' b' w)+(sphPositive v b (sphereNeg w)-sphPositive v' b' (sphereNeg w)) by ring]
  exact (abs_add_le _ _).trans (by linarith [hp w,hp (sphereNeg w)])

end GS.SphericalEmpirical
