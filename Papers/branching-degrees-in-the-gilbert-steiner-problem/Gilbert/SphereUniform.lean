import Gilbert.Centered
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open Set MeasureTheory Metric Filter
open scoped ENNReal RealInnerProductSpace Pointwise
noncomputable section
namespace GS.SphericalEmpirical
set_option maxHeartbeats 1600000
abbrev UnitSphere (q:ℕ) := sphere (0:Space q) 1
def surfaceMeasure (q:ℕ) : Measure (UnitSphere q) := (volume : Measure (Space q)).toSphere
def uniformSphere (q:ℕ) : Measure (UnitSphere q) :=
  ((surfaceMeasure q) univ)⁻¹ • surfaceMeasure q

lemma sphere_norm {q:ℕ} (w:UnitSphere q) : ‖(w:Space q)‖=1 := mem_sphere_zero_iff_norm.mp w.property

lemma surface_pos {q:ℕ} (hq:0<q) : 0<surfaceMeasure q univ := by
  unfold surfaceMeasure
  rw [Measure.toSphere_apply_univ,finrank_euclideanSpace_fin]
  exact ENNReal.mul_pos (Nat.cast_ne_zero.mpr hq.ne') (measure_ball_pos volume (0:Space q) zero_lt_one).ne'
lemma surface_ne_top (q:ℕ) : surfaceMeasure q univ≠∞ := by unfold surfaceMeasure;exact measure_ne_top _ _
lemma uniform_probability {q:ℕ} (hq:0<q) : IsProbabilityMeasure (uniformSphere q) := by
  constructor
  unfold uniformSphere
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel (surface_pos hq).ne' (surface_ne_top q)]

def sphereNeg {q:ℕ} (w:UnitSphere q) : UnitSphere q :=
  ⟨-(w:Space q),mem_sphere_zero_iff_norm.mpr (by rw [norm_neg,sphere_norm])⟩
@[simp] lemma sphereNeg_val {q:ℕ} (w:UnitSphere q) : (sphereNeg w:Space q)=-(w:Space q) := rfl
@[simp] lemma sphereNeg_invol {q:ℕ} (w:UnitSphere q) : sphereNeg (sphereNeg w)=w := by ext; simp
lemma sphereNeg_cont {q:ℕ} : Continuous (sphereNeg (q:=q)) :=
  (continuous_subtype_val.neg).subtype_mk _

lemma sphereNeg_cone {q:ℕ} (s:Set (UnitSphere q)) :
    Ioo (0:ℝ) 1 • (Subtype.val '' ((sphereNeg (q:=q)) ⁻¹' s)) =
      (fun x:Space q=> -x) '' (Ioo (0:ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r,hr,y,⟨w,hw,hw'⟩,hy⟩:=hx
    refine ⟨r • (sphereNeg w:Space q),⟨r,hr,(sphereNeg w:Space q),⟨sphereNeg w,hw,rfl⟩,rfl⟩,?_⟩
    subst y;change -(r • -(w:Space q))=x;rw [smul_neg,neg_neg];exact hy
  · rintro ⟨y,⟨r,hr,z,⟨w,hw,hw'⟩,hy⟩,hxy⟩
    refine ⟨r,hr,(sphereNeg w:Space q),⟨sphereNeg w,by simpa using hw,rfl⟩,?_⟩
    subst z;change r • -(w:Space q)=x;rw [smul_neg];change r • (w:Space q)=y at hy;rw [hy];exact hxy

theorem uniform_neg_map (q:ℕ) :
    (uniformSphere q).map sphereNeg=uniformSphere q := by
  unfold uniformSphere
  rw [Measure.map_smul]
  congr 1
  apply Measure.ext
  intro s hs
  unfold surfaceMeasure
  rw [Measure.map_apply sphereNeg_cont.measurable hs,Measure.toSphere_apply' _ (sphereNeg_cont.measurable hs),
    Measure.toSphere_apply' _ hs,sphereNeg_cone]
  congr 1
  -- volume invariant under reflection
  let T := Ioo (0:ℝ) 1 • (Subtype.val '' s : Set (Space q))
  have he : (fun x:Space q=>-x) '' T = (fun x:Space q=>-x) ⁻¹' T := by
    ext x;constructor
    · rintro ⟨y,hy,rfl⟩;simpa using hy
    · intro hx;exact ⟨-x,hx,neg_neg _⟩
  change volume ((fun x:Space q=>-x) '' T)=volume T
  rw [he,← measurableEmbedding_neg.map_apply (volume:Measure (Space q)) T,Measure.map_neg_eq_self]
end GS.SphericalEmpirical
