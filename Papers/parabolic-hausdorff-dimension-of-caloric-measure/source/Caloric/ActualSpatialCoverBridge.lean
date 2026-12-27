import Caloric.ActualSurvivorMixture
import Caloric.ActualStaticColumnGaussian

/-! Actual one-dimensional normalized Cantor covers transported by the
true spatial coordinate isometry, with exact sqrt-radius cardinality.
No new set of surrogate representative labels is introduced. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Real Finset Metric

theorem actual_spatial_group_sqrt_cover {k:ℕ}(hk:0<k){ρ r:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hr:0<r)(hr1:r≤1)(e:Fin k→ Bool):
    ∃S:Finset (Spatial 1),↑S⊆actualSpatialGroup ρ e ∧ S.Nonempty ∧
      (S.card:ℝ)≤4*r^(-1/16:ℝ) ∧
      (∀x∈actualSpatialGroup ρ e,∃c∈S,dist x c≤√r) := by
  classical
  obtain ⟨T,hT,hCard,hCov⟩:=actual_piece_cover_radius hρ hSmall (sqrt_pos.2 hr)
    (by simpa using sqrt_le_sqrt hr1) hk e
  let S:=T.image (fun x:ℝ=>(lineSpaceTime x).1)
  have hSub:↑S⊆actualSpatialGroup ρ e := by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=mem_image.mp hx
    exact ⟨y,hT hy,rfl⟩
  have hCov':∀x∈actualSpatialGroup ρ e,∃c∈S,dist x c≤√r := by
    rintro x ⟨y,hy,rfl⟩
    obtain ⟨c,hc,hD⟩:=hCov y hy
    refine ⟨(lineSpaceTime c).1,mem_image.mpr ⟨c,hc,rfl⟩,?_⟩
    simpa only [scalar_space_one_dist,lineSpaceTime_coord] using hD
  have hCard':(S.card:ℝ)≤4*r^(-1/16:ℝ) := by
    have he:(√r)^(-1/8:ℝ)=r^(-1/16:ℝ) := by
      rw [sqrt_eq_rpow,←rpow_mul hr.le]
      congr 1;ring
    rw [he] at hCard
    exact (show (S.card:ℝ)≤T.card by exact_mod_cast Finset.card_image_le).trans hCard
  obtain ⟨x,hx⟩:=actualSpatialGroup_nonempty ρ e
  obtain ⟨c,hc,_⟩:=hCov' x hx
  exact ⟨S,hSub,⟨c,hc⟩,hCard',hCov'⟩

/-- The unweighted static kernel admits the stronger Gaussian
denominator needed for the small elapsed column. -/
lemma gaussian_cover_dominate_short {U:Set (Spatial 1)}(hU:IsCompact U)(hUn:U.Nonempty)
    {r:ℝ}(hr:0<r)(S:Finset (Spatial 1))(hCover:∀x∈U,∃z∈S,dist x z≤√r)(y:Spatial 1):
    exp (-(infDist y U)^2/(8*r))≤2*∑c∈S,exp (-dist y c^2/(16*r)) := by
  obtain ⟨x,hx,hDist⟩:=hU.exists_infDist_eq_dist hUn y
  obtain ⟨c,hc,hxc⟩:=hCover x hx
  have hTri:dist y c≤ infDist y U+√r:=by rw [hDist];exact (dist_triangle y x c).trans (add_le_add le_rfl hxc)
  have h2:=pow_le_pow_left₀ dist_nonneg hTri 2
  have hSq:dist y c^2≤2*(infDist y U)^2+2*r:=by nlinarith [sq_sqrt hr.le,sq_nonneg (infDist y U-√r)]
  have hArg:-(infDist y U)^2/(8*r)≤ -dist y c^2/(16*r)+1/8 := by
    have he: -((infDist y U)^2)/(8*r)=(-2*(infDist y U)^2)/(16*r) := by field_simp [hr.ne'];ring
    rw [he,show -dist y c^2/(16*r)+1/8=(-dist y c^2+2*r)/(16*r) by field_simp [hr.ne'];ring]
    exact (div_le_div_iff_of_pos_right (by positivity :0<16*r)).2 (by linarith)
  have hConst:exp (1/8:ℝ)≤2:=by
    exact (exp_le_exp.mpr (by linarith [log_two_gt_d9] : (1/8:ℝ)≤log 2)).trans_eq (exp_log (by norm_num))
  calc
    _≤ exp (-dist y c^2/(16*r)+1/8):=exp_le_exp.mpr hArg
    _≤2*exp (-dist y c^2/(16*r)):=by rw [exp_add,mul_comm];exact mul_le_mul_of_nonneg_right hConst (by positivity)
    _≤_:=mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun z:Spatial 1=>exp (-dist y z^2/(16*r))) (fun _ _=>exp_nonneg _) hc) (by norm_num)

end Caloric.Actual
