import R427.InfiniteObstruction
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 2500000
local notation "conj" => starRingEnd ℂ

variable {I : Type*} {B : I→Type*}
  [∀ i,NormedAddCommGroup (B i)] [∀ i,InnerProductSpace ℂ (B i)] [∀ i,CompleteSpace (B i)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
abbrev GeneralBlockSpace (B : I→Type*) [∀ i,NormedAddCommGroup (B i)] := lp B 2
abbrev GeneralOutput (I : Type*) := lp (fun _ : I=>ℂ) 2

/-- Adjoint of a genuine independent-block operator for arbitrary I. -/
lemma generalBlock_adjoint_apply (F : GeneralBlockSpace B→L[ℂ] GeneralOutput I)
    (R : (i : I)→B i→L[ℂ] ℂ) (hF : ∀ u i,F u i=R i (u i))
    (v : GeneralOutput I) (i : I) : F.adjoint v i=(R i).adjoint (v i) := by
  have hs (u : B i) : F (lp.single 2 i u)=lp.single 2 i (R i u) := by
    apply lp.ext
    funext j
    rw [hF,lp.single_apply,lp.single_apply]
    by_cases h : j=i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  apply ext_inner_right ℂ
  intro u
  have H := F.adjoint_inner_left (lp.single 2 i u) v
  rw [lp.inner_single_right,hs,lp.inner_single_right,← ContinuousLinearMap.adjoint_inner_left] at H
  exact H

lemma general_row_adjoint_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (F : ℂ→(V→L[ℂ] ℂ)) (z t u v : ℂ) :
    inner ℂ ((F z).adjoint u) ((F t).adjoint v)=(F z ((F t).adjoint 1))*conj u*v := by
  have hz : (F z).adjoint u=u • (F z).adjoint 1 := by rw [← map_smul]; simp
  have ht : (F t).adjoint v=v • (F t).adjoint 1 := by rw [← map_smul]; simp
  have he : inner ℂ ((F z).adjoint (1:ℂ)) ((F t).adjoint 1)=F z ((F t).adjoint 1) := by
    rw [ContinuousLinearMap.adjoint_inner_left]; simp [RCLike.inner_apply]
  rw [hz,ht,inner_smul_left,inner_smul_right,he]; ring

/-- Common radial profile claim for every nonempty output index type (no
finite-dimensional, separability, or countability assumption). The actual
block operator is supplied by the manuscript data; no kernel estimate is
assumed. -/
theorem paper_common_profiles_arbitrary [Nonempty I]
    (F : ℂ→(GeneralBlockSpace B→L[ℂ] GeneralOutput I))
    (R : (i : I)→ℂ→(B i→L[ℂ] ℂ))
    (hblock : ∀ z∈unitDisk,∀ u i,F z u i=R i z (u i))
    (hR : ∀ i,DifferentiableOn ℂ (R i) unitDisk)
    (hrad : ∀ i,IsRadialNorm (R i))
    (hRbound : ∀ i z,z∈unitDisk→‖R i z‖≤1)
    (hcommon : ∀ i j z,z∈unitDisk→‖R i z‖=‖R j z‖)
    (τ : ℂ→(U→L[ℂ] GeneralOutput I)) (hτ : DifferentiableOn ℂ τ unitDisk)
    {p : ℝ} (hp : 2≤p)
    (horder : ∀ z∈unitDisk,∀ v : GeneralOutput I,‖(τ z).adjoint v‖^2≤∑' i,(‖R i z‖^2)^p*‖v i‖^2) :
    ∃ G : ℂ→(U→L[ℂ] GeneralBlockSpace B),DifferentiableOn ℂ G unitDisk ∧
      (∀ z∈unitDisk,‖G z‖≤17) ∧ ∀ z∈unitDisk,(F z).comp (G z)=τ z := by
  let o : I := Classical.choice inferInstance
  let w := radialWeights (R o)
  have hw : ∀ n,0≤w n := fun n=>sq_nonneg _
  obtain ⟨hws,htotal⟩ := radial_weight_sum (hR o) (hrad o) (hRbound o)
  have hgate : ∀ z∈unitDisk,‖τ z‖≤radialProfile w ‖z‖ := by
    intro z hz
    let a := ‖R o z‖^2
    have ha0 : 0≤a := sq_nonneg _
    have ha1 : a≤1 := by dsimp [a]; nlinarith [norm_nonneg (R o z),hRbound o z hz]
    have ha : a^p≤a^2 := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge' ha0 ha1 (by norm_num) (by exact_mod_cast hp)
    have H : ‖(τ z).adjoint‖≤a := by
      apply ContinuousLinearMap.opNorm_le_bound _ ha0
      intro v
      have hh := horder z hz v
      have hl : ∑' i,(‖R i z‖^2)^p*‖v i‖^2 ≤ a^2*‖v‖^2 := by
        have hv : ‖v‖^2=∑' i,‖v i‖^2 := by
          simpa using lp.norm_rpow_eq_tsum (by norm_num : 0<(2:ℝ≥0∞).toReal) v
        simp_rw [hcommon _ o z hz]
        rw [hv]; simp_rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_right ha (tsum_nonneg fun _=>sq_nonneg _)
      have hb := hh.trans hl
      rw [← mul_pow] at hb
      nlinarith [norm_nonneg ((τ z).adjoint v),mul_nonneg ha0 (norm_nonneg v)]
    have he := (actual_radial_profile_hasSum (hR o) (hrad o) hz).tsum_eq
    change radialProfile w ‖z‖=a at he
    rw [he]
    simpa only [ContinuousLinearMap.adjoint.norm_map] using H
  have hprofile : ∀ i j : unitDisk×GeneralOutput I,
      inner ℂ ((F i.1.1).adjoint i.2) ((F j.1.1).adjoint j.2)=
        (∑' n,(w n:ℂ)*diskCross i.1 j.1^n)*inner ℂ i.2 j.2 := by
    intro i j
    rw [lp.inner_eq_tsum,lp.inner_eq_tsum,← tsum_mul_left]
    apply tsum_congr
    intro k
    rw [generalBlock_adjoint_apply (F i.1.1) (fun k=>R k i.1.1) (hblock _ i.1.prop),
      generalBlock_adjoint_apply (F j.1.1) (fun k=>R k j.1.1) (hblock _ j.1.prop),general_row_adjoint_pair]
    have ht : conj j.1.1∈unitDisk := (mem_unitDisk_iff _).2
      (by rw [Complex.norm_conj]; exact (mem_unitDisk_iff _).mp j.1.prop)
    have Hk := same_radial_kernel (hR k) (hR o) (hcommon k o) i.1.1 i.1.prop (conj j.1.1) ht
    have H := (actual_radial_kernel_hasSum (hR o) (hrad o) i.1.prop ht).tsum_eq
    have he : R k i.1.1 ((R k j.1.1).adjoint 1)=∑' n,(w n:ℂ)*diskCross i.1 j.1^n := by
      simpa [actualRowKernel,analyticReverseRiesz,diskCross] using Hk.trans H.symm
    rw [he,RCLike.inner_apply]
    ring
  exact actual_common_profile_factorization F τ hτ w hw hws htotal hgate hprofile

end
end R427
