import R136.BVJumpExactMeasure
import R136.ActualCantorMass
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma volume_null_of_finite_surface {n:ℕ} {S:Set (BVSpace (n+1))}
    (hS:surfaceMeasure n S<⊤):volume S=0:=by
  have hH:μH[(n:ℝ)] S≠⊤:=by
    intro h
    unfold surfaceMeasure at hS
    rw [Measure.smul_apply,smul_eq_mul,h,ENNReal.mul_top (surfaceFactor_pos n).ne'] at hS
    exact lt_irrefl _ hS
  have H:μH[((n+1:ℕ):ℝ)] S=0:=
    (hausdorffMeasure_zero_or_top (by exact_mod_cast Nat.lt_succ_self n) S).resolve_right hH
  rw [←normalized_hausdorff_volume (n+1),Measure.smul_apply,smul_eq_mul,H,mul_zero]

theorem actualJumpSet_volume_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume):volume (actualJumpSet u)=0:=by
  obtain ⟨B,f,hf,hCover⟩:=actualJumpSet_small_graph_cover hu (κ:=1/4) (by norm_num) (by norm_num)
  let C:=fun j:JumpGraphIndex=>range (graphChart (B j) 0 (f j))
  have hNull(j:JumpGraphIndex)(m:ℕ):volume (C j∩closedBall 0 m)=0:=
    volume_null_of_finite_surface (graph_surface_bounded_finite (B j) 0 (hf j) inter_subset_left inter_subset_right)
  have hC(j:JumpGraphIndex):volume (C j)=0:=by
    apply measure_mono_null (t:=⋃m:ℕ,C j∩closedBall 0 m) ?_ (measure_iUnion_null (hNull j))
    intro x hx
    obtain ⟨m,hm⟩:=exists_nat_gt (‖x‖)
    refine mem_iUnion.mpr ⟨m,hx,?_⟩
    rw [mem_closedBall,dist_zero_right];exact hm.le 
  exact measure_mono_null hCover (measure_iUnion_null hC)

theorem actualJumpCore_volume_null {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤u y) (G:PolarGradient univ u):
    volume (actualJumpCore u)=0:=by
  have H:=actualJumpSet_eq_continuity_complement_ae hn hm hu hN G
  have hVolAC:(volume:Measure (BVSpace (n+1)))≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=by
    intro S hS
    apply volume_null_of_finite_surface
    rw [(surfaceMeasure_null_iff S).mpr hS]
    exact ENNReal.zero_lt_top
  have hAe:actualJumpSet u =ᵐ[volume] actualJumpCore u:=by
    filter_upwards [hVolAC.ae_le H] with x hx
    exact hx
  rw [←measure_congr hAe]
  exact actualJumpSet_volume_null hu

/-- Once the canonical Cantor variation is zero, the actual singular
part is precisely restriction of the variation to its jump set. -/
theorem actualSingular_mass_of_noCantor {n:ℕ} (hn:1≤n) {u:BVSpace (n+1)→ℝ}
    (hm:Measurable u) (hu:LocallyIntegrable u volume) (hN:∀y,0≤u y) (K:PolarGradient univ u)
    (hCant:letI:IsFiniteMeasure K.mass:=⟨K.finite⟩;actualCantorMass K.mass n=0):
    K.mass.singularPart volume=K.mass.restrict (actualJumpCore u):=by
  letI:IsFiniteMeasure K.mass:=⟨K.finite⟩
  let μ:=K.mass.singularPart volume
  letI:IsFiniteMeasure μ:=⟨((K.mass.singularPart_le volume) univ).trans_lt K.finite⟩
  let A:=HcorePieces μ n
  let J:=actualJumpCore u
  have hJ:MeasurableSet J:=(strongContinuityLocus_local_measurable hu).compl
  have hz(j:ℕ):μ (A j∩Jᶜ)=0:=by
    let S:=A j∩Jᶜ
    have hH:μH[(n:ℝ)] S<⊤:=(measure_mono inter_subset_left).trans_lt ((HcorePieces_spec μ n).1 j).2
    have hSub:S⊆strongContinuityLocus u:=by simpa only [S,J,actualJumpCore,compl_compl] using (inter_subset_right: A j∩strongContinuityLocus u⊆strongContinuityLocus u)
    have H:=actualBV_continuity_finite_hausdorff_null hu K hH hSub
    exact le_antisymm (((K.mass.singularPart_le volume) S).trans_eq H) (zero_le _)
  have hCore:μ (Hcore μ n∩Jᶜ)=0:=by
    rw [Hcore,iUnion_inter]
    exact measure_iUnion_null hz
  change μ.restrict (Hcore μ n)ᶜ=0 at hCant
  have hComp:μ (Hcore μ n)ᶜ=0:=Measure.restrict_eq_zero.mp hCant
  have hJz:μ Jᶜ=0:=by
    apply measure_mono_null (t:=(Hcore μ n∩Jᶜ)∪(Hcore μ n)ᶜ) ?_ (measure_union_null hCore hComp)
    intro x hx
    by_cases hh:x∈Hcore μ n
    · exact Or.inl ⟨hh,hx⟩
    · exact Or.inr hh
  have hRestr:μ.restrict J=μ:=Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff];exact hJz)
  have hAC:actualACMass K.mass J=0:=actualACMass_ac K.mass (actualJumpCore_volume_null hn hm hu hN K)
  have he:=K.mass.rnDeriv_add_singularPart volume
  change actualACMass K.mass+μ=K.mass at he
  have Hd:=congrArg (fun ρ:Measure (BVSpace (n+1))=>ρ.restrict J) he
  change (actualACMass K.mass+μ).restrict J=K.mass.restrict J at Hd
  rw [Measure.restrict_add,Measure.restrict_eq_zero.mpr hAC,zero_add,hRestr] at Hd
  exact Hd

end
end R136
