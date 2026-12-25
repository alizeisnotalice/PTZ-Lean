import R248.ActualSphereMeasure
namespace R248.Actual
open MeasureTheory Set Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

/-- Genuine polar-coordinate integral in the radial-first order, with
the actual Haar surface measure and radial density. -/
theorem sphere_polar_integral_radial_first {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:Integrable f volume) :
    (∫ x,f x) = ∫ r in Ioi (0:ℝ), r^(d-1)*(∫ u,f (r • (u:Space d)) ∂sphereSurface d) := by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→ℝ := fun p=>f (p.2.1 • (p.1:Space d))
  have hp:=μ.measurePreserving_homeomorphUnitSphereProd
  rw [finrank_euclideanSpace_fin] at hp
  have hfsub : Integrable (fun x:({(0:Space d)}ᶜ:Set (Space d))=>f x.1) (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl).mp hf.integrableOn
  have hG : Integrable g (μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
    apply (hp.integrable_comp_emb (Homeomorph.measurableEmbedding _)).mp
    convert hfsub using 1
    funext x
    change f ((e x).2.1 • (e x).1.1)=f x.1
    congr 1
    exact congrArg Subtype.val (e.left_inv x)
  calc
    _ = ∫ x:({(0:Space d)}ᶜ:Set (Space d)),f x.1 ∂(μ.comap Subtype.val) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl,restrict_compl_singleton]
    _ = ∫ p,g p ∂(μ.toSphere.prod (Measure.volumeIoiPow (d-1))) := by
      rw [← hp.integral_comp (Homeomorph.measurableEmbedding _)]
      congr 1
      funext x
      change f x.1=f ((e x).2.1 • (e x).1.1)
      congr 1
      exact congrArg Subtype.val (e.left_inv x).symm
    _ = ∫ r:Ioi (0:ℝ), ∫ u:UnitSphere d,f (r.1 • u.1) ∂μ.toSphere ∂Measure.volumeIoiPow (d-1) :=
      integral_prod_symm _ hG
    _ = _ := by
      unfold Measure.volumeIoiPow
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Filter.Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))]
      simp only [smul_eq_mul]
      have heq : (fun x:Ioi (0:ℝ)=> (ENNReal.ofReal (x.1^(d-1))).toReal *
        ∫ u,f (x.1 • (u:Space d)) ∂μ.toSphere) =
        fun x:Ioi (0:ℝ)=> x.1^(d-1)*∫ u,f (x.1 • (u:Space d)) ∂μ.toSphere := by
        funext x
        rw [ENNReal.toReal_ofReal (pow_nonneg x.2.out.le _)]
      rw [heq]
      exact integral_subtype_comap measurableSet_Ioi (fun r:ℝ=>r^(d-1)*∫ u:UnitSphere d,f (r • u.1) ∂μ.toSphere)

#print axioms sphere_polar_integral_radial_first
end
end R248.Actual
