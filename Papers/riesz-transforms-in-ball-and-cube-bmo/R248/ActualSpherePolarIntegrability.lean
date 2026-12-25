import R248.ActualSpherePolarRadial
namespace R248.Actual
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace
noncomputable section

-- Genuine integrability under polar transport, not merely an integral identity.
theorem spherePolar_product_integrable {d:ℕ} (hd:0<d) {E:Type*}
    [NormedAddCommGroup E] {f:Space d→E} (hf:Integrable f volume):
    Integrable (fun p:UnitSphere d×Ioi (0:ℝ)=>f (p.2.1 • p.1.1))
      ((sphereSurface d).prod (Measure.volumeIoiPow (d-1))) :=by
  letI : Nontrivial (Space d) := by
    haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    infer_instance
  let μ : Measure (Space d) := volume
  let e := homeomorphUnitSphereProd (Space d)
  let g : UnitSphere d × Ioi (0:ℝ)→E := fun p=>f (p.2.1 • (p.1:Space d))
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
  exact hG

lemma spherePolar_outer_integrable {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:Integrable f volume):
    IntegrableOn (fun r:ℝ=>r^(d-1)*(∫ u:UnitSphere d,f (r • u.1) ∂sphereSurface d)) (Ioi 0):=by
  have h:= (spherePolar_product_integrable hd hf).integral_prod_right
  unfold Measure.volumeIoiPow at h
  have h' := (integrable_withDensity_iff_integrable_smul'
    (f:=fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))) (by fun_prop)
    (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top))).mp h
  have he : (fun r:Ioi (0:ℝ)=>(ENNReal.ofReal (r.1^(d-1))).toReal •
    ∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d) =
    fun r:Ioi (0:ℝ)=>r.1^(d-1)*∫ u:UnitSphere d,f (r.1 • u.1) ∂sphereSurface d:=by
    funext r
    rw [ENNReal.toReal_ofReal (pow_nonneg r.2.out.le _),smul_eq_mul]
  rw [he] at h'
  exact (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr h'

lemma spherePolar_slice_integrable {d:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:Integrable f volume):
    ∀ᵐ r∂volume.restrict (Ioi (0:ℝ)),Integrable (fun u:UnitSphere d=>f (r • u.1)) (sphereProb d):=by
  have h:∀ᵐ r ∂Measure.volumeIoiPow (d-1), Integrable (fun u:UnitSphere d=>f (r.1 • u.1)) (sphereSurface d):=
    (spherePolar_product_integrable hd hf).prod_left_ae
  unfold Measure.volumeIoiPow at h
  have h' : ∀ᵐ r:Ioi (0:ℝ) ∂(volume.comap (Subtype.val : Ioi (0:ℝ)→ℝ)),Integrable (fun u:UnitSphere d=>f (r.1 • u.1)) (sphereSurface d):=by
    rw [ae_withDensity_iff (by fun_prop : Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^(d-1))))] at h
    -- volume on positive radius is the comap measure
    filter_upwards [h] with r hr
    exact hr (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos r.2.out _))
  have h'' : ∀ᵐ r∂volume.restrict (Ioi (0:ℝ)),Integrable (fun u:UnitSphere d=>f (r • u.1)) (sphereSurface d):=
    (ae_restrict_iff_subtype measurableSet_Ioi).mpr h'
  filter_upwards [h''] with r hr
  unfold sphereProb
  exact hr.smul_measure (ENNReal.inv_ne_top.mpr (sphereMass_pos hd).ne')

#print axioms spherePolar_outer_integrable
#print axioms spherePolar_slice_integrable
end
end R248.Actual
