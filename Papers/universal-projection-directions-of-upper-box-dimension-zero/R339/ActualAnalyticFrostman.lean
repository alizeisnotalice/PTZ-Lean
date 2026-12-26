import R339.FrostmanEuclideanMeasure
import R339.ActualLawTransfer
import R339.ActualFinalReceiver
namespace R339.Actual
open R339.Frostman MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma analytic_inter {D:ℕ}{E F:Set (Param D)}(hE:AnalyticSet E)(hF:AnalyticSet F):AnalyticSet (E∩F):=by
  let S:Bool→Set (Param D):=fun b=>if b then E else F
  have H:∀b:Bool,AnalyticSet (S b):=by intro b;cases b <;> simpa [S]
  convert AnalyticSet.iInter H using 1
  ext x
  simp [S, Bool.forall_bool, and_comm]
lemma dimH_affineScale_image {D:ℕ}{a:ℝ}(ha:a≠0)(b:Param D)(E:Set (Param D)):
    dimH (affineScale a b '' E)=dimH E:=by
  refine le_antisymm ((affineScale_lipschitz a b).dimH_image_le E) ?_
  have h:affineInv a b '' (affineScale a b '' E)=E:=by
    rw [Set.image_image,show (fun x=>affineInv a b (affineScale a b x))=id from funext (affineInv_leftInverse ha b),Set.image_id]
  have H:dimH (affineInv a b '' (affineScale a b '' E))≤dimH (affineScale a b '' E):=
    (affineInv_lipschitz a b).dimH_image_le _
  rwa [h] at H
lemma affineScale_frostman {D:ℕ}(σ:Measure (Param D)) (t:NNReal)(hF:Frostman σ t)
    {a:ℝ}(ha:0<a)(b:Param D):Frostman (σ.map (affineScale a b)) t:=by
  obtain ⟨C,hC,hF⟩:=hF
  refine ⟨C*ENNReal.ofReal (a⁻¹^(t:ℝ)),ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩
  intro x r hr
  rw [Measure.map_apply (affineScale_lipschitz a b).continuous.measurable measurableSet_ball,affineScale_preimage_ball ha]
  refine (hF (affineInv a b x) (r/a) (div_pos hr ha)).trans_eq ?_
  rw [div_eq_mul_inv,Real.mul_rpow hr.le (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  ring

/-- The actual analytic-set Frostman lemma for every finite Euclidean
dimension, all analytic sets (not merely Borel/compact), and every
positive t strictly below their Hausdorff dimension. -/
theorem actual_analytic_frostman (D:ℕ):AnalyticFrostmanInput D:=by
  intro E hE t ht hDim
  let U:ℕ→Set (Param D):=fun M=>E∩ball 0 (M:ℝ)
  have hUnion:(⋃M:ℕ,U M)=E:=by
    apply subset_antisymm (iUnion_subset fun M=>inter_subset_left)
    intro x hx
    obtain ⟨M,hM⟩:=exists_nat_gt (dist x (0:Param D))
    exact mem_iUnion.mpr ⟨M,⟨hx,hM⟩⟩
  have hM:∃M:ℕ,(t:ℝ≥0∞)<dimH (U M):=by
    by_contra! h
    have he:dimH E=⨆M:ℕ,dimH (U M):=by rw [←dimH_iUnion,hUnion]
    exact hDim.not_le (he ▸ iSup_le h)
  obtain ⟨M,hM⟩:=hM
  let a:=normalScale M
  let b:=normalShift D
  let f:=affineScale a b
  let g:=affineInv a b
  have ha:0<a:=normalScale_pos M
  have hf:Continuous f:=(affineScale_lipschitz a b).continuous
  have hg:Continuous g:=(affineInv_lipschitz a b).continuous
  have hU:AnalyticSet (U M):=analytic_inter hE measurableSet_ball.analyticSet
  have hImageDim:(t:ℝ≥0∞)<dimH (f '' U M):=by rwa [dimH_affineScale_image ha.ne' b]
  have hCube:f '' U M⊆unitCube D:=by rintro _ ⟨x,hx,rfl⟩;exact normal_on_ball M hx.2
  obtain ⟨K,hKSub,hK,σ,hσ,hKFull,hF⟩:=unitCube_analytic_frostman (f '' U M) (hU.image_of_continuous hf) hCube t ht hImageDim
  letI:IsProbabilityMeasure σ:=hσ
  let ν:=σ.map g
  let L:=g '' K
  have hL:IsCompact L:=hK.image hg
  refine ⟨L,?_,hL,ν,isProbabilityMeasure_map hg.measurable.aemeasurable,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩:=hKSub hy
    change affineInv a b (affineScale a b x)∈E
    rw [affineInv_leftInverse ha.ne' b x]
    exact hx.1
  · rw [Measure.map_apply hg.measurable hL.measurableSet.compl]
    exact measure_mono_null (fun y hy hyK=>hy ⟨y,hyK,rfl⟩) hKFull
  · change Frostman (σ.map (affineInv a b)) t
    rw [affineInv_eq_affineScale]
    exact affineScale_frostman σ t hF (inv_pos.mpr ha) _

/-- The complete R339 receiver with *only* the explicitly named CSWZ
2026 discrete projection theorem left as a literature input. The
analytic Frostman theorem is a fully proved Lean declaration here. -/
theorem actual_grassmann_full_law_of_CSWZ {k m B:ℕ}(hk:0<k)(hm:0 < m)(hB:3≤ B)
    (hCSWZ:CSWZDiscreteInput B k m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν∧UniversalAnalyticSetProperty k m ν:=
  actual_grassmann_full_law_of_CSWZ_Frostman hk hm hB hCSWZ (actual_analytic_frostman (k+m))
end
end R339.Actual
