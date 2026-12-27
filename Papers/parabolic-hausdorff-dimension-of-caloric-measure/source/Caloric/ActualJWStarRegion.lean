import Caloric.ActualJWLevelGraph
import Mathlib.Analysis.Convex.PathConnected

/-! The actual compact star region enclosed by a genuine radial
graph, including its precise frontier and connectedness. It supplies
the plateau pieces for the independent critical-height merge count.
No Jordan curve theorem or assumed classification of the enclosed
region is needed. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwStarRegion (c:ℂ)(σ:jwUnitDirections→ℝ):Set ℂ:=
  (fun p:jwUnitDirections×ℝ=>c+(p.2*σ p.1) • p.1.val) '' (univ×ˢ Icc 0 1)

def jwUnitFromCenter (c z:ℂ):jwUnitDirections:=
  if hz:z=c then ⟨1,norm_one⟩ else
    ⟨‖z-c‖⁻¹ • (z-c),by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))]⟩

theorem jwUnitFromCenter_reconstruct {c z:ℂ}(hz:z≠c):
    z=c+‖z-c‖ • (jwUnitFromCenter c z).val:=by
  rw [jwUnitFromCenter,dif_neg hz]
  simp only [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),one_smul]
  abel

theorem jwUnitFromCenter_radial (c:ℂ)(e:jwUnitDirections){t:ℝ}(ht:0<t):
    jwUnitFromCenter c (c+t • e.val)=e:=by
  have hN:=jwPolar_norm c e ht.le
  have hNe:c+t • e.val≠c:=by
    intro hh
    rw [hh,sub_self,norm_zero] at hN
    exact ht.ne' hN.symm
  apply Subtype.ext
  rw [jwUnitFromCenter,dif_neg hNe]
  change ‖c+t • e.val-c‖⁻¹ • (c+t • e.val-c)=e.val
  rw [hN,show c+t • e.val-c=t • e.val by abel,smul_smul,
    inv_mul_cancel₀ ht.ne',one_smul]

set_option maxHeartbeats 1800000 in
theorem jwUnitFromCenter_continuousAt {c z:ℂ}(hz:z≠c):ContinuousAt (jwUnitFromCenter c) z:=by
  have hN:‖z-c‖≠0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  have hC:ContinuousAt (fun w:ℂ=>‖w-c‖⁻¹ • (w-c)) z:=
    ((continuous_id.sub continuous_const).norm.continuousAt.inv₀ hN).smul
      ((continuous_id.sub continuous_const).continuousAt)
  have hEq:(fun w=>‖w-c‖⁻¹ • (w-c))=ᶠ[𝓝 z](fun w=>(jwUnitFromCenter c w).val):=by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    rw [jwUnitFromCenter,dif_neg (show w≠c from hw)]
  have hV:ContinuousAt (fun w=>(jwUnitFromCenter c w).val) z:=hC.congr hEq
  have hi:Topology.IsInducing ((↑):jwUnitDirections→ℂ):=Topology.IsInducing.subtypeVal (t:={e:ℂ|‖e‖=1})
  exact hi.continuousAt_iff.mpr hV

theorem jwStarRegion_compact (c:ℂ)(σ:jwUnitDirections→ℝ)(hσ:Continuous σ):
    IsCompact (jwStarRegion c σ):=by
  have hS:IsCompact ({e:ℂ|‖e‖=1}) :=by
    simpa [sphere,dist_eq_norm] using (isCompact_sphere (0:ℂ) 1)
  letI:CompactSpace jwUnitDirections:=isCompact_iff_compactSpace.mp hS
  have hC:Continuous (fun p:jwUnitDirections×ℝ=>c+(p.2*σ p.1) • p.1.val):=
    continuous_const.add ((continuous_snd.mul (hσ.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_fst))
  exact (isCompact_univ.prod isCompact_Icc).image hC

theorem jwStarRegion_center (c:ℂ)(σ:jwUnitDirections→ℝ):c∈jwStarRegion c σ:=by
  refine ⟨(⟨1,norm_one⟩,0),⟨mem_univ _,by simp⟩,?_⟩
  simp

theorem jwStarRegion_starConvex (c:ℂ)(σ:jwUnitDirections→ℝ):
    StarConvex ℝ c (jwStarRegion c σ):=by
  rintro y ⟨⟨e,t⟩,ht,rfl⟩ a b ha hb hab
  have hb1:b≤1:=by linarith
  have ht₀:0≤t:=ht.2.1
  have ht₁:t≤1:=ht.2.2
  refine ⟨(e,b*t),⟨mem_univ _,⟨mul_nonneg hb ht₀,
    (mul_le_mul_of_nonneg_left ht₁ hb).trans (by simpa using hb1)⟩⟩,?_⟩
  change c+(b*t*σ e) • e.val=a • c+b • (c+(t*σ e) • e.val)
  rw [smul_add,←add_assoc,←add_smul,hab,one_smul,smul_smul,mul_assoc]

theorem jwStarRegion_connected (c:ℂ)(σ:jwUnitDirections→ℝ):
    IsConnected (jwStarRegion c σ):=
  ((jwStarRegion_starConvex c σ).isPathConnected (jwStarRegion_center c σ)).isConnected

theorem jwStarRegion_mem_noncenter (c z:ℂ)(σ:jwUnitDirections→ℝ)(hPos:∀e,0<σ e)
    (hz:z≠c):z∈jwStarRegion c σ ↔ ‖z-c‖≤σ (jwUnitFromCenter c z):=by
  constructor
  · rintro ⟨⟨e,t⟩,ht,rfl⟩
    change c+(t*σ e) • e.val≠c at hz
    change ‖c+(t*σ e) • e.val-c‖≤σ (jwUnitFromCenter c (c+(t*σ e) • e.val))
    have ht₀:0≤t:=ht.2.1
    have ht₁:t≤1:=ht.2.2
    have htp:0<t*σ e:=by
      apply lt_of_le_of_ne (mul_nonneg ht₀ (hPos e).le)
      intro h
      rw [←h,zero_smul,add_zero] at hz
      exact hz rfl
    rw [jwPolar_norm c e htp.le,jwUnitFromCenter_radial c e htp]
    exact (mul_le_mul_of_nonneg_right ht₁ (hPos e).le).trans (by simp)
  · intro h
    let e:=jwUnitFromCenter c z
    let t:=‖z-c‖/σ e
    have ht:0≤t ∧ t≤1:=
      ⟨div_nonneg (norm_nonneg _) (hPos e).le,(div_le_one (hPos e)).mpr h⟩
    refine ⟨(e,t),⟨mem_univ _,ht⟩,?_⟩
    change c+(t*σ e) • e.val=z
    rw [show t*σ e=‖z-c‖ by unfold t;field_simp [(hPos e).ne']]
    exact (jwUnitFromCenter_reconstruct hz).symm

theorem jwStarRegion_closedBall_subset (c:ℂ)(σ:jwUnitDirections→ℝ){α:ℝ}
    (hα:0<α)(hLow:∀e,α≤σ e):closedBall c α⊆jwStarRegion c σ:=by
  intro z hz
  by_cases he:z=c
  · simpa [he] using jwStarRegion_center c σ
  apply (jwStarRegion_mem_noncenter c z σ (fun e=>hα.trans_le (hLow e)) he).mpr
  have hh:‖z-c‖≤α:=by simpa [mem_closedBall,dist_eq_norm] using hz
  exact hh.trans (hLow _)

theorem jwStarRegion_subset_closedBall (c:ℂ)(σ:jwUnitDirections→ℝ){L:ℝ}
    (hPos:∀e,0≤σ e)(hUp:∀e,σ e≤L):jwStarRegion c σ⊆closedBall c L:=by
  rintro z ⟨⟨e,t⟩,ht,rfl⟩
  rw [mem_closedBall,dist_eq_norm,jwPolar_norm c e (mul_nonneg ht.2.1 (hPos e))]
  exact ((mul_le_mul_of_nonneg_right ht.2.2 (hPos e)).trans (by simp)).trans (hUp e)

theorem jwStarRegion_interior_strict (c z:ℂ)(σ:jwUnitDirections→ℝ)
    (hσ:Continuous σ)(hPos:∀e,0<σ e)(hz:z≠c)(hR:‖z-c‖<σ (jwUnitFromCenter c z)):
    z∈interior (jwStarRegion c σ):=by
  have hD:ContinuousAt (σ∘jwUnitFromCenter c) z:=
    hσ.continuousAt.comp (jwUnitFromCenter_continuousAt hz)
  -- The inequality is the preimage of the positive halfline under
  -- the continuous-at difference, so its neighborhood is genuine.
  have hT:ContinuousAt (fun w=>σ (jwUnitFromCenter c w)-‖w-c‖) z:=
    hD.sub (continuous_id.sub continuous_const).norm.continuousAt
  have hEv:=hT.eventually (Ioi_mem_nhds (sub_pos.mpr hR))
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hEv,isOpen_compl_singleton.mem_nhds hz] with w hw hwNe
  exact (jwStarRegion_mem_noncenter c w σ hPos hwNe).mpr (sub_pos.mp hw).le

theorem jwStarRegion_frontier_subset_graph (c:ℂ)(σ:jwUnitDirections→ℝ)
    (hσ:Continuous σ){α:ℝ}(hα:0<α)(hLow:∀e,α≤σ e):
    frontier (jwStarRegion c σ)⊆Set.range (fun e=>c+σ e • e.val):=by
  have hPos:∀e,0<σ e:=fun e=>hα.trans_le (hLow e)
  have hC:=jwStarRegion_compact c σ hσ
  intro z hz
  rw [hC.isClosed.frontier_eq] at hz
  have hzNe:z≠c:=by
    intro he
    subst z
    apply hz.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (ball_mem_nhds c hα)
      (ball_subset_closedBall.trans (jwStarRegion_closedBall_subset c σ hα hLow)))
  have hR:‖z-c‖≤σ (jwUnitFromCenter c z):=
    (jwStarRegion_mem_noncenter c z σ hPos hzNe).mp hz.1
  have hEq:‖z-c‖=σ (jwUnitFromCenter c z):=by
    by_contra hh
    exact hz.2 (jwStarRegion_interior_strict c z σ hσ hPos hzNe (lt_of_le_of_ne hR hh))
  refine ⟨jwUnitFromCenter c z,?_⟩
  change c+σ (jwUnitFromCenter c z) • (jwUnitFromCenter c z).val=z
  rw [←hEq]
  exact (jwUnitFromCenter_reconstruct hzNe).symm

theorem jwStarRegion_graph_subset_frontier (c:ℂ)(σ:jwUnitDirections→ℝ)
    (hσ:Continuous σ)(hPos:∀e,0<σ e):
    Set.range (fun e=>c+σ e • e.val)⊆frontier (jwStarRegion c σ):=by
  have hC:=jwStarRegion_compact c σ hσ
  rintro z ⟨e,rfl⟩
  rw [frontier_eq_closure_inter_closure,hC.isClosed.closure_eq]
  constructor
  · refine ⟨(e,1),⟨mem_univ _,by simp⟩,?_⟩
    simp
  · have hN:σ e∈closure (Ioi (σ e)):=by rw [closure_Ioi];exact (le_refl (σ e) : σ e∈Ici (σ e))
    have hMap:Continuous (fun t:ℝ=>c+t • e.val):=
      continuous_const.add (continuous_id.smul continuous_const)
    have hImg:(c+σ e • e.val)∈closure ((fun t:ℝ=>c+t • e.val) '' Ioi (σ e)) :=
      mem_closure_image hMap.continuousAt hN
    apply closure_mono _ hImg
    rintro w ⟨t,ht,rfl⟩
    have ht':0<t:=(hPos e).trans ht
    have htNe:c+t • e.val≠c:=by
      intro hh
      have hn:=jwPolar_norm c e ht'.le
      rw [hh,sub_self,norm_zero] at hn
      exact ht'.ne' hn.symm
    intro h
    have hLe:‖c+t • e.val-c‖≤σ (jwUnitFromCenter c (c+t • e.val)):=
      (jwStarRegion_mem_noncenter c _ σ hPos htNe).mp h
    rw [jwPolar_norm c e ht'.le,jwUnitFromCenter_radial c e ht'] at hLe
    exact ht.not_ge hLe

theorem jwStarRegion_frontier_eq (c:ℂ)(σ:jwUnitDirections→ℝ)
    (hσ:Continuous σ){α:ℝ}(hα:0<α)(hLow:∀e,α≤σ e):
    frontier (jwStarRegion c σ)=Set.range (fun e=>c+σ e • e.val):=
  Subset.antisymm (jwStarRegion_frontier_subset_graph c σ hσ hα hLow)
    (jwStarRegion_graph_subset_frontier c σ hσ (fun e=>hα.trans_le (hLow e)))

end Caloric.Actual
