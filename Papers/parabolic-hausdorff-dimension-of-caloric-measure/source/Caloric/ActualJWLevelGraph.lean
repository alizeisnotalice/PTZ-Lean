import Caloric.ActualJWLevelAnnulus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Continuous level graph from a genuine compact radial interval.
This is the elementary topology behind the non-boundary branch
of JW §3. It avoids assuming a preexisting smooth Jordan curve or
that an implicit maximal arc cannot hit the outer circle. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

theorem jw_continuous_monotone_level_root {T:Type*}[TopologicalSpace T]
    (F:T→ℝ→ℝ){a b h:ℝ}(hab:a<b)
    (hCont:ContinuousOn (fun p:T×ℝ=>F p.1 p.2) (univ×ˢ Icc a b))
    (hMono:∀x:T,StrictMonoOn (F x) (Icc a b))
    (hEnds:∀x:T,F x a<h ∧ h<F x b):
    ∃ρ:T→ℝ,Continuous ρ ∧ ∀x,ρ x∈Ioo a b ∧ F x (ρ x)=h:=by
  have hSlice (x:T):ContinuousOn (F x) (Icc a b):=
    hCont.comp ((continuous_const.prodMk continuous_id).continuousOn)
      (fun y hy=>⟨mem_univ _,hy⟩)
  have hExist (x:T):∃t:ℝ,t∈Ioo a b ∧ F x t=h:=by
    obtain ⟨t,ht,he⟩:=intermediate_value_Icc hab.le (hSlice x)
      (show h∈Icc (F x a) (F x b) from ⟨(hEnds x).1.le,(hEnds x).2.le⟩)
    refine ⟨t,⟨?_,?_⟩,he⟩
    · by_contra! hn
      have heq:t=a:=le_antisymm hn ht.1
      rw [heq] at he
      exact (hEnds x).1.ne he
    · by_contra! hn
      have heq:t=b:=le_antisymm ht.2 hn
      rw [heq] at he
      exact (hEnds x).2.ne he.symm
  choose ρ hρ using hExist
  refine ⟨ρ,?_,hρ⟩
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff']
  intro ε hε
  let d:=min (ε/2) (min ((ρ x-a)/2) ((b-ρ x)/2))
  have hd:0<d:=lt_min (half_pos hε) (lt_min
    (half_pos (sub_pos.mpr (hρ x).1.1)) (half_pos (sub_pos.mpr (hρ x).1.2)))
  have hdε:d≤ε/2:=min_le_left _ _
  have hdA:d≤(ρ x-a)/2:=(min_le_right _ _).trans (min_le_left _ _)
  have hdB:d≤(b-ρ x)/2:=(min_le_right _ _).trans (min_le_right _ _)
  let l:=ρ x-d
  let u:=ρ x+d
  have hl:l∈Icc a b:=by
    change a≤ρ x-d ∧ ρ x-d≤b
    constructor <;> linarith [(hρ x).1.1,(hρ x).1.2]
  have hu:u∈Icc a b:=by
    change a≤ρ x+d ∧ ρ x+d≤b
    constructor <;> linarith [(hρ x).1.1,(hρ x).1.2]
  have hX:ρ x∈Icc a b:=Ioo_subset_Icc_self (hρ x).1
  have hL:F x l<h:=by
    rw [←(hρ x).2]
    exact hMono x hl hX (by unfold l;linarith)
  have hU:h<F x u:=by
    rw [←(hρ x).2]
    exact hMono x hX hu (by unfold u;linarith)
  have hHorizontal (t:ℝ)(ht:t∈Icc a b):Continuous (fun y:T=>F y t):=
    continuousOn_univ.mp (hCont.comp ((continuous_id.prodMk continuous_const).continuousOn)
      (fun y _=>⟨mem_univ _,ht⟩))
  have hEvL:∀ᶠy in 𝓝 x,F y l<h:=
    (hHorizontal l hl).continuousAt.eventually (Iio_mem_nhds hL)
  have hEvU:∀ᶠy in 𝓝 x,h<F y u:=
    (hHorizontal u hu).continuousAt.eventually (Ioi_mem_nhds hU)
  filter_upwards [hEvL,hEvU] with y hyL hyU
  have hy:ρ y∈Icc a b:=Ioo_subset_Icc_self (hρ y).1
  have hR1:l<ρ y:=by
    by_contra! hh
    have hb':= (hMono y).monotoneOn hy hl hh
    rw [(hρ y).2] at hb'
    exact hyL.not_ge hb'
  have hR2:ρ y<u:=by
    by_contra! hh
    have hb':=(hMono y).monotoneOn hu hy hh
    rw [(hρ y).2] at hb'
    exact hyU.not_ge hb'
  rw [Real.dist_eq,abs_lt]
  change ρ x-d<ρ y at hR1
  change ρ y<ρ x+d at hR2
  exact ⟨by linarith,by linarith⟩

abbrev jwUnitDirections:= {e:ℂ // ‖e‖=1}

def jwClosedAnnulus (c:ℂ)(a b:ℝ):Set ℂ:={z|a≤‖z-c‖ ∧ ‖z-c‖≤b}

theorem jwPolar_norm (c:ℂ)(e:jwUnitDirections){t:ℝ}(ht:0≤t):
    ‖c+t • e.val-c‖=t:=by
  rw [show c+t • e.val-c=t • e.val by abel,norm_smul,Real.norm_of_nonneg ht,e.property,mul_one]

/-- Actual continuous injective radial parametrization of a level
inside the annulus, without supposing the Jordan curve in advance. -/
theorem jw_level_radial_graph (G:ℂ→ℝ)(c:ℂ){a b h:ℝ}(ha:0<a)(hab:a<b)
    (hCont:ContinuousOn G (jwClosedAnnulus c a b))
    (hMono:∀e:jwUnitDirections,StrictMonoOn (fun t:ℝ=>G (c+t • e.val)) (Icc a b))
    (hEnds:(∀z:ℂ,‖z-c‖=a→G z<h) ∧ (∀z:ℂ,‖z-c‖=b→h<G z)):
    ∃ρ:jwUnitDirections→ℝ,
      Continuous ρ ∧
      (∀e,ρ e∈Ioo a b ∧ G (c+ρ e • e.val)=h) ∧
      Continuous (fun e=>c+ρ e • e.val) ∧ Function.Injective (fun e=>c+ρ e • e.val):=by
  let F (e:jwUnitDirections)(t:ℝ):ℝ:=G (c+t • e.val)
  have hMap:Continuous (fun p:jwUnitDirections×ℝ=>c+p.2 • p.1.val):=
    continuous_const.add (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
  have hF:ContinuousOn (fun p:jwUnitDirections×ℝ=>F p.1 p.2) (univ×ˢ Icc a b):=
    hCont.comp hMap.continuousOn (fun p hp=>by
      change a≤‖c+p.2 • p.1.val-c‖ ∧ ‖c+p.2 • p.1.val-c‖≤b
      rw [jwPolar_norm c p.1 (ha.le.trans hp.2.1)]
      exact hp.2)
  have hE:∀e:jwUnitDirections,F e a<h ∧ h<F e b:=fun e=>
    ⟨hEnds.1 _ (jwPolar_norm c e ha.le),hEnds.2 _ (jwPolar_norm c e (ha.le.trans hab.le))⟩
  obtain ⟨ρ,hρC,hρ⟩:=jw_continuous_monotone_level_root F hab hF hMono hE
  refine ⟨ρ,hρC,hρ,continuous_const.add (hρC.smul continuous_subtype_val),?_⟩
  intro e e' he
  have he₀:‖c+ρ e • e.val-c‖=‖c+ρ e' • e'.val-c‖:=congrArg (fun z:ℂ=>‖z-c‖) he
  rw [jwPolar_norm c e (ha.le.trans (hρ e).1.1.le),
      jwPolar_norm c e' (ha.le.trans (hρ e').1.1.le)] at he₀
  have hpos:0<ρ e:=ha.trans (hρ e).1.1
  apply Subtype.ext
  have hsmul:ρ e • e.val=ρ e • e'.val:=by
    change c+ρ e • e.val=c+ρ e' • e'.val at he
    rw [←he₀] at he
    exact add_left_cancel he
  have hh:=congrArg (fun z:ℂ=>(ρ e)⁻¹ • z) hsmul
  simpa only [smul_smul,inv_mul_cancel₀ hpos.ne',one_smul] using hh

end Caloric.Actual
