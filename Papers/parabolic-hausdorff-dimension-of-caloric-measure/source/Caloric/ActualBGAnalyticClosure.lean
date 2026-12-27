import Caloric.ActualBGMaximum
import Caloric.ActualMollifiedHeatEquation
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Closure of analytic hypertemperatures under increasing limits
and local-uniform classical approximation. In particular a true
bounded Brownian exit payoff, once shown locally approximable by
smooth caloric functions, may be added to genuine C² nonnegative
supersolutions and to their polar series without assuming analytic
resolutivity. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1800000

def bgLocalCaloricApprox {n:ℕ}(Ω:Set (SpaceTime n))(u:SpaceTime n→ℝ):Prop:=
  ∀K:Set (OrdinaryST n),IsCompact K→paraMake '' K⊆Ω→
    ∀η:ℝ,0<η→∃g:OrdinaryST n→ℝ,ContDiff ℝ 2 g ∧
      (∀z∈K,physDefect g z=0) ∧ ∀z∈K,‖g z-u (paraMake z)‖≤η

theorem bgSmooth_add_defect {n:ℕ}{f g:OrdinaryST n→ℝ}
    (hf:ContDiff ℝ 2 f)(hg:ContDiff ℝ 2 g)(z:OrdinaryST n):
    physDefect (fun y=>f y+g y) z=physDefect f z+physDefect g z:=by
  have h1 (e:OrdinaryST n)(y:OrdinaryST n):ordinaryPartial e (fun y=>f y+g y) y
      =ordinaryPartial e f y+ordinaryPartial e g y:=by
    unfold ordinaryPartial
    change fderiv ℝ (f+g) y e=_
    rw [fderiv_add (hf.differentiable (by norm_num) y) (hg.differentiable (by norm_num) y)]
    rfl
  have h2 (e:OrdinaryST n):ordinarySecond e (fun y=>f y+g y) z=
      ordinarySecond e f z+ordinarySecond e g z:=by
    unfold ordinarySecond
    rw [funext (h1 e)]
    change fderiv ℝ (ordinaryPartial e f+ordinaryPartial e g) z e=ordinarySecond e f z+ordinarySecond e g z
    rw [fderiv_add ((ordinaryPartial_contDiff e hf).differentiable (by norm_num) z)
        ((ordinaryPartial_contDiff e hg).differentiable (by norm_num) z)]
    rfl
  unfold physDefect physLap
  simp_rw [h1,h2,Finset.sum_add_distrib]
  ring

theorem bg_add_smooth_supersolution_of_approx {n:ℕ}{Ω:Set (SpaceTime n)}
    {u:SpaceTime n→ℝ}(hu:ContinuousOn u Ω)(hApprox:bgLocalCaloricApprox Ω u)
    (v:OrdinaryST n→ℝ)(hv:ContDiff ℝ 2 v)(hV:∀z,physDefect v z≤0):
    bgHypertemperature Ω (fun z=>((u z+v (paraValue z):ℝ):EReal)):=by
  have hCont:ContinuousOn (fun z=>((u z+v (paraValue z):ℝ):EReal)) Ω:=
    continuous_coe_real_ereal.comp_continuousOn (hu.add (hv.continuous.comp continuous_paraValue).continuousOn)
  refine ⟨hCont.lowerSemicontinuousOn,?_⟩
  intro x r a b hr hab hSub h hh hTemp hB z hz
  apply EReal.coe_le_coe_iff.mpr
  apply le_of_forall_pos_le_add
  intro η hη
  let K:=bgClosedCylinder x r a b
  obtain ⟨g,hg,hP,hG⟩:=hApprox K (bgClosedCylinder_compact x r a b) hSub (η/2) (half_pos hη)
  let w (y:OrdinaryST n):ℝ:=g y+v y+η/2
  have hw:ContDiff ℝ 2 w:=(hg.add hv).add contDiff_const
  have hW:∀y∈bgCylinder x r a b,physDefect w y≤0:=by
    intro y hy
    rw [show w=(fun y=>g y+v y+η/2) from rfl,physDefect_add_const (hg.add hv),
      bgSmooth_add_defect hg hv,hP y (bgCylinder_subset_closed _ _ _ _ hy),zero_add]
    exact hV y
  have hB':∀y∈bgParabolicCylinderBoundary x r a b,(h y:EReal)≤(w y:EReal):=by
    intro y hy
    have h:=hG y (bgParabolicCylinderBoundary_subset x r a b hab.le hy)
    rw [Real.norm_eq_abs,abs_le] at h
    apply EReal.coe_le_coe_iff.mpr
    have h0:=EReal.coe_le_coe_iff.mp (hB y hy)
    simp only [paraValue_make] at h0
    unfold w
    linarith
  have hcomp:h z≤w z:=bg_classical_comparison x hr hab hh hw.continuous.continuousOn
    (bgC21_lineRegular (isOpen_ball.prod isOpen_Ioo) hTemp.1) (bgSmooth_lineRegular hw)
    (fun y hy=>by rw [hTemp.2 y hy,bgSmooth_lineDefect_eq hw y];exact hW y hy)
    (fun y hy=>EReal.coe_le_coe_iff.mp (hB' y hy)) z hz
  have hE:=hG z (bgCylinder_subset_closed _ _ _ _ hz)
  rw [Real.norm_eq_abs,abs_le] at hE
  simp only [paraValue_make]
  unfold w at hcomp
  linarith

/-- Monotone supremum of real continuous functions below an EReal
function; compactness upgrades the pointwise strict comparisons to
one common partial index. -/
theorem bg_compact_monotone_threshold {X:Type*}[TopologicalSpace X]
    {K:Set X}(hK:IsCompact K)(f:ℕ→X→ℝ)(hf:∀j,ContinuousOn (f j) K)
    (hm:∀x∈K,Monotone (fun j=>f j x))
    (g:X→ℝ)(hg:ContinuousOn g K)
    (h:∀x∈K,∃j,g x<f j x):
    ∃N,∀x∈K,g x≤f N x:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let U (j:ℕ):Set K:={x|g x<f j x}
  have hU (j:ℕ):IsOpen (U j):=isOpen_lt (continuousOn_iff_continuous_restrict.mp hg)
    (continuousOn_iff_continuous_restrict.mp (hf j))
  have hCover:⋃j,U j=univ:=eq_univ_of_forall fun x=>by
    obtain ⟨j,hj⟩:=h x x.property
    exact mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover U hU (by rw [hCover])
  refine ⟨s.sup id,?_⟩
  intro x hx
  have hS: (⟨x,hx⟩:K)∈⋃j∈s,U j:=hs (mem_univ _)
  obtain ⟨j,hj⟩:=mem_iUnion.mp hS
  obtain ⟨hjS,hjx⟩:=mem_iUnion.mp hj
  exact hjx.le.trans (hm x hx (Finset.le_sup (f:=id) hjS))

theorem bg_increasing_real_hypertemperature {n:ℕ}{Ω:Set (SpaceTime n)}
    (f:ℕ→SpaceTime n→ℝ)(hc:∀j,ContinuousOn (f j) Ω)
    (hm:∀z∈Ω,Monotone (fun j=>f j z))
    (hf:∀j,bgHypertemperature Ω (fun z=>(f j z:EReal))):
    bgHypertemperature Ω (fun z=>⨆j,(f j z:EReal)):=by
  refine ⟨lowerSemicontinuousOn_iSup (fun j=>(hf j).1),?_⟩
  intro x r a b hr hab hSub h hh hTemp hB z hz
  apply le_of_forall_lt
  intro y hy
  -- first establish every positive real epsilon margin. EReal
  -- may be top, but finite h z allows the ordinary epsilon test.
  by_cases hybot:y=⊥
  · subst y
    exact (EReal.bot_lt_coe (f 0 (paraMake z))).trans_le (le_iSup (fun j=>(f j (paraMake z):EReal)) 0)
  have hytop:y≠⊤:=ne_top_of_lt hy
  let η:ℝ:=(h z-y.toReal)/2
  have hyR:y.toReal<h z:=by
    rw [←EReal.coe_lt_coe_iff, EReal.coe_toReal hytop hybot]
    exact hy
  have hη:0<η:=half_pos (sub_pos.mpr hyR)
  let K:=bgParabolicCylinderBoundary x r a b
  have hK:=bgParabolicCylinderBoundary_compact x r a b
  have hKSub:paraMake '' K⊆Ω:=by
    rintro _ ⟨w,hw,rfl⟩
    exact hSub ⟨w,bgParabolicCylinderBoundary_subset x r a b hab.le hw,rfl⟩
  have hC (j:ℕ):ContinuousOn (fun w:OrdinaryST n=>f j (paraMake w)) K:=
    (hc j).comp continuous_paraMake.continuousOn (fun w hw=>hKSub ⟨w,hw,rfl⟩)
  have hm'(w:OrdinaryST n)(hw:w∈K):Monotone (fun j=>f j (paraMake w)):=
    hm _ (hKSub ⟨w,hw,rfl⟩)
  have hhK:ContinuousOn (fun w=>h w-η) K:=
    (hh.mono (bgParabolicCylinderBoundary_subset x r a b hab.le)).sub continuousOn_const
  have hCov:∀w∈K,∃j,h w-η<f j (paraMake w):=by
    intro w hw
    have hL:((h w-η:ℝ):EReal)<⨆j,(f j (paraMake w):EReal):=
      (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hη)).trans_le (hB w hw)
    obtain ⟨j,hj⟩:=lt_iSup_iff.mp hL
    exact ⟨j,EReal.coe_lt_coe_iff.mp hj⟩
  obtain ⟨N,hN⟩:=bg_compact_monotone_threshold hK (fun j w=>f j (paraMake w))
    hC hm' (fun w=>h w-η) hhK hCov
  have hShift:ContinuousOn (fun w=>h w-η) (bgClosedCylinder x r a b):=hh.sub continuousOn_const
  -- Subtracting a constant preserves all literal C^{2,1} derivatives.
  have hShiftTemp:bgClassicalTemperature (bgCylinder x r a b) (fun w=>h w-η):=by
    have hR:=hTemp.1
    refine ⟨⟨hR.1.sub continuousOn_const,fun t=>(hR.2.1 t).sub contDiffOn_const,
      fun q=>(hR.2.2.1 q).sub contDiffOn_const,?_⟩,?_⟩
    · -- First and second spatial derivatives of a constant vanish
      -- on the open cylinder. Use the open slice ContDiffAt.
      have he (w:OrdinaryST n)(hw:w∈bgCylinder x r a b):
          fderiv ℝ (fun q:Spatial n=>h (q,w.2)-η) w.1=
          fderiv ℝ (fun q:Spatial n=>h (q,w.2)) w.1:=by
        have ht:ball x r∈𝓝 w.1:=isOpen_ball.mem_nhds hw.1
        have hhAt:ContDiffAt ℝ 2 (fun q:Spatial n=>h (q,w.2)) w.1:=
          (hR.2.1 w.2).contDiffAt (Filter.mem_of_superset ht fun q hq=>⟨hq,hw.2⟩)
        exact (hhAt.differentiableAt (by norm_num)).hasFDerivAt.sub_const η |>.fderiv
      have he₂ (w:OrdinaryST n)(hw:w∈bgCylinder x r a b):
          fderiv ℝ (fun q:Spatial n=>fderiv ℝ (fun s:Spatial n=>h (s,w.2)-η) q) w.1=
          fderiv ℝ (fun q:Spatial n=>fderiv ℝ (fun s:Spatial n=>h (s,w.2)) q) w.1:=by
        apply Filter.EventuallyEq.fderiv_eq
        filter_upwards [isOpen_ball.mem_nhds hw.1] with q hq
        exact he (q,w.2) ⟨hq,hw.2⟩
      have ht (w:OrdinaryST n)(hw:w∈bgCylinder x r a b):
          bgTimePartial (fun s=>h s-η) w=bgTimePartial h w:=by
        have hhAt:ContDiffAt ℝ 1 (fun t:ℝ=>h (w.1,t)) w.2:=
          (hR.2.2.1 w.1).contDiffAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hw.2) fun t ht=>⟨hw.1,ht⟩)
        exact ((hhAt.differentiableAt (by norm_num)).hasDerivAt.sub_const η).deriv
      exact ⟨hR.2.2.2.1.congr (fun w hw=>he w hw),
        hR.2.2.2.2.1.congr (fun w hw=>he₂ w hw),
        hR.2.2.2.2.2.congr (fun w hw=>ht w hw)⟩
    · intro w hw
      have hr0:=bgC21_lineRegular (isOpen_ball.prod isOpen_Ioo) hTemp.1 w hw
      have ht:=hr0.1.hasDerivAt.sub_const η
      have h2 (i:Fin n):bgSpaceSecond (fun w=>h w-η) w i=bgSpaceSecond h w i:=by
        unfold bgSpaceSecond bgSpatialLine
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [(hr0.2 i).eventually (by norm_num)] with t ht
        exact ((ht.differentiableAt (by norm_num)).hasDerivAt.sub_const η).deriv
      simp only [bgLineDefect,h2,bgTimePartial,ht.deriv]
      exact hTemp.2 w hw
  have hCompare:((h z-η:ℝ):EReal)≤(f N (paraMake z):EReal):=
    (hf N).2 x r a b hr hab hSub _ hShift hShiftTemp
      (fun w hw=>EReal.coe_le_coe_iff.mpr (hN w hw)) z hz
  have hy':y<((h z-η:ℝ):EReal):=by
    rw [←EReal.coe_toReal hytop hybot,EReal.coe_lt_coe_iff]
    unfold η
    linarith
  exact hy'.trans_le (hCompare.trans (le_iSup (fun j=>(f j (paraMake z):EReal)) N))

end Caloric.Actual
