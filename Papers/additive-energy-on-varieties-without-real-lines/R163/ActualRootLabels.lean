import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! Root labels can be transported without globally choosing or ordering
the roots. Local sign changes give persistence, compactness of roots gives
the reverse inclusion. Hence the finite set of labels is locally constant. -/
namespace R163.Actual
open Set Filter
open scoped Topology BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 400000

def rootLabels {X A:Type*} (F:X×ℝ → ℝ) (L:X×ℝ → A) (z:X) : Set A :=
    (fun t:ℝ=>L (z,t)) '' {t:ℝ|F (z,t)=0}

theorem generic_root_labels_locally_constant {X A:Type*} [TopologicalSpace X]
    (F:X×ℝ → ℝ) (hF:Continuous F) (L:X×ℝ → A)
    (hfinite:∀ z,({t:ℝ|F (z,t)=0}:Set ℝ).Finite)
    (hbound:∀ z,∃ R:ℝ,∀ᶠ w in 𝓝 z,∀ t,F (w,t)=0→t∈Icc (-R) R)
    (hbracket:∀ z t,F (z,t)=0→∀ ε>0,∃ a b,
      t-ε<a ∧ a<b ∧ b<t+ε ∧ ((F (z,a)<0 ∧ 0<F (z,b))∨(F (z,b)<0 ∧ 0<F (z,a))))
    (hlabel:∀ z t,F (z,t)=0→∀ᶠ p in 𝓝 (z,t),L p=L (z,t)) :
    IsLocallyConstant (rootLabels F L) := by
  classical
  rw [IsLocallyConstant.iff_eventually_eq]
  intro z
  have hlo:∀ᶠ w in 𝓝 z,rootLabels F L z⊆rootLabels F L w := by
    have h : ∀ᶠ w in 𝓝 z, ∀ t ∈ ({t:ℝ|F (z,t)=0}:Set ℝ), L (z,t)∈rootLabels F L w := (hfinite z).eventually_all.mpr ?_
    · filter_upwards [h] with w hw
      rintro v ⟨t,ht,rfl⟩
      exact hw t ht
    · intro t ht
      change F (z,t)=0 at ht
      obtain ⟨U,hU,V,hV,hUV⟩:=mem_nhds_prod_iff.mp (hlabel z t ht)
      obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hV
      obtain ⟨a,b,ha,hab,hb,hsigns⟩:=hbracket z t ht ε hε
      have hsub:Icc a b⊆V:=by
        intro x hx
        apply hball
        rw [Metric.mem_ball,Real.dist_eq,abs_lt]
        exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
      have hca:Continuous (fun w=>F (w,a)):=hF.comp (continuous_id.prodMk continuous_const)
      have hcb:Continuous (fun w=>F (w,b)):=hF.comp (continuous_id.prodMk continuous_const)
      have he:∀ᶠ w in 𝓝 z,(F (w,a)<0∧0<F (w,b))∨(F (w,b)<0∧0<F (w,a)) := by
        rcases hsigns with h|h
        · filter_upwards [hca.continuousAt.eventually_lt continuousAt_const h.1,continuousAt_const.eventually_lt hcb.continuousAt h.2] with w h1 h2
          exact Or.inl ⟨h1,h2⟩
        · filter_upwards [hcb.continuousAt.eventually_lt continuousAt_const h.1,continuousAt_const.eventually_lt hca.continuousAt h.2] with w h1 h2
          exact Or.inr ⟨h1,h2⟩
      filter_upwards [hU,he] with w hw hw'
      have hcont:Continuous (fun t:ℝ=>F (w,t)):=hF.comp (continuous_const.prodMk continuous_id)
      have hzero:∃ x∈Icc a b,F (w,x)=0 := by
        rcases hw' with H|H
        · exact intermediate_value_Icc hab.le hcont.continuousOn ⟨H.1.le,H.2.le⟩
        · exact intermediate_value_Icc' hab.le hcont.continuousOn ⟨H.1.le,H.2.le⟩
      obtain ⟨x,hx,hFx⟩:=hzero
      have hp:(w,x)∈U×ˢ V:=⟨hw,hsub hx⟩
      exact ⟨x,hFx,hUV hp⟩
  have hup:∀ᶠ w in 𝓝 z,rootLabels F L w⊆rootLabels F L z := by
    obtain ⟨R,hR⟩:=hbound z
    let N:={p:X×ℝ|F p≠0∨L p∈rootLabels F L z}
    have hN:({z}:Set X)×ˢ Icc (-R) R⊆interior N := by
      rintro ⟨w,t⟩ ⟨hw,_⟩
      have he:w=z:=hw
      subst w
      rw [mem_interior_iff_mem_nhds]
      by_cases he:F (z,t)=0
      · have h := hlabel z t he
        filter_upwards [h] with p hp
        exact Or.inr (hp.symm ▸ (show L (z,t)∈rootLabels F L z from ⟨t,he,rfl⟩))
      · have h:=isOpen_ne_fun hF (continuous_const (y:=(0:ℝ)))
        exact Filter.mem_of_superset (h.mem_nhds he) (fun p hp=>Or.inl hp)
    obtain ⟨U,V,hU,hV,hz,hI,hUV⟩:=generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hN
    filter_upwards [hU.mem_nhds (hz (mem_singleton z)),hR] with w hw hwR
    rintro a ⟨t,ht,rfl⟩
    have hp:(w,t)∈U×ˢ V:=⟨hw,hI (hwR t ht)⟩
    have he:=interior_subset (hUV hp)
    exact he.resolve_left (not_not.mpr ht)
  filter_upwards [hlo,hup] with w hw hw'
  exact Subset.antisymm hw' hw

theorem simple_root_bracket (p:Polynomial ℝ) {t:ℝ} (ht:p.eval t=0)
    (hd:p.derivative.eval t≠0) {ε:ℝ} (hε:0<ε) :
    ∃ a b,t-ε<a ∧ a<b ∧ b<t+ε ∧
      ((p.eval a<0∧0<p.eval b)∨(p.eval b<0∧0<p.eval a)) := by
  rcases lt_or_gt_of_ne hd with hn|hp
  · have hcont:Continuous (fun x:ℝ=>p.derivative.eval x):=p.derivative.continuous
    have hN:=isOpen_lt hcont (continuous_const (y:=(0:ℝ)))
    obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hN.mem_nhds hn)
    let s:=min δ ε/2
    have hs:0<s:=half_pos (lt_min hδ hε)
    have hsδ:s<δ:=by dsimp [s];linarith [min_le_left δ ε]
    have hsε:s<ε:=by dsimp [s];linarith [min_le_right δ ε]
    have hmono:StrictAntiOn (fun x=>p.eval x) (Icc (t-s) (t+s)):=by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) p.continuous.continuousOn
      intro x hx
      rw [p.deriv]
      apply hball
      have hx':x∈Icc (t-s) (t+s):=interior_subset hx
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    have h1:=hmono (left_mem_Icc.mpr (by linarith)) (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (show t-s<t by linarith)
    have h2:=hmono (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (right_mem_Icc.mpr (by linarith)) (show t<t+s by linarith)
    dsimp only at h1 h2
    rw [ht] at h1 h2
    exact ⟨t-s,t+s,by linarith,by linarith,by linarith,Or.inr ⟨h2,h1⟩⟩
  · have hcont:Continuous (fun x:ℝ=>p.derivative.eval x):=p.derivative.continuous
    have hN:=isOpen_lt (continuous_const (y:=(0:ℝ))) hcont
    obtain ⟨δ,hδ,hball⟩:=Metric.mem_nhds_iff.mp (hN.mem_nhds hp)
    let s:=min δ ε/2
    have hs:0<s:=half_pos (lt_min hδ hε)
    have hsδ:s<δ:=by dsimp [s];linarith [min_le_left δ ε]
    have hsε:s<ε:=by dsimp [s];linarith [min_le_right δ ε]
    have hmono:StrictMonoOn (fun x=>p.eval x) (Icc (t-s) (t+s)):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) p.continuous.continuousOn
      intro x hx
      rw [p.deriv]
      apply hball
      have hx':x∈Icc (t-s) (t+s):=interior_subset hx
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith [hx'.1],by linarith [hx'.2]⟩
    have h1:=hmono (left_mem_Icc.mpr (by linarith)) (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (show t-s<t by linarith)
    have h2:=hmono (show t∈Icc (t-s) (t+s) from ⟨by linarith,by linarith⟩) (right_mem_Icc.mpr (by linarith)) (show t<t+s by linarith)
    dsimp only at h1 h2
    rw [ht] at h1 h2
    exact ⟨t-s,t+s,by linarith,by linarith,by linarith,Or.inl ⟨h1,h2⟩⟩

end
end R163.Actual
