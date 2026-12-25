import R356.ActualOrderedScaling
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000

theorem weakNorm_scale_test {d:ℕ} {S T:(Space d→ℝ)→Space d→ℝ≥0∞} {a:ℝ} (ha:0<a)
    (h:∀ (f:WeakTest d) x,S f.f x=ENNReal.ofReal a*T f.f x):
    weakNorm S=ENNReal.ofReal a*weakNorm T:=by
  let A:=ENNReal.ofReal a
  have hA:A≠0:=ne_of_gt (ENNReal.ofReal_pos.mpr ha)
  have hA':A≠⊤:=ENNReal.ofReal_ne_top
  unfold weakNorm
  simp_rw [ENNReal.mul_iSup]
  apply le_antisymm
  · apply iSup_le
    intro f
    apply iSup_le
    intro ell
    let L:{l:ℝ//0<l}:=⟨ell.1/a,div_pos ell.2 ha⟩
    have hE:ENNReal.ofReal ell.1=A*ENNReal.ofReal L.1:=by
      rw [←ENNReal.ofReal_mul ha.le]
      congr 1
      change ell.1=a*(ell.1/a);field_simp [ha.ne']
    have hSet:{x|ENNReal.ofReal ell.1<S f.f x}={x|ENNReal.ofReal L.1<T f.f x}:=by
      ext x
      change ENNReal.ofReal ell.1<S f.f x ↔ ENNReal.ofReal L.1<T f.f x
      rw [h f x,hE,ENNReal.mul_lt_mul_left hA hA']
    rw [hSet,hE,mul_assoc]
    exact (le_iSup (fun l:{l:ℝ//0<l}=>A*(ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<T f.f x})) L).trans
      (le_iSup (fun g:WeakTest d=>⨆ l:{l:ℝ//0<l},A*(ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<T g.f x})) f)
  · apply iSup_le
    intro f
    apply iSup_le
    intro ell
    let L:{l:ℝ//0<l}:=⟨a*ell.1,mul_pos ha ell.2⟩
    have hE:ENNReal.ofReal L.1=A*ENNReal.ofReal ell.1:=ENNReal.ofReal_mul ha.le
    have hSet:{x|ENNReal.ofReal L.1<S f.f x}={x|ENNReal.ofReal ell.1<T f.f x}:=by
      ext x
      change ENNReal.ofReal L.1<S f.f x ↔ ENNReal.ofReal ell.1<T f.f x
      rw [h f x,hE,ENNReal.mul_lt_mul_left hA hA']
    rw [←mul_assoc,←hE,←hSet]
    exact (le_iSup (fun l:{l:ℝ//0<l}=>ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<S f.f x}) L).trans
      (le_iSup (fun g:WeakTest d=>⨆ l:{l:ℝ//0<l},ENNReal.ofReal l.1*volume {x|ENNReal.ofReal l.1<S g.f x}) f)

theorem actual_ordered_weak_scaling {d k:ℕ} (hd:0<d) (hk:0<k):
    let a:=ENNReal.ofReal (Real.sqrt (k.factorial:ℝ))
    weakNorm (higherV k (actualDistinctPoly (d:=d) (k:=k)))=a*weakNorm (higherV k (unorderedPoly (d:=d) (k:=k))) ∧
    weakNorm (higherM k (actualDistinctPoly (d:=d) (k:=k)))=a*weakNorm (higherM k (unorderedPoly (d:=d) (k:=k))) ∧
    weakNorm (higherSep k (actualDistinctPoly (d:=d) (k:=k)))=a*weakNorm (higherSep k (unorderedPoly (d:=d) (k:=k))) :=by
  have hP:0<Real.sqrt (k.factorial:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos k)
  exact ⟨weakNorm_scale_test hP (actual_ordered_pv_repeat hd hk),
    weakNorm_scale_test hP (actual_ordered_M_repeat hd hk),weakNorm_scale_test hP (actual_ordered_sep_repeat hd hk)⟩

end
end R356.Actual
