import R411.ArrangementRank
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ)

/-- Along a line whose endpoints have all face equalities, the set of
parameters satisfying the strict signs is open in ℝ. Equations do not
need to be made strict. -/
lemma sign_ray_open {σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈closedFace a c σ)(hy:y∈closedFace a c σ) :
    IsOpen {t:ℝ|x+t•(y-x)∈exactFace a c σ}:=by
  let U (j:Fin F):Set ℝ := match σ j with
    | none=>univ
    | some true=>{t|0<value a c j (x+t•(y-x))}
    | some false=>{t|value a c j (x+t•(y-x))<0}
  have eq:{t:ℝ|x+t•(y-x)∈exactFace a c σ}=⋂ j,U j:=by
    ext t
    change signVector a c (x+t•(y-x))=σ↔_
    rw [funext_iff,mem_iInter]
    apply forall_congr';intro j
    unfold U signVector
    cases h:σ j with
    | none=>
      have X:=hx j;have Y:=hy j
      simp [h,weakSign] at X Y
      simp [sign_none,value_ray,X,Y]
    | some b=>cases b <;> simp [sign_neg,sign_pos]
  rw [eq];apply isOpen_iInter_of_finite
  intro j
  have cv:Continuous (fun t:ℝ=>value a c j (x+t•(y-x))) :=
    continuous_const.add (continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const)))
  unfold U
  cases h:σ j with
  | none=>exact isOpen_univ
  | some b=>cases b
            · exact isOpen_lt cv continuous_const
            · exact isOpen_lt continuous_const cv

/-- Coning step. Every point of a bounded closed face, other than its
chosen strict point, is between that point and a proper lower face. -/
theorem ray_boundary {σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ)(hy:y∈closedFace a c σ)(ne:y≠x)
    (R:ℝ)(hb:∀ z∈closedFace a c σ,‖z‖≤R):
    ∃ t:ℝ,1≤t ∧ x+t•(y-x)∈closedFace a c σ ∧
      strictBelow (signVector a c (x+t•(y-x))) σ :=by
  let f:ℝ→DVec d:=fun t=>x+t•(y-x)
  let A: Set ℝ := {t|0≤t ∧ f t∈closedFace a c σ}
  have hX:=exact_mem_closed a c hx
  have hR:0≤R:=(norm_nonneg x).trans (hb x hX)
  have nn:0<‖y-x‖:=norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  let T:ℝ:=(R+‖x‖+1)/‖y-x‖
  have tBound (t:ℝ)(ht:t∈A):t<T:=by
    have H:=norm_sub_le (f t) x
    rw [show f t-x=t•(y-x) by dsimp[f];abel,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1] at H
    have Z:=hb _ ht.2
    apply (lt_div_iff₀ nn).mpr
    linarith
  have As:A⊆Icc 0 T:=fun t ht=>⟨ht.1,(tBound t ht).le⟩
  have cf:Continuous f:=continuous_const.add (continuous_id.smul continuous_const)
  have hA:IsClosed A:=isClosed_Ici.inter ((closedFace_closed a c σ).preimage cf)
  have compactA:IsCompact A:=isCompact_Icc.of_isClosed_subset hA As
  have in1:(1:ℝ)∈A:=by
    refine ⟨by norm_num,?_⟩
    change x+1•(y-x)∈_
    simpa using hy
  obtain ⟨t,ht,most⟩:=compactA.exists_isMaxOn ⟨1,in1⟩ continuousOn_id
  refine ⟨t,most in1,ht.2,mem_closedFace a c |>.1 ht.2,?_⟩
  intro E
  have Uopen:=sign_ray_open a c hX hy
  have tmem:t∈{s:ℝ|x+s•(y-x)∈exactFace a c σ}:=E
  obtain ⟨ε,εp,Hε⟩:=Metric.isOpen_iff.mp Uopen _ tmem
  have he:t+ε/2∈Metric.ball t ε:=by
    rw [Metric.mem_ball,Real.dist_eq]
    have H: t+ε/2-t=ε/2:=by ring
    rw [H,abs_of_pos (by positivity)]
    linarith
  have ec:=Hε he
  have New:t+ε/2∈A:=⟨by linarith [ht.1],exact_mem_closed a c ec⟩
  have contradiction:=most New
  change t+ε/2≤t at contradiction
  linarith

/-- The radial exit is unique, with no generic-position or facet-count
assumption. It lies on any new active hyperplane of the proper face. -/
lemma radial_exit_unique {σ:Fin F→Option Bool}{x y:DVec d}
    (hx:x∈exactFace a c σ){t u:ℝ}(tp:0<t)(up:0<u)
    (ht:x+t•(y-x)∈closedFace a c σ)(hu:x+u•(y-x)∈closedFace a c σ)
    (st:strictBelow (signVector a c (x+t•(y-x))) σ)
    (su:strictBelow (signVector a c (x+u•(y-x))) σ):t=u :=by
  have bound {r s:ℝ}(rp:0<r)(hr:strictBelow (signVector a c (x+r•(y-x))) σ)
      (hs:x+s•(y-x)∈closedFace a c σ):s≤r:=by
    obtain ⟨j,j0,js⟩:=strictBelow_exists hr
    have V:value a c j (x+r•(y-x))=0:=sign_none.mp j0
    rw [value_ray] at V
    have W:=hs j
    rw [value_ray] at W
    cases h:σ j with
    | none=>exact False.elim (js h)
    | some b=>cases b
              · have H: value a c j x<0:=(exactFace_neg a c hx j).2 h
                simp only [h,weakSign] at W
                have Z:0<value a c j y-value a c j x := by
                  by_contra! Z;nlinarith only [V,H,mul_nonpos_of_nonneg_of_nonpos rp.le Z]
                exact le_of_not_gt fun rlt=>by
                  nlinarith only [W,V,mul_pos (sub_pos.mpr rlt) Z]
              · have H:0<value a c j x:=(exactFace_pos a c hx j).2 h
                simp only [h,weakSign] at W
                have Z:value a c j y-value a c j x<0 := by
                  by_contra! Z;nlinarith only [V,H,mul_nonneg rp.le Z]
                exact le_of_not_gt fun rlt=>by
                  nlinarith only [W,V,mul_neg_of_pos_of_neg (sub_pos.mpr rlt) Z]
  exact le_antisymm (bound up su ht) (bound tp st hu)
end
end R411.Arrangement
