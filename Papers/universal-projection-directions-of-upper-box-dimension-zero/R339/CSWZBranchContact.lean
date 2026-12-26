import Mathlib
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchContact (F:ℝ→ℝ):Set ℝ:=
  {x|x∈Icc (0:ℝ) 1∧∀y∈Icc x 1,F x ≤ F y}

lemma branchContact_closed {F:ℝ→ℝ}(hF:Continuous F):IsClosed (branchContact F):=by
  have he:branchContact F=Icc (0:ℝ) 1∩⋂ y:ℝ,⋂ (_:y∈Icc (0:ℝ) 1),(Ici y∪{x|F x ≤ F y}):=by
    ext x
    simp only [branchContact,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,Set.mem_union,Set.mem_Ici]
    constructor
    · rintro ⟨hx,H⟩
      refine ⟨hx,fun y hy=>?_⟩
      by_cases hyx:y ≤ x
      · exact Or.inl hyx
      · exact Or.inr (H y ⟨le_of_lt (lt_of_not_ge hyx),hy.2⟩)
    · rintro ⟨hx,H⟩
      refine ⟨hx,fun y hy=>?_⟩
      rcases H y ⟨hx.1.trans hy.1,hy.2⟩ with H'|H'
      · rw [le_antisymm hy.1 H']
      · exact H'
  rw [he]
  exact isClosed_Icc.inter (isClosed_iInter fun y=>isClosed_iInter fun _=>isClosed_Ici.union (isClosed_le hF continuous_const))

lemma branchContact_compact {F:ℝ→ℝ}(hF:Continuous F):IsCompact (branchContact F):=
  isCompact_Icc.of_isClosed_subset (branchContact_closed hF) fun _ hx=>hx.1

lemma branchContact_nonempty (F:ℝ→ℝ):(branchContact F).Nonempty:=by
  refine ⟨1,⟨by norm_num,le_rfl⟩,?_⟩
  intro y hy
  rw [le_antisymm hy.2 hy.1]

lemma branchContact_future_min {F:ℝ→ℝ}(hF:Continuous F){x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    ∃ b∈branchContact F,x ≤ b∧F b ≤ F x:=by
  have hK:IsCompact (Icc x (1:ℝ)):=isCompact_Icc
  obtain ⟨b,hb,hMin⟩:=hK.exists_isMinOn ⟨x,le_rfl,hx.2⟩ hF.continuousOn
  refine ⟨b,⟨⟨hx.1.trans hb.1,hb.2⟩,?_⟩,hb.1,hMin ⟨le_rfl,hx.2⟩⟩
  exact fun y hy=>hMin ⟨hb.1.trans hy.1,hy.2⟩

lemma branchContact_first {f:ℝ→ℝ}{s t eps:ℝ}(hf:Continuous f)(hf0:f 0=0)(hst:s < t)
    (hLow:∀x∈Icc (0:ℝ) 1,t*x-eps ≤ f x):
    ∃ a∈branchContact (fun x=>f x-s*x),
      (∀x∈branchContact (fun x=>f x-s*x),a ≤ x)∧a ≤ eps/(t-s):=by
  let F:=fun x=>f x-s*x
  have hF:Continuous F:=hf.sub (continuous_const.mul continuous_id)
  let a:=sInf (branchContact F)
  have hC:=branchContact_compact hF
  have ha:a∈branchContact F:=hC.sInf_mem (branchContact_nonempty _)
  have hMin:∀x∈branchContact F,a ≤ x:=fun x hx=>csInf_le hC.bddBelow hx
  obtain ⟨b,hb,hb0,hbF⟩:=branchContact_future_min hF (show (0:ℝ)∈Icc (0:ℝ) 1 by norm_num)
  have hFa:F a ≤ F b:=ha.2 b ⟨hMin b hb,hb.1.2⟩
  have H:F a ≤ 0:=by
    have H:=hFa.trans hbF
    simpa [F,hf0] using H
  refine ⟨a,ha,hMin,(le_div_iff₀ (sub_pos.mpr hst)).mpr ?_⟩
  change f a-s*a ≤ 0 at H
  linarith only [H,hLow a ha.1]

lemma branchContact_gap {F:ℝ→ℝ}(hF:Continuous F){x c:ℝ}
    (hc:c∈branchContact F)(hcx:c < x)(hx:x∈Icc (0:ℝ) 1)(hxC:x∉branchContact F):
    ∃ a b:ℝ,a∈branchContact F∧b∈branchContact F∧a < x∧x < b∧
      (∀y∈Ioo a b,y∉branchContact F)∧F a=F b:=by
  classical
  let C:=branchContact F
  have hC:=branchContact_compact hF
  let L:=C∩Iic x
  let R:=C∩Ici x
  have hL:IsCompact L:=hC.inter_right isClosed_Iic
  have hR:IsCompact R:=hC.inter_right isClosed_Ici
  let a:=sSup L
  let b:=sInf R
  have ha:a∈L:=hL.sSup_mem ⟨c,hc,hcx.le⟩
  have hOne:(1:ℝ)∈branchContact F:=by
    refine ⟨⟨by norm_num,le_rfl⟩,?_⟩
    intro y hy
    rw [le_antisymm hy.2 hy.1]
  have hb:b∈R:=hR.sInf_mem ⟨1,hOne,hx.2⟩
  have hax:a < x:=lt_of_le_of_ne ha.2 (fun H=>hxC (H▸ha.1))
  have hxb:x < b:=lt_of_le_of_ne hb.2 (fun H=>hxC (H.symm▸hb.1))
  have hGap:∀y∈Ioo a b,y∉C:=by
    intro y hy hyC
    by_cases H:y ≤ x
    · exact (not_le_of_gt hy.1) (le_csSup hL.bddAbove ⟨hyC,H⟩)
    · exact (not_le_of_gt hy.2) (csInf_le hR.bddBelow ⟨hyC,le_of_lt (lt_of_not_ge H)⟩)
  refine ⟨a,b,ha.1,hb.1,hax,hxb,hGap,le_antisymm (ha.1.2 b ⟨hax.le.trans hxb.le,hb.1.1.2⟩) ?_⟩
  by_contra! H
  have hOpen:IsOpen {z:ℝ|F z < F b}:=isOpen_lt hF continuous_const
  obtain ⟨r,hr,hrS⟩:=Metric.isOpen_iff.mp hOpen a H
  let y:=a+min r (b-a)/2
  have hay:a < y:=by
    unfold y
    have H:=lt_min hr (sub_pos.mpr (hax.trans hxb))
    linarith
  have hyb:y < b:=by unfold y;linarith only [min_le_right r (b-a),sub_pos.mpr (hax.trans hxb)]
  have hyr:y∈Metric.ball a r:=by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hay)]
    unfold y
    linarith only [min_le_left r (b-a),hr]
  obtain ⟨v,hv,hyv,hFv⟩:=branchContact_future_min hF ⟨ha.1.1.1.trans hay.le,hyb.le.trans hb.1.1.2⟩
  have hvb:b ≤ v:=by
    by_contra! H
    exact hGap v ⟨hay.trans_le hyv,H⟩ hv
  exact (not_lt_of_ge (hb.1.2 v ⟨hvb,hv.1.2⟩)) (hFv.trans_lt (hrS hyr))

def branchGap (F:ℝ→ℝ)(a b:ℝ):Prop:=
  a∈branchContact F∧b∈branchContact F∧a < b∧(∀y∈Ioo a b,y∉branchContact F)∧F a=F b

lemma branchGap_equal_of_overlap {F:ℝ→ℝ}{a b c d:ℝ}(h:branchGap F a b)(h':branchGap F c d)
    {x:ℝ}(hx:x∈Ioo a b)(hx':x∈Ioo c d):a=c∧b=d:=by
  have hAC:a=c:=by
    rcases lt_trichotomy a c with H|H|H
    · exact False.elim (h.2.2.2.1 c ⟨H,hx'.1.trans hx.2⟩ h'.1)
    · exact H
    · exact False.elim (h'.2.2.2.1 a ⟨H,hx.1.trans hx'.2⟩ h.1)
  have hBD:b=d:=by
    rcases lt_trichotomy b d with H|H|H
    · exact False.elim (h'.2.2.2.1 b ⟨hx'.1.trans hx.2,H⟩ h.2.1)
    · exact H
    · exact False.elim (h.2.2.2.1 d ⟨hx.1.trans hx'.2,H⟩ h'.2.1)
  exact ⟨hAC,hBD⟩

/-- Exact superlinear intervals from future-minimum contact gaps. -/
lemma branchGap_superlinear {f:ℝ→ℝ}{s a b:ℝ}(h:branchGap (fun x=>f x-s*x) a b):
    f b-f a=s*(b-a)∧∀y∈Icc a b,f a+s*(y-a) ≤ f y:=by
  have hEq:f a-s*a=f b-s*b:=h.2.2.2.2
  refine ⟨by nlinarith only [hEq],?_⟩
  intro y hy
  have H:=h.1.2 y ⟨hy.1,hy.2.trans h.2.1.1.2⟩
  change f a-s*a ≤ f y-s*y at H
  nlinarith only [H]

end
end R339.CSWZ
