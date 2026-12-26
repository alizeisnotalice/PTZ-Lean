import Directional.RatioShapeOffsets
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

def shapeRadius (d:ℕ):ℕ:=Nat.find (show ∃n:ℕ,32*(d:ℝ)<(2:ℝ)^n from pow_unbounded_of_one_lt _ (by norm_num))
lemma shapeRadius_spec (d:ℕ):32*(d:ℝ)<(2:ℝ)^(shapeRadius d):=
  Nat.find_spec (show ∃n:ℕ,32*(d:ℝ)<(2:ℝ)^n from pow_unbounded_of_one_lt _ (by norm_num))
abbrev ShapeIndex (Γ:Finset (CoordinatePair d)):Type:=
  Γ→↥(Finset.Icc (-(shapeRadius d:ℤ)) (shapeRadius d:ℤ))
def permittedOffsets (Γ:Finset (CoordinatePair d))(o:Γ→ℤ):Prop:=
  ∀s:Γ,o s∈Finset.Icc (-(shapeRadius d:ℤ)) (shapeRadius d:ℤ)
lemma rectRatio_permitted (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d)
    (hx:rectRatioSymbol hd Γ o x≠0):permittedOffsets Γ o:=by
  intro s
  have h:=rectRatio_offset_window hd Γ o x hx s
  have hU: (2:ℝ)^(o s) < (2:ℝ)^(shapeRadius d:ℤ):=h.2.trans (by simpa only [zpow_natCast] using shapeRadius_spec d)
  have hL: (2:ℝ)^(-(shapeRadius d:ℤ)) < (2:ℝ)^(o s):=by
    rw [zpow_neg,zpow_natCast]
    have hdR:0<(d:ℝ):=by exact_mod_cast hd
    have hh:0<16*(d:ℝ):=by positivity
    have H:16*(d:ℝ)<(2:ℝ)^shapeRadius d:=by
      have hdR:0<(d:ℝ):=by exact_mod_cast hd
      linarith [shapeRadius_spec d]
    exact ((inv_lt_inv₀ (by positivity) hh).2 H).trans_le (by simpa [one_div] using h.1.le)
  exact Finset.mem_Icc.mpr ⟨(zpow_lt_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).1 hL |>.le,
    (zpow_lt_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).1 hU |>.le⟩
def ratioShapeKernel (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ):SchwartzMap (EVec d) ℂ:=
  schwartzInv (rectRatioSchwartz hd Γ o)
lemma ratioShapeKernel_zero (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(ho:¬permittedOffsets Γ o):
    ratioShapeKernel hd Γ o=0:=by
  have hz:rectRatioSchwartz hd Γ o=0:=by
    ext x
    exact not_not.mp (fun h=>ho (rectRatio_permitted hd Γ o x h))
  ext x
  simp [ratioShapeKernel,hz,schwartzInv_apply,Real.fourierIntegralInv_eq']
def shapeEnvelope (hd:0<d)(Γ:Finset (CoordinatePair d)):ℝ:=
  1+∑v:ShapeIndex Γ,Classical.choose (schwartz_one_add_decay
    (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))
lemma shapeEnvelope_pos (hd:0<d)(Γ:Finset (CoordinatePair d)):0<shapeEnvelope hd Γ:=by
  unfold shapeEnvelope
  have h:0≤∑v:ShapeIndex Γ,Classical.choose (schwartz_one_add_decay
    (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d)):=
    Finset.sum_nonneg (fun v _=>(Classical.choose_spec (schwartz_one_add_decay
      (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).1.le)
  linarith
lemma shapeKernel_envelope (hd:0<d)(Γ:Finset (CoordinatePair d))(o:Γ→ℤ)(x:EVec d):
    ‖ratioShapeKernel hd Γ o x‖*(1+‖x‖)^(2*d)≤shapeEnvelope hd Γ:=by
  by_cases h:permittedOffsets Γ o
  · let v:ShapeIndex Γ:=fun s=>⟨o s,h s⟩
    let c:=fun v:ShapeIndex Γ=>Classical.choose (schwartz_one_add_decay (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))
    have H:‖ratioShapeKernel hd Γ o x‖*(1+‖x‖)^(2*d)≤c v:=
      (Classical.choose_spec (schwartz_one_add_decay (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).2 x
    refine H.trans ((Finset.single_le_sum (f:=c) (fun v _=>(Classical.choose_spec
      (schwartz_one_add_decay (ratioShapeKernel hd Γ (fun s=>(v s).val)) (2*d))).1.le)
      (Finset.mem_univ v)).trans ?_)
    unfold shapeEnvelope
    dsimp [c]
    linarith
  · rw [ratioShapeKernel_zero hd Γ o h]
    simp only [SchwartzMap.zero_apply,norm_zero,zero_mul]
    exact (shapeEnvelope_pos hd Γ).le
def activeLabels (Γ:Finset (CoordinatePair d))(J:Finset (Γ→ℤ))(j:Fin d→ℤ):Finset (Γ→ℤ):=
  J.filter fun l=>permittedOffsets Γ (ratioOffset Γ j l)
lemma activeLabels_card (Γ:Finset (CoordinatePair d))(J:Finset (Γ→ℤ))(j:Fin d→ℤ):
    (activeLabels Γ J j).card≤Fintype.card (ShapeIndex Γ):=by
  let e:(activeLabels Γ J j)→ShapeIndex Γ:=fun l s=>⟨ratioOffset Γ j l s,(Finset.mem_filter.mp l.property).2 s⟩
  have he:Function.Injective e:=by
    intro l l' h
    apply Subtype.ext
    funext s
    have H:=congrArg (fun v:ShapeIndex Γ=>(v s).val) h
    change ratioOffset Γ j l s=ratioOffset Γ j l' s at H
    unfold ratioOffset at H
    omega
  simpa using Fintype.card_le_of_injective e he
end
end Directional
