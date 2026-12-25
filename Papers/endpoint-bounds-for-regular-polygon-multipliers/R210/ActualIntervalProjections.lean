import R210.ActualCommonHilbert
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2200000

lemma squareEnergy_sub_bound {ι:Type*} [Fintype ι] (g h:ι→Plane→ℂ)
    (hg:∀ j,MemLp (g j) 4 volume) (hh:∀ j,MemLp (h j) 4 volume):
    squareEnergy (fun j x=>g j x-h j x)≤2*(squareEnergy g+squareEnergy h):=by
  let G:=squareProfile g
  let H:=squareProfile h
  let R:=squareProfile (fun j x=>g j x-h j x)
  have hG:=squareProfile_mem2 hg
  have hH:=squareProfile_mem2 hh
  have hR:=squareProfile_mem2 (fun j=>(hg j).sub (hh j))
  have h1:∀ x,R x≤2*(G x+H x):=by
    intro x
    unfold R G H squareProfile
    rw [←sum_add_distrib,mul_sum]
    apply sum_le_sum;intro j hj
    have A:=pow_le_pow_left₀ (norm_nonneg (g j x-h j x)) (norm_sub_le _ _) 2
    nlinarith [sq_nonneg (‖g j x‖-‖h j x‖)]
  have hI:Integrable (fun x=>G x*H x):=hG.integrable_mul hH
  have hiG:=squareEnergy_integrable hg
  have hiH:=squareEnergy_integrable hh
  have hiR:=squareEnergy_integrable (fun j=>(hg j).sub (hh j))
  have hInt:Integrable (fun x=>4*(G x^2+2*(G x*H x)+H x^2)):=((hiG.add (hI.const_mul 2)).add hiH).const_mul 4
  have hE:(∫ x,R x^2)≤4*(squareEnergy g+squareEnergy h)^2:=by
    refine (integral_mono hiR hInt (fun x=>?_)).trans ?_
    · have H1:=pow_le_pow_left₀ (squareProfile_nonneg _ x) (h1 x) 2
      change R x^2≤_
      nlinarith
    · rw [integral_const_mul,integral_add (f:=fun x=>G x^2+2*(G x*H x)) (g:=fun x=>H x^2) (hiG.add (hI.const_mul 2)) hiH,
        integral_add (f:=fun x=>G x^2) (g:=fun x=>2*(G x*H x)) hiG (hI.const_mul 2),integral_const_mul]
      have CS:=weighted_cs_real hG hH (squareProfile_nonneg _) (squareProfile_nonneg _)
      change (∫ x,G x*H x)≤squareEnergy g*squareEnergy h at CS
      change 4*((∫ x,G x^2)+2*(∫ x,G x*H x)+(∫ x,H x^2))≤_
      rw [show (∫ x,G x^2)=squareEnergy g^2 from (squareEnergy_sq g).symm,
        show (∫ x,H x^2)=squareEnergy h^2 from (squareEnergy_sq h).symm]
      nlinarith
  change squareEnergy (fun j x=>g j x-h j x)≤_
  rw [←squareEnergy_sq] at hE
  nlinarith [show 0≤squareEnergy (fun j x=>g j x-h j x) from Real.sqrt_nonneg _,
    show 0≤squareEnergy g from Real.sqrt_nonneg _,show 0≤squareEnergy h from Real.sqrt_nonneg _]

lemma common_halfspace_square_centers {ι:Type*} [Fintype ι] (s:ι→Spectrum) (θ:ℝ) (c:ι→Plane):
    squareEnergy (fun j=>((s j).apply (centeredHalfspace θ (c j))).inverse)≤
      4*squareEnergy (fun j=>(s j).inverse):=by
  let Y:=fun j=>(s j).translate (-c j)
  let G:=fun j=>(s j).apply (centeredHalfspace θ (c j))
  have hE:∀ j, ((Y j).apply (halfspaceSymbol θ)).fn=((G j).translate (-c j)).fn:=by
    intro j;funext ξ
    change halfspaceSymbol θ ξ*s j (ξ- -c j)=halfspaceSymbol θ (ξ- -c j-c j)*s j (ξ- -c j)
    rw [sub_neg_eq_add,add_sub_cancel_right]
  have he:(fun j=>((Y j).apply (halfspaceSymbol θ)).inverse)=(fun j=>((G j).translate (-c j)).inverse):=
    funext fun j=>Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>congrFun (hE j) ξ)
  have H:=squareEnergy_halfspace Y (fun _=>θ)
  have H':=actual_common_hilbert_square Y θ
  rw [he,squareEnergy_translate] at H
  change squareEnergy (fun j=>(G j).inverse)≤_
  have H'' :squareEnergy (fun j=>(Y j).inverse)=squareEnergy (fun j=>(s j).inverse):=squareEnergy_translate s _
  rw [H''] at H H'
  have H0:0≤squareEnergy (fun j=>(s j).inverse):=Real.sqrt_nonneg _
  linarith

def horizontalInterval (a b:ℝ):Symbol:=⟨fun ξ=>if a<ξ 0∧ξ 0≤b then 1 else 0,
    Measurable.ite ((measurableSet_lt measurable_const (by fun_prop:Measurable (fun ξ:Plane=>ξ 0))).inter
      (measurableSet_le (by fun_prop:Measurable (fun ξ:Plane=>ξ 0)) measurable_const)) measurable_const measurable_const,
    ⟨1,fun ξ=>by change ‖if a<ξ 0∧ξ 0≤b then (1:ℂ) else 0‖≤1;split_ifs <;> simp⟩⟩

lemma horizontalHalfspace (a:ℝ) (ξ:Plane):
    centeredHalfspace 0 (!₂[a,0]) ξ=if ξ 0≤a then 1 else 0:=by
  change (if coord 0 (ξ- !₂[a,0])≤0 then (1:ℂ) else 0) =_
  unfold coord
  simp [PiLp.sub_apply,sub_nonpos]

lemma horizontalInterval_inverse (s:Spectrum) {a b:ℝ} (hab:a≤b) (x:Plane):
    (s.apply (horizontalInterval a b)).inverse x=
      (s.apply (centeredHalfspace 0 (!₂[b,0]))).inverse x-
      (s.apply (centeredHalfspace 0 (!₂[a,0]))).inverse x:=by
  unfold Spectrum.inverse
  simp_rw [Real.fourierIntegralInv_eq',smul_eq_mul]
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hI (m:Symbol):Integrable (fun ξ=>E ξ*(m ξ*s ξ)):=(s.apply m).int.bdd_mul
    (by exact (show Measurable E from by unfold E;fun_prop).aestronglyMeasurable) ⟨1,fun ξ=>by unfold E;rw [Complex.norm_exp];simp⟩
  change (∫ ξ,E ξ*(horizontalInterval a b ξ*s ξ))=(∫ ξ,E ξ*(centeredHalfspace 0 (!₂[b,0]) ξ*s ξ))-(∫ ξ,E ξ*(centeredHalfspace 0 (!₂[a,0]) ξ*s ξ))
  rw [←integral_sub (hI (centeredHalfspace 0 (!₂[b,0]))) (hI (centeredHalfspace 0 (!₂[a,0])))]
  apply integral_congr_ae
  filter_upwards with ξ
  change E ξ*(horizontalInterval a b ξ*s ξ)=E ξ*(centeredHalfspace 0 (!₂[b,0]) ξ*s ξ)-E ξ*(centeredHalfspace 0 (!₂[a,0]) ξ*s ξ)
  rw [horizontalHalfspace,horizontalHalfspace]
  change E ξ*((if a<ξ 0∧ξ 0≤b then 1 else 0)*s ξ)=_
  by_cases h1:ξ 0≤a
  · have h2:=h1.trans hab
    simp [h1,h2,not_lt.mpr h1]
  · by_cases h2:ξ 0≤b <;> simp [h1,h2,lt_of_not_ge h1]

/-- Uniform sharp horizontal interval projection on arbitrary per-packet
intervals, via exact common Hilbert direction and modulations. This has
no spacing or number-of-interval factor. -/
theorem actual_interval_square {ι:Type*} [Fintype ι] (s:ι→Spectrum) (a b:ι→ℝ)
    (hab:∀ j,a j≤b j):
    squareEnergy (fun j=>((s j).apply (horizontalInterval (a j) (b j))).inverse)≤
      16*squareEnergy (fun j=>(s j).inverse):=by
  let R:=fun j=>(s j).apply (centeredHalfspace 0 (!₂[b j,0]))
  let L:=fun j=>(s j).apply (centeredHalfspace 0 (!₂[a j,0]))
  have H1:=common_halfspace_square_centers s 0 (fun j=>!₂[b j,0])
  have H2:=common_halfspace_square_centers s 0 (fun j=>!₂[a j,0])
  have H:=squareEnergy_sub_bound (fun j=>(R j).inverse) (fun j=>(L j).inverse)
    (fun j=>(R j).inverse_mem4) (fun j=>(L j).inverse_mem4)
  have he:(fun j=>((s j).apply (horizontalInterval (a j) (b j))).inverse)=
      (fun j x=>(R j).inverse x-(L j).inverse x):=funext fun j=>funext fun x=>horizontalInterval_inverse (s j) (hab j) x
  rw [he]
  exact H.trans (by change _≤_; linarith)

end
end R210.Actual
