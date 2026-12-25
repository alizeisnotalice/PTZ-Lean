import R210.ActualCenteredHalfspace
import R210.ActualSumSpectrum
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

lemma Spectrum.norm_l2_sq (s:Spectrum):‖s.l2‖^2=∫ x,‖s.inverse x‖^2:=by
  rw [l2_energy];apply integral_congr_ae
  filter_upwards [s.inverse_ae] with x hx;rw [hx]

lemma Spectrum.sum_squared_inverse {ι:Type*} [Fintype ι] (s:ι→Spectrum) (x:Plane):
    (sumSpectrum (fun i=>(s i).squared)).inverse x=(squareProfile (fun i=>(s i).inverse) x:ℂ):=by
  rw [sumSpectrum_inverse];simp_rw [Spectrum.squared_inverse,squareProfile,Complex.ofReal_sum]

lemma Spectrum.sum_squared_l2 {ι:Type*} [Fintype ι] (s:ι→Spectrum):
    ‖(sumSpectrum (fun i=>(s i).squared)).l2‖=squareEnergy (fun i=>(s i).inverse):=by
  have H:=Spectrum.norm_l2_sq (sumSpectrum (fun i=>(s i).squared))
  simp_rw [Spectrum.sum_squared_inverse,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (squareProfile_nonneg _ _)] at H
  have HE:=squareEnergy_sq (fun i=>(s i).inverse)
  rw [←HE] at H
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp H).elim id (fun h=>by have h1:=norm_nonneg ((sumSpectrum (fun i=>(s i).squared)).l2);have h2:0≤squareEnergy (fun i=>(s i).inverse):=Real.sqrt_nonneg _;linarith)

lemma Spectrum.sum_apply_inverse {ι:Type*} [Fintype ι] (s:ι→Spectrum) (m:Symbol) (x:Plane):
    ((sumSpectrum s).apply m).inverse x=∑ i,((s i).apply m).inverse x:=by
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ (Eventually.of_forall fun ξ=>by
    change m ξ*(∑ i,s i ξ)=∑ i,m ξ*s i ξ
    rw [mul_sum]))

lemma Spectrum.hilbert_square (θ:ℝ) (s:Spectrum) (x:Plane):
    ((s.apply (hilbert θ)).squared).inverse x=s.squared.inverse x+
      ((s.product ((s.apply (hilbert θ)).reflectConj)).apply (hilbert θ)).inverse x+
      ((((s.apply (hilbert θ)).product s.reflectConj)).apply (hilbert θ)).inverse x:=by
  have H:=congrFun (actual_cotlar_spectrum θ s s.reflectConj) x
  have hR:(s.apply (hilbert θ)).reflectConj.fn=(s.reflectConj.apply (hilbert θ)).fn:=Spectrum.reflect_hilbert θ s
  have hEq:(s.apply (hilbert θ)).reflectConj=(s.reflectConj.apply (hilbert θ)):=by
    generalize hh1:(s.apply (hilbert θ)).reflectConj=a at hR ⊢
    generalize hh2:(s.reflectConj.apply (hilbert θ))=b at hR ⊢
    cases a;cases b;cases hR;rfl
  rw [←hEq] at H
  simpa [Spectrum.squared,Spectrum.inverse_product] using H

lemma Spectrum.pair_sum_cotlar {ι:Type*} [Fintype ι] (Y:ι→Spectrum) (θ:ℝ):
    let Q:=fun j=>(Y j).apply (hilbert θ)
    let V:=sumSpectrum (fun j=>(Y j).squared)
    let W:=sumSpectrum (fun j=>(Q j).squared)
    let M:=sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product (Q k.1).reflectConj
        else (Q k.1).product (Y k.1).reflectConj)
    W.l2=V.l2+T (hilbert θ) M.l2:=by
  dsimp only
  rw [Spectrum.T_eq]
  apply Lp.ext
  filter_upwards [(sumSpectrum (fun j=>((Y j).apply (hilbert θ)).squared)).inverse_ae,
    (sumSpectrum (fun j=>(Y j).squared)).inverse_ae,
    ((sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product ((Y k.1).apply (hilbert θ)).reflectConj
      else ((Y k.1).apply (hilbert θ)).product (Y k.1).reflectConj)).apply (hilbert θ)).inverse_ae,
    Lp.coeFn_add (sumSpectrum (fun j=>(Y j).squared)).l2
      ((sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product ((Y k.1).apply (hilbert θ)).reflectConj
      else ((Y k.1).apply (hilbert θ)).product (Y k.1).reflectConj)).apply (hilbert θ)).l2] with x h1 h2 h3 h4
  rw [h4,Pi.add_apply,←h1,←h2,←h3,sumSpectrum_inverse,sumSpectrum_inverse,Spectrum.sum_apply_inverse,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool,Spectrum.hilbert_square]
  simp only [Bool.false_eq_true,if_false,if_true,Finset.sum_add_distrib]
  ring

/-- Uniform vector-valued Hilbert transform with one common direction,
on all actual spectral inputs. This is stronger than scalar boundedness
and permits projection to arbitrary intervals by separate modulations. -/
theorem actual_common_hilbert_square {ι:Type*} [Fintype ι] (Y:ι→Spectrum) (θ:ℝ):
    squareEnergy (fun j=>((Y j).apply (hilbert θ)).inverse)≤
      6*squareEnergy (fun j=>(Y j).inverse):=by
  let Q:=fun j=>(Y j).apply (hilbert θ)
  let V:=sumSpectrum (fun j=>(Y j).squared)
  let W:=sumSpectrum (fun j=>(Q j).squared)
  let M:=sumSpectrum (fun k:ι×Bool=>if k.2 then (Y k.1).product (Q k.1).reflectConj
        else (Q k.1).product (Y k.1).reflectConj)
  let e:=squareEnergy (fun j=>(Y j).inverse)
  let q:=squareEnergy (fun j=>(Q j).inverse)
  have he:0≤e:=Real.sqrt_nonneg _
  have hq:0≤q:=Real.sqrt_nonneg _
  have hM:∀ x,‖M.inverse x‖≤2*Real.sqrt (squareProfile (fun j=>(Y j).inverse) x)*
      Real.sqrt (squareProfile (fun j=>(Q j).inverse) x):=by
    intro x
    have hh: M.inverse x=∑ j,((Q j).inverse x*star ((Y j).inverse x)+(Y j).inverse x*star ((Q j).inverse x)):=by
      unfold M
      rw [sumSpectrum_inverse,Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      simp [Spectrum.inverse_product,Spectrum.inverse_reflectConj,add_comm]
    rw [hh]
    calc
      _≤∑ j,‖(Q j).inverse x*star ((Y j).inverse x)+(Y j).inverse x*star ((Q j).inverse x)‖:=norm_sum_le _ _
      _≤∑ j,2*(‖(Y j).inverse x‖*‖(Q j).inverse x‖):=by
        apply sum_le_sum;intro j hj
        refine (norm_add_le _ _).trans_eq ?_
        simp [norm_mul];ring
      _≤_:=by
        rw [←mul_sum]
        exact (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) (by norm_num)).trans_eq (by unfold squareProfile;ring)
  have hMix:‖M.l2‖^2≤4*e*q:=by
    rw [Spectrum.norm_l2_sq]
    have hY:=squareProfile_mem2 (fun j=>(Y j).inverse_mem4)
    have hQ:=squareProfile_mem2 (fun j=>(Q j).inverse_mem4)
    have hi:Integrable (fun x=>squareProfile (fun j=>(Y j).inverse) x*squareProfile (fun j=>(Q j).inverse) x):=hY.integrable_mul hQ
    calc
      _≤∫ x,4*(squareProfile (fun j=>(Y j).inverse) x*squareProfile (fun j=>(Q j).inverse) x):=by
        apply integral_mono ((memLp_two_iff_integrable_sq_norm M.inverse_mem2.aestronglyMeasurable).mp M.inverse_mem2) (hi.const_mul 4)
        intro x
        have H:=pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
        rw [mul_pow,mul_pow,Real.sq_sqrt (squareProfile_nonneg _ _),Real.sq_sqrt (squareProfile_nonneg _ _)] at H
        change ‖M.inverse x‖^2≤4*(squareProfile (fun j=>(Y j).inverse) x*squareProfile (fun j=>(Q j).inverse) x)
        nlinarith
      _≤_:=by
        rw [integral_const_mul]
        have H:=weighted_cs_real hY hQ (squareProfile_nonneg _) (squareProfile_nonneg _)
        exact (mul_le_mul_of_nonneg_left H (by norm_num)).trans_eq (by unfold e q squareEnergy;ring)
  have hCot:W.l2=V.l2+T (hilbert θ) M.l2:=Spectrum.pair_sum_cotlar Y θ
  have hW:‖W.l2‖=q:=Spectrum.sum_squared_l2 Q
  have hV:‖V.l2‖=e:=Spectrum.sum_squared_l2 Y
  have hT:‖T (hilbert θ) M.l2‖≤‖M.l2‖:=by
    have H:=T_norm_le (hilbert θ) (C:=1) (fun ξ=>by
      change ‖R210.hilbertSymbol (coord θ ξ)‖≤1
      unfold R210.hilbertSymbol R210.realSign
      split_ifs <;> simp) M.l2
    simpa using H
  have H:q≤e+‖M.l2‖:=by
    rw [←hW,hCot,←hV]
    exact (norm_add_le _ _).trans (add_le_add_left hT _)
  have hS:‖M.l2‖≤e+q+e:=by
    nlinarith [sq_nonneg (e-q),norm_nonneg M.l2]
  -- Sharper scalar absorption, q ≤ e + 2 sqrt(e q) ⇒ q ≤ 6e.
  have hAbs:‖M.l2‖≤2*e+q/2:=by
    nlinarith [sq_nonneg (2*e-q/2),norm_nonneg M.l2]
  change q≤6*e
  linarith

end
end R210.Actual
