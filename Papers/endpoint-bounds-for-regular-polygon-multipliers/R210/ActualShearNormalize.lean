import R210.ActualNormalizedPackets
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Matrix
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

def shearMap (h d slope:ℝ):Plane→ₗ[ℝ]Plane:=
  Matrix.toEuclideanLin !![h⁻¹,0; -slope/d,d⁻¹]

lemma shearMap_apply (h d slope:ℝ) (x:Plane):
    shearMap h d slope x=!₂[x 0/h,(x 1-slope*x 0)/d]:=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [shearMap,Matrix.toEuclideanLin_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

def shearEquiv (h d slope:ℝ) (hh:0<h) (hd:0<d):Plane≃ₗ[ℝ]Plane:=
  LinearEquiv.ofBijective (shearMap h d slope) (by
    constructor
    · intro x y H
      rw [shearMap_apply,shearMap_apply] at H
      have H0:=congrArg (fun x:Plane=>x 0) H
      have H1:=congrArg (fun x:Plane=>x 1) H
      simp at H0 H1
      have E0:x 0=y 0:=(div_left_inj' hh.ne').mp H0
      have E1:x 1=y 1:=by have HX:=(div_left_inj' hd.ne').mp H1;rw [E0] at HX;linarith
      apply PiLp.ext;intro i;fin_cases i <;> assumption
    · intro y
      refine ⟨!₂[h*y 0,d*y 1+slope*h*y 0],?_⟩
      rw [shearMap_apply]
      apply PiLp.ext;intro i;fin_cases i <;> simp <;> field_simp [hh.ne',hd.ne'] <;> ring)

lemma shearEquiv_apply (h d slope:ℝ) (hh:0<h) (hd:0<d) (x:Plane):
    shearEquiv h d slope hh hd x=!₂[x 0/h,(x 1-slope*x 0)/d]:=shearMap_apply h d slope x

def fineParameters (t h δ slope:ℝ):PacketParameter:=
  ![0, -2*h*(t+R210.upperArc t*slope)/δ^2, -2*R210.upperArc t,
    -(h^2/δ^2)*(1+slope^2), -2*h*slope, -δ^2,
    t,h,0,R210.upperArc t,h*slope,δ^2]

lemma fine_normalizedAffine (t h δ slope:ℝ) (hh:0<h) (hδ:0<δ) (ξ:Plane):
    let A:=shearEquiv h (δ^2) slope hh (sq_pos_of_pos hδ)
    let c:=!₂[t,R210.upperArc t]
    normalizedAffine (fineParameters t h δ slope) (A ξ-A c)=ξ:=by
  intro A c
  rw [←map_sub]
  unfold A
  rw [shearEquiv_apply]
  unfold normalizedAffine fineParameters c
  apply PiLp.ext;intro i;fin_cases i <;> simp [PiLp.sub_apply] <;> field_simp [hh.ne',hδ.ne'] <;> ring

lemma fine_normalizedPoly (t h δ slope:ℝ) (hh:0<h) (hδ:0<δ) (ht:|t|≤1) (ξ:Plane):
    let A:=shearEquiv h (δ^2) slope hh (sq_pos_of_pos hδ)
    let c:=!₂[t,R210.upperArc t]
    normalizedPoly (fineParameters t h δ slope) (A ξ-A c)=
      (1-(ξ 0)^2-(ξ 1)^2)/δ^2:=by
  intro A c
  let z:=A ξ-A c
  have HAF:normalizedAffine (fineParameters t h δ slope) z=ξ:=fine_normalizedAffine t h δ slope hh hδ ξ
  have HX:=congrArg (fun x:Plane=>x 0) HAF
  have HY:=congrArg (fun x:Plane=>x 1) HAF
  change t+h*z 0+0*z 1=ξ 0 at HX
  change R210.upperArc t+h*slope*z 0+δ^2*z 1=ξ 1 at HY
  simp at HX
  change normalizedPoly (fineParameters t h δ slope) z=_
  rw [←HX,←HY]
  unfold normalizedPoly fineParameters
  simp
  have H:(R210.upperArc t)^2=1-t^2:=Real.sq_sqrt (by nlinarith [sq_abs t,abs_nonneg t])
  field_simp [hδ.ne']
  linear_combination H

lemma fine_parameter_bound {t h δ D slope:ℝ} (ht:|t|≤1) (hh:0<h) (hδ:0<δ) (hδ1:δ≤1) (hhδ:h≤δ)
    (hD:0<D) (hHD:h*D=δ) (hSlope:|slope|≤10)
    (hSlopeErr:|slope+t/R210.upperArc t|≤1010*D*δ)
    (hb:0<R210.upperArc t) (hb1:R210.upperArc t≤1):
    ∀ i:Fin 12,|fineParameters t h δ slope i|≤10000:=by
  let b:=R210.upperArc t
  have H1:|t+b*slope|≤1010*D*δ:=by
    rw [show t+b*slope=b*(slope+t/b) by field_simp [hb.ne'];ring,abs_mul,abs_of_pos hb]
    exact (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _)).trans (by simpa using hSlopeErr)
  have H2:|(-2*h*(t+b*slope)/δ^2)|≤2020:=by
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_pos hh,abs_of_nonneg (sq_nonneg δ)]
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
    have H:=mul_le_mul_of_nonneg_left H1 (by positivity:0≤2*h)
    rw [show 2*h*(1010*D*δ)=2020*(h*D)*δ by ring,hHD] at H
    nlinarith
  have hSq:(h^2/δ^2)≤1:=(div_le_one (sq_pos_of_pos hδ)).mpr (pow_le_pow_left₀ hh.le hhδ 2)
  have hSlope2:slope^2≤100:=by have H:=pow_le_pow_left₀ (abs_nonneg _) hSlope 2;rw [sq_abs] at H;norm_num at H;exact H
  have H3:(h^2/δ^2)*(1+slope^2)≤101:=by
    exact (mul_le_mul_of_nonneg_right hSq (by positivity)).trans (by nlinarith)
  intro i
  fin_cases i <;> simp only [fineParameters,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,abs_zero,abs_neg] <;> try norm_num
  · have HH:=H2.trans (by norm_num: (2020:ℝ)≤10000)
    simpa [abs_div,abs_mul,abs_neg] using HH
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · rw [abs_of_nonneg (by positivity)]
    exact H3.trans (by norm_num)
  · rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num),abs_of_pos hh]
    nlinarith [mul_le_mul hhδ hSlope (abs_nonneg slope) hδ.le]
  · nlinarith [sq_nonneg δ]
  · exact ht.trans (by norm_num)
  · rw [abs_of_pos hh];linarith
  · rw [abs_of_pos hb];linarith
  · rw [abs_mul,abs_of_pos hh];nlinarith [mul_le_mul hhδ hSlope (abs_nonneg slope) hδ.le]
  · nlinarith [sq_nonneg δ]

end
end R210.Actual
