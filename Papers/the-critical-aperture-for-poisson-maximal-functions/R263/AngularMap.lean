import R263.RadialMeasure
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000

def angularScale (u:ℝ):ℝ := √(1-u^2)
def angularMap (h u:ℝ):ℝ := h*u/angularScale u

lemma angularScale_pos {u:ℝ} (hu:u∈Ioo (-1:ℝ) 1) : 0<angularScale u := by
  unfold angularScale
  exact sqrt_pos.mpr (by nlinarith [mul_pos (show 0<1-u by linarith [hu.2]) (show 0<1+u by linarith [hu.1])])
lemma angularScale_sq {u:ℝ} (hu:u∈Ioo (-1:ℝ) 1) : angularScale u^2=1-u^2 := by
  unfold angularScale
  exact sq_sqrt (by nlinarith [mul_pos (show 0<1-u by linarith [hu.2]) (show 0<1+u by linarith [hu.1])])

lemma angularMap_deriv (h:ℝ) {u:ℝ} (hu:u∈Ioo (-1:ℝ) 1) :
    HasDerivAt (angularMap h) (h/(angularScale u)^3) u := by
  have hs:=angularScale_pos hu
  have hs2:=angularScale_sq hu
  have hu0:0<1-u^2:=by rw [← hs2]; positivity
  have h1:HasDerivAt (fun z:ℝ=>1-z^2) (-(2*u)) u := by
    convert ((hasDerivAt_pow 2 u).const_sub 1) using 1
    ring
  have h2:HasDerivAt angularScale (-u/angularScale u) u := by
    have H:= (hasDerivAt_sqrt hu0.ne').comp u h1
    convert H using 1
    unfold angularScale
    field_simp
    ring
  have H:=((hasDerivAt_id u).const_mul h).div h2 hs.ne'
  convert H using 1
  dsimp
  field_simp [hs.ne']
  linear_combination -(h*angularScale u^3)*hs2

lemma angularMap_inj {h:ℝ} (hh:0<h):InjOn (angularMap h) (Ioo (-1:ℝ) 1) := by
  apply StrictMonoOn.injOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · intro u hu
    exact (angularMap_deriv h hu).continuousAt.continuousWithinAt
  · intro u hu
    have H: u∈Ioo (-1:ℝ) 1:=interior_subset hu
    rw [(angularMap_deriv h H).deriv]
    exact div_pos hh (pow_pos (angularScale_pos H) _)

lemma angularMap_image {h:ℝ} (hh:0<h):
    angularMap h '' Ioo (-1:ℝ) 1=univ := by
  apply Set.eq_univ_of_forall
  intro v
  let R:=√(h^2+v^2)
  have hR:0<R:=Real.sqrt_pos.mpr (by positivity)
  have hR2:R^2=h^2+v^2:=Real.sq_sqrt (by positivity)
  let u:=v/R
  have huv:|v|<R:=by
    have h:=sq_abs v
    nlinarith [sq_pos_of_pos hh,abs_nonneg v]
  have hu:u∈Ioo (-1:ℝ) 1 := by
    have h:=abs_lt.mp huv
    refine ⟨(lt_div_iff₀ hR).mpr (by linarith), (div_lt_one hR).mpr h.2⟩
  have hs:angularScale u=h/R := by
    have hspos:=angularScale_pos hu
    have hs2:=angularScale_sq hu
    have hq:0<h/R:=div_pos hh hR
    have he:(h/R)^2=1-u^2:=by
      dsimp [u]
      field_simp
      nlinarith
    nlinarith
  refine ⟨u,hu,?_⟩
  unfold angularMap
  rw [hs]
  dsimp [u]
  field_simp

lemma angular_lintegral_change {h:ℝ} (hh:0<h) (g:ℝ→ℝ≥0∞):
    (∫⁻ v,g v) =
      ∫⁻ u in Ioo (-1:ℝ) 1, ENNReal.ofReal (h/(angularScale u)^3)*g (angularMap h u) := by
  have H:=one_dim_lintegral_change measurableSet_Ioo
    (fun u hu=>(angularMap_deriv h hu).hasDerivWithinAt) (angularMap_inj hh) g
  rw [angularMap_image hh,Measure.restrict_univ] at H
  rw [H]
  apply setLIntegral_congr_fun measurableSet_Ioo
  refine Eventually.of_forall fun u hu=>?_
  rw [abs_of_nonneg (div_nonneg hh.le (pow_nonneg (angularScale_pos hu).le _))]

lemma positive_scale_lintegral {c:ℝ} (hc:0<c) (g:ℝ→ℝ≥0∞):
    (∫⁻ h in Ioi (0:ℝ),g h)=∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal c*g (c*r) := by
  have H:(fun r:ℝ=>c*r) '' Ioi 0=Ioi 0 := by
    ext h; constructor
    · rintro ⟨r,hr,rfl⟩; exact mul_pos hc hr
    · intro hh; refine ⟨h/c,div_pos hh hc,?_⟩;field_simp
  have H2:=one_dim_lintegral_change (A:=Ioi (0:ℝ)) (f:=fun r:ℝ=>c*r) (f':=fun _=>c) measurableSet_Ioi
    (fun x hx=>by simpa only [mul_one] using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)
    (fun a ha b hb hab=>mul_left_cancel₀ hc.ne' hab) g
  simpa only [H,abs_of_pos hc] using H2

end
end R263
