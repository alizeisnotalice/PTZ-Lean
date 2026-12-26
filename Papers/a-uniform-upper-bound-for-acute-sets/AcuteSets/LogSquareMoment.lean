import AcuteSets.MatchingLength
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped ENNReal

def laplaceQuantileSq (u : ℝ) : ℝ := Real.log (1-u)^2/2

theorem laplaceQuantileSq_positive {u : ℝ} (hu : u∈Ioo (0:ℝ) 1) :
    0<laplaceQuantileSq u := by
  have h : Real.log (1-u)<0 := Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1])
  exact div_pos (sq_pos_of_ne_zero h.ne) (by norm_num)

/-- The true exponential substitution maps the full positive half-line
onto the open unit probability interval, with its actual Jacobian. -/
theorem exp_probability_image : (fun x : ℝ=>1-Real.exp (-x)) '' Ioi 0=Ioo (0:ℝ) 1 := by
  ext u;constructor
  · rintro ⟨x,hx,rfl⟩
    have h : Real.exp (-x)<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
    exact ⟨sub_pos.mpr h,by change 1-Real.exp (-x)<1; linarith [Real.exp_pos (-x)]⟩
  · intro hu
    refine ⟨-Real.log (1-u),neg_pos.mpr (Real.log_neg (sub_pos.mpr hu.2) (by linarith [hu.1])),?_⟩
    change 1-Real.exp (-(-Real.log (1-u)))=u
    rw [neg_neg,Real.exp_log (sub_pos.mpr hu.2)]
    ring

theorem exp_probability_derivative (x : ℝ) :
    HasDerivAt (fun x=>1-Real.exp (-x)) (Real.exp (-x)) x := by
  simpa using (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).const_sub 1)

theorem exp_probability_inj : Function.Injective (fun x : ℝ=>1-Real.exp (-x)) := by
  intro x y h
  change 1-Real.exp (-x)=1-Real.exp (-y) at h
  have h' : Real.exp (-x)=Real.exp (-y) := by linarith
  exact neg_injective (Real.exp_injective h')

theorem laplaceQuantileSq_integrable : IntegrableOn laplaceQuantileSq (Ioo 0 1) volume := by
  rw [←exp_probability_image,integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x _=>(exp_probability_derivative x).hasDerivWithinAt) exp_probability_inj.injOn]
  have h := (Real.GammaIntegral_convergent (s:=3) (by norm_num)).const_mul (1/2:ℝ)
  have he : (fun x : ℝ=>|Real.exp (-x)| • laplaceQuantileSq (1-Real.exp (-x)))=
      fun x=>(1/2:ℝ)*(Real.exp (-x)*x^((3:ℝ)-1)) := by
    funext x
    rw [abs_of_pos (Real.exp_pos _),smul_eq_mul,laplaceQuantileSq,show 1-(1-Real.exp (-x))=Real.exp (-x) by ring,
      Real.log_exp,show (3:ℝ)-1=(2:ℕ) by norm_num,Real.rpow_natCast]
    ring
  rw [he]
  exact h

/-- The actual variance-one Laplace central integrand has integral one
on the whole probability interval. No endpoint is sampled or dropped. -/
theorem laplaceQuantileSq_integral : ∫ u in Ioo 0 1,laplaceQuantileSq u=1 := by
  rw [←exp_probability_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _=>(exp_probability_derivative x).hasDerivWithinAt) exp_probability_inj.injOn]
  have he : (fun x : ℝ=>|Real.exp (-x)| • laplaceQuantileSq (1-Real.exp (-x))) =
      fun x=>(1/2:ℝ)*(x^2*Real.exp (-x)) := by
    funext x
    rw [abs_of_pos (Real.exp_pos _),smul_eq_mul,laplaceQuantileSq,show 1-(1-Real.exp (-x))=Real.exp (-x) by ring,Real.log_exp]
    ring
  rw [he,integral_const_mul]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=3) (r:=1) (by norm_num) (by norm_num)
  norm_num [Real.Gamma_add_one,Real.Gamma_one,Real.rpow_natCast] at h
  rw [h]
  norm_num

/-- General continuous-probability one-crossing prefix integral tool.
If the ratio F/G is decreasing, G>0 in the open probability interval,
and the total integrals agree, every central prefix of F dominates that
of G. Equalities and both endpoints are included. -/
theorem one_crossing_central_prefix {F G : ℝ→ℝ}
    (hG : ∀ u∈Ioo (0:ℝ) 1,0<G u)
    (hRatio : AntitoneOn (fun u=>F u/G u) (Ioo 0 1))
    (hFi : IntegrableOn F (Ioo 0 1)) (hGi : IntegrableOn G (Ioo 0 1))
    (he : (∫ x in Ioo 0 1,F x)=∫ x in Ioo 0 1,G x)
    {f : ℝ} (hf : f∈Icc (0:ℝ) 1) :
    (∫ x in Ioo 0 f,G x)≤∫ x in Ioo 0 f,F x := by
  rcases eq_or_lt_of_le hf.1 with h0|h0
  · rw [←h0,Ioo_self]; simp
  rcases eq_or_lt_of_le hf.2 with h1|h1
  · rw [h1,he]
  have hfm : f∈Ioo (0:ℝ) 1 := ⟨h0,h1⟩
  have hsub : Ioo (0:ℝ) f⊆Ioo 0 1 := Ioo_subset_Ioo_right h1.le
  by_cases h : G f≤F f
  · apply setIntegral_mono_on (hGi.mono_set hsub) (hFi.mono_set hsub) measurableSet_Ioo
    intro u hu
    have hum := hsub hu
    have hr : 1≤F f/G f := (one_le_div (hG f hfm)).mpr h
    exact (one_le_div (hG u hum)).mp (hr.trans (hRatio hum hfm hu.2.le))
  · have hlt : F f<G f := lt_of_not_ge h
    let P := Ioc (0:ℝ) f
    let T := Ioo f (1:ℝ)
    have hP : P⊆Ioo (0:ℝ) 1 := fun x hx=>⟨hx.1,hx.2.trans_lt h1⟩
    have hT : T⊆Ioo (0:ℝ) 1 := Ioo_subset_Ioo_left h0.le
    have hd : Disjoint P T := Set.disjoint_left.mpr (fun x hx hy=>not_lt_of_ge hx.2 hy.1)
    have hu : P∪T=Ioo (0:ℝ) 1 := by
      ext x;constructor
      · intro hx; exact union_subset hP hT hx
      · intro hx
        by_cases hh : x≤f
        · exact Or.inl ⟨hx.1,hh⟩
        · exact Or.inr ⟨lt_of_not_ge hh,hx.2⟩
    have ht := setIntegral_mono_on (hFi.mono_set hT) (hGi.mono_set hT) measurableSet_Ioo (fun u hu=>by
      have hum := hT hu
      exact (div_le_one (hG u hum)).mp ((hRatio hfm hum hu.1.le).trans ((div_le_one (hG f hfm)).mpr hlt.le)))
    rw [←hu,setIntegral_union hd measurableSet_Ioo (hFi.mono_set hP) (hFi.mono_set hT),
      setIntegral_union hd measurableSet_Ioo (hGi.mono_set hP) (hGi.mono_set hT)] at he
    change (∫ x in Ioc 0 f,F x)+(∫ x in Ioo f 1,F x)=(∫ x in Ioc 0 f,G x)+(∫ x in Ioo f 1,G x) at he
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at he
    linarith

end AcuteSets
