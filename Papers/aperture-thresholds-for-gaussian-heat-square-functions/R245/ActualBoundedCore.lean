import R245.ActualHeatPDE
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma heatPref_antitone {d:ℕ} {a t:ℝ} (ha:0<a) (hat:a≤t) :
    heatPref d t≤heatPref d a := by
  unfold heatPref
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (mul_le_mul_of_nonneg_left hat (by positivity)) (by have h : (0:ℝ)≤d:=Nat.cast_nonneg _; linarith)

lemma heatKernel_interval_envelope {d:ℕ} {a b t:ℝ} (ha:0<a) (hat:a≤t) (htb:t≤b)
    (x y:HeatSpace d) :
    heatKernel d t x y≤(heatPref d a/heatPref d b)*heatKernel d b x y := by
  have ht:=ha.trans_le hat
  have hb:=ht.trans_le htb
  have hR:=radiusSq_nonneg (y-x)
  have hE : Real.exp (-radiusSq (y-x)/(4*t))≤Real.exp (-radiusSq (y-x)/(4*b)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div,neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left hR (by positivity : 0<4*t)
      (mul_le_mul_of_nonneg_left htb (by norm_num)))
  rw [heatKernel_exp _ _ _ ht,heatKernel_exp _ _ _ hb]
  calc
    _ ≤ heatPref d a*Real.exp (-radiusSq (y-x)/(4*b)) :=
      mul_le_mul (heatPref_antitone ha hat) hE (Real.exp_pos _).le (heatPref_pos d ha).le
    _ = _ := by
      change _=heatPref d a/heatPref d b*(heatPref d b*Real.exp (-radiusSq (y-x)/(4*b)))
      field_simp [ne_of_gt (heatPref_pos d hb)] <;> ring

/-- Uniform polynomial Gaussian envelopes for all times in a compact
positive interval. The wider fixed Gaussian is the actual normalized
heat probability, not an abstract domination assumption. -/
theorem heatKernel_all_envelopes {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b) :
    ∃ C:ℝ,0<C∧∀ t∈Icc a b,∀ x y:HeatSpace d,
      heatKernel d t x y≤C*heatKernel d (2*b) x y ∧
      |heatDtK t x y|≤C*heatKernel d (2*b) x y ∧
      ∀ i:Fin d,|heatDK t i x y|≤C*heatKernel d (2*b) x y ∧
        |heatD2K t i x y|≤C*heatKernel d (2*b) x y := by
  have hb:=ha.trans_le hab
  let L:=heatPref d a/heatPref d (2*b)
  let C:=L*(1+(d:ℝ)/(2*a)+(2*b)/a^2+(1+8*b)/(2*a)+(2*b)/a^2+1/(2*a))
  have hL : 0<L:=by dsimp [L]; exact div_pos (heatPref_pos d ha) (heatPref_pos d (by positivity))
  have hC :0<C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro t ht x y
  have htp:=ha.trans_le ht.1
  have hR:=radiusSq_nonneg (y-x)
  let E:=Real.exp (-radiusSq (y-x)/(8*b))
  have hE:0<E:=Real.exp_pos _
  have hE1:E≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR) (by positivity))
  have hRexp : radiusSq (y-x)*E≤8*b := by
    have h : radiusSq (y-x)/(8*b)≤Real.exp (radiusSq (y-x)/(8*b)) :=
      (le_add_of_nonneg_right (by norm_num :(0:ℝ)≤1)).trans (Real.add_one_le_exp _)
    have hh:=mul_le_mul_of_nonneg_right h hE.le
    dsimp [E] at hh
    rw [← Real.exp_add,show radiusSq (y-x)/(8*b)+(-radiusSq (y-x)/(8*b))=0 by ring,Real.exp_zero] at hh
    exact (by
      have h' := mul_le_mul_of_nonneg_right hh (by positivity : 0≤8*b)
      have he : radiusSq (y-x)/(8*b)*Real.exp (-radiusSq (y-x)/(8*b))*(8*b)=radiusSq (y-x)*E := by
        rw [mul_right_comm]
        dsimp [E]
        congr 1
        field_simp [ne_of_gt hb] <;> ring
      rwa [he,one_mul] at h' )
  have hK : heatKernel d t x y≤L*heatKernel d (2*b) x y*E := by
    calc
      _ ≤ (heatPref d a/heatPref d b)*heatKernel d b x y := heatKernel_interval_envelope ha ht.1 ht.2 x y
      _ = _ := by
        rw [heatKernel_exp _ _ _ hb,heatKernel_exp _ _ _ (by positivity)]
        rw [show 4*(2*b)=8*b by ring]
        change (heatPref d a/heatPref d b)*(heatPref d b*Real.exp (-radiusSq (y-x)/(4*b)))=
          L*(heatPref d (2*b)*Real.exp (-radiusSq (y-x)/(8*b)))*E
        dsimp [L,E]
        rw [show Real.exp (-radiusSq (y-x)/(4*b))=Real.exp (-radiusSq (y-x)/(8*b))*Real.exp (-radiusSq (y-x)/(8*b)) by rw [← Real.exp_add]; congr 1; ring]
        field_simp [ne_of_gt (heatPref_pos d hb),ne_of_gt (heatPref_pos d (by positivity : 0<2*b))] <;> ring
  have hAinv : 1/(2*t)≤1/(2*a):=one_div_le_one_div_of_le (by positivity) (by linarith [ht.1])
  have hBsq : 1/(4*t^2)≤1/(4*a^2):=one_div_le_one_div_of_le (by positivity) (by
    nlinarith [mul_le_mul_of_nonneg_left ht.1 ha.le,mul_le_mul_of_nonneg_right ht.1 htp.le])
  have hCK : L≤C := by
    dsimp [C]
    apply le_mul_of_one_le_right hL.le
    have h1:0≤(d:ℝ)/(2*a):=by positivity
    have h2:0≤(2*b)/a^2:=by positivity
    have h3:0≤(1+8*b)/(2*a):=by positivity
    have h4:0≤1/(2*a):=by positivity
    linarith
  have hKnon:=heatKernel_nonneg (2*b) x y
  refine ⟨hK.trans ((mul_le_of_le_one_right (by positivity : 0≤L*heatKernel d (2*b) x y) hE1).trans
    (mul_le_mul_of_nonneg_right hCK hKnon)),?_,?_⟩
  · unfold heatDtK
    rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _)]
    have hh : |-(d:ℝ)/(2*t)+radiusSq (y-x)/(4*t^2)|≤(d:ℝ)/(2*t)+radiusSq (y-x)/(4*t^2) := by
      rw [show -(d:ℝ)/(2*t)= -((d:ℝ)/(2*t)) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_neg,abs_of_nonneg (by positivity : 0≤(d:ℝ)/(2*t)),abs_of_nonneg (by positivity : 0≤radiusSq (y-x)/(4*t^2))])
    have hh2 : ((d:ℝ)/(2*t)+radiusSq (y-x)/(4*t^2))*E≤(d:ℝ)/(2*a)+(2*b)/a^2 := by
      rw [add_mul]
      have H1 : (d:ℝ)/(2*t)*E≤(d:ℝ)/(2*a) :=
        (mul_le_of_le_one_right (by positivity) hE1).trans (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hAinv (Nat.cast_nonneg d))
      have H2 : radiusSq (y-x)/(4*t^2)*E≤(2*b)/a^2 := by
        calc
          _ = (radiusSq (y-x)*E)*(1/(4*t^2)) := by ring
          _ ≤ (8*b)*(1/(4*a^2)) := mul_le_mul hRexp hBsq (by positivity) (by positivity)
          _ = _ := by ring
      exact add_le_add H1 H2
    calc
      _ ≤ ((d:ℝ)/(2*t)+radiusSq (y-x)/(4*t^2))*(L*heatKernel d (2*b) x y*E) :=
        mul_le_mul hh hK (heatKernel_nonneg _ _ _) (by positivity)
      _ = L*(((d:ℝ)/(2*t)+radiusSq (y-x)/(4*t^2))*E)*heatKernel d (2*b) x y := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hKnon
        apply le_trans (mul_le_mul_of_nonneg_left hh2 hL.le)
        dsimp [C]
        apply mul_le_mul_of_nonneg_left _ hL.le
        have h1:0≤(1+8*b)/(2*a):=by positivity
        have h2:0≤(2*b)/a^2:=by positivity
        have h3:0≤1/(2*a):=by positivity
        linarith
  · intro i
    have hs : (y i-x i)^2≤radiusSq (y-x):=coord_sq_le_radius (y-x) i
    have hsE : (y i-x i)^2*E≤8*b := (mul_le_mul_of_nonneg_right hs hE.le).trans hRexp
    constructor
    · unfold heatDK
      rw [abs_mul,abs_div,abs_of_pos (by positivity : 0<2*t),abs_of_nonneg (heatKernel_nonneg _ _ _)]
      have habs : |y i-x i|≤1+(y i-x i)^2 := by nlinarith [sq_nonneg (|y i-x i|-1/2),sq_abs (y i-x i)]
      have hAbsE : |y i-x i| *E≤1+8*b := by
        calc
          _ ≤ (1+(y i-x i)^2)*E := mul_le_mul_of_nonneg_right habs hE.le
          _ = E+(y i-x i)^2*E := by ring
          _ ≤ _ := add_le_add hE1 hsE
      have hh : |y i-x i|/(2*t)*E≤(1+8*b)/(2*a) := by
        rw [show |y i-x i|/(2*t)*E=(|y i-x i| *E)*(1/(2*t)) by ring]
        exact mul_le_mul hAbsE (by simpa only [one_div] using hAinv) (by positivity) (by positivity)
      calc
        _ ≤ |y i-x i|/(2*t)*(L*heatKernel d (2*b) x y*E) := mul_le_mul_of_nonneg_left hK (by positivity)
        _ = L*(|y i-x i|/(2*t)*E)*heatKernel d (2*b) x y := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hKnon
          apply le_trans (mul_le_mul_of_nonneg_left hh hL.le)
          dsimp [C]
          apply mul_le_mul_of_nonneg_left _ hL.le
          have h1:0≤(d:ℝ)/(2*a):=by positivity
          have h2:0≤(2*b)/a^2:=by positivity
          have h3:0≤1/(2*a):=by positivity
          linarith
    · unfold heatD2K
      rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _)]
      have hh : |(y i-x i)^2/(4*t^2)-1/(2*t)|≤(y i-x i)^2/(4*t^2)+1/(2*t) := by
        have hh' := abs_add_le ((y i-x i)^2/(4*t^2)) (-(1/(2*t)))
        rw [abs_neg,abs_of_nonneg (by positivity : 0≤(y i-x i)^2/(4*t^2)),abs_of_nonneg (by positivity :0≤1/(2*t))] at hh'
        exact hh' 
      have hh2 : ((y i-x i)^2/(4*t^2)+1/(2*t))*E≤2*b/a^2+1/(2*a) := by
        rw [add_mul]
        apply add_le_add
        · rw [show (y i-x i)^2/(4*t^2)*E=((y i-x i)^2*E)*(1/(4*t^2)) by ring]
          exact (mul_le_mul hsE hBsq (by positivity) (by positivity)).trans_eq (by ring)
        · exact (mul_le_of_le_one_right (by positivity) hE1).trans hAinv
      calc
        _ ≤ ((y i-x i)^2/(4*t^2)+1/(2*t))*(L*heatKernel d (2*b) x y*E) :=
          mul_le_mul hh hK (heatKernel_nonneg _ _ _) (by positivity)
        _ = L*(((y i-x i)^2/(4*t^2)+1/(2*t))*E)*heatKernel d (2*b) x y := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hKnon
          apply le_trans (mul_le_mul_of_nonneg_left hh2 hL.le)
          dsimp [C]
          apply mul_le_mul_of_nonneg_left _ hL.le
          have h1:0≤(d:ℝ)/(2*a):=by positivity
          have h2:0≤(2*b)/a^2:=by positivity
          have h3:0≤(1+8*b)/(2*a):=by positivity
          linarith

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def heatR {d:ℕ} (t:ℝ) (g:HeatSpace d→ℝ) (x:HeatSpace d) : ℝ :=
  if t=0 then g x else ∫ y,heatKernel d t x y*g y

def heatR_DK {d:ℕ} (t:ℝ) (g:HeatSpace d→ℝ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  ∫ y,heatDK t i x y*g y

def heatR_D2 {d:ℕ} (t:ℝ) (g:HeatSpace d→ℝ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  ∫ y,heatD2K t i x y*g y

def heatR_Dt {d:ℕ} (t:ℝ) (g:HeatSpace d→ℝ) (x:HeatSpace d) : ℝ :=
  ∫ y,heatDtK t x y*g y

lemma heatKernel_translate {d:ℕ} (t:ℝ) (x y z:HeatSpace d) :
    heatKernel d t (x+z) (y+z)=heatKernel d t x y := by
  unfold heatKernel heat1
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.add_apply,add_sub_add_right_eq_sub]

lemma heatR_shift {d:ℕ} (t:ℝ) (ht:0<t) (g:HeatSpace d→ℝ) (x:HeatSpace d) :
    heatR t g x=∫ z:HeatSpace d,heatKernel d t 0 z*g (x+z) := by
  rw [heatR,if_neg (ne_of_gt ht),← integral_add_left_eq_self (f:=fun y=>heatKernel d t x y*g y) (μ:=volume) x]
  apply integral_congr_ae
  filter_upwards with z
  have he:heatKernel d t x (x+z)=heatKernel d t 0 z := by
    simpa only [zero_add,add_comm z x] using heatKernel_translate t (0:HeatSpace d) z x
  rw [he]

lemma coordLine_add {d:ℕ} (x z:HeatSpace d) (i:Fin d) (h:ℝ) :
    coordLine x i h+z=coordLine (x+z) i h := by
  ext j
  simp only [coordLine,Pi.add_apply]
  ring

lemma radius_shift_lower {d:ℕ} (x y:HeatSpace d) (i:Fin d) (h:ℝ) :
    radiusSq (y-coordLine x i h)≥radiusSq (y-x)/2-h^2 := by
  unfold radiusSq
  rw [Finset.sum_div]
  have he: (h^2:ℝ)=∑ j:Fin d,if j=i then h^2 else 0 := by simp
  rw [he,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj:j=i
  · subst j
    simp only [Pi.sub_apply,coordLine_same,if_true]
    nlinarith [sq_nonneg (y i-x i-2*h)]
  · simp only [coordLine,Pi.sub_apply,if_neg hj,add_zero,sub_zero]
    nlinarith [sq_nonneg (y j-x j)]

lemma heatKernel_shift_bound {d:ℕ} (t:ℝ) (ht:0<t) (x y:HeatSpace d) (i:Fin d) (h:ℝ) (hh:|h|≤1) :
    heatKernel d t (coordLine x i h) y≤
      (heatPref d t/heatPref d (2*t)*Real.exp (1/(4*t)))*heatKernel d (2*t) x y := by
  have hs := radius_shift_lower x y i h
  have hh2:h^2≤1 := by
    have := pow_le_pow_left₀ (abs_nonneg h) hh 2
    simpa [sq_abs] using this
  have hE : -radiusSq (y-coordLine x i h)/(4*t)≤ -radiusSq (y-x)/(8*t)+1/(4*t) := by
    apply (div_le_iff₀ (by positivity : 0<4*t)).2
    have H : (-radiusSq (y-x)/(8*t)+1/(4*t))*(4*t)= -radiusSq (y-x)/2+1 := by field_simp [ne_of_gt ht]; ring
    rw [H]; linarith
  rw [heatKernel_exp _ _ _ ht,heatKernel_exp _ _ _ (by positivity)]
  calc
    _ ≤ heatPref d t*Real.exp (-radiusSq (y-x)/(8*t)+1/(4*t)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE) (heatPref_pos d ht).le
    _ = _ := by
      rw [Real.exp_add,show 4*(2*t)=8*t by ring]
      change _=(heatPref d t/heatPref d (2*t)*Real.exp (1/(4*t)))*(heatPref d (2*t)*Real.exp (-radiusSq (y-x)/(8*t)))
      field_simp [ne_of_gt (heatPref_pos d (by positivity : 0<2*t))]
      ring

/-- A single dominating wider Gaussian for all first and second
spatial kernel derivatives along a unit coordinate neighborhood. -/
lemma heatKernel_local_coord_envelope {d:ℕ} (t:ℝ) (ht:0<t) (x:HeatSpace d) (i:Fin d) :
    ∃ C:ℝ,0<C∧∀ h∈Metric.ball (0:ℝ) 1,∀ y:HeatSpace d,
      heatKernel d t (coordLine x i h) y≤C*heatKernel d (4*t) x y ∧
      |heatDK t i (coordLine x i h) y|≤C*heatKernel d (4*t) x y ∧
      |heatD2K t i (coordLine x i h) y|≤C*heatKernel d (4*t) x y := by
  obtain ⟨C,hC,h⟩:=heatKernel_all_envelopes (d:=d) ht le_rfl
  let D:=heatPref d (2*t)/heatPref d (2*(2*t))*Real.exp (1/(4*(2*t)))
  have hD : 0<D:=by dsimp [D]; have :=heatPref_pos d (by positivity : 0<2*t); have :=heatPref_pos d (by positivity : 0<2*(2*t)); positivity
  refine ⟨C*D,by positivity,?_⟩
  intro a ha y
  have hAbs:|a|≤1:=by rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ha; exact ha.le
  obtain ⟨h0,_,h12⟩:=h t ⟨le_rfl,le_rfl⟩ (coordLine x i a) y
  have hd:=heatKernel_shift_bound (2*t) (by positivity) x y i a hAbs
  have hd' : heatKernel d (2*t) (coordLine x i a) y≤D*heatKernel d (4*t) x y := by
    simpa only [D,show 2*(2*t)=4*t by ring] using hd
  have hmain : C*heatKernel d (2*t) (coordLine x i a) y≤C*D*heatKernel d (4*t) x y := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd' hC.le
  exact ⟨h0.trans hmain,(h12 i).1.trans hmain,(h12 i).2.trans hmain⟩

/-- General parametric integral derivative for a bounded multiplier g,
dominated by an actual integrable kernel D. -/
lemma bounded_param_deriv {d:ℕ} {K K':ℝ→HeatSpace d→ℝ} {g:HeatSpace d→ℝ}
    (hg:Measurable g) (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M)
    {s r:ℝ} (hr:0<r) (hK:∀ u,Measurable (K u)) (hK':∀ u,Measurable (K' u))
    (hK0:Integrable (fun y=>K s y*g y)) {D:HeatSpace d→ℝ} (hD:Integrable D)
    (hDb:∀ u∈Metric.ball s r,∀ y,|K' u y|≤D y)
    (hDiff:∀ u∈Metric.ball s r,∀ y,HasDerivAt (fun u=>K u y) (K' u y) u) :
    HasDerivAt (fun u=>∫ y,K u y*g y) (∫ y,K' s y*g y) s := by
  have hB : ∀ᵐ y:HeatSpace d ∂volume,∀ u∈Metric.ball s r,‖K' u y*g y‖≤M*D y := by
    filter_upwards with y u hu
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul (hgb y) (hDb u hu y) (abs_nonneg _) hM
  obtain ⟨_,h⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u y=>K u y*g y) (F':=fun u y=>K' u y*g y) (x₀:=s)
    (bound:=fun y=>M*D y) hr (Eventually.of_forall fun u=>((hK u).mul hg).aestronglyMeasurable)
    hK0 (((hK' s).mul hg).aestronglyMeasurable) hB (hD.const_mul M)
    (Eventually.of_forall fun y u hu=>(hDiff u hu y).mul_const _)
  exact h

lemma heatR_bounded_integrable {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) :
    Integrable (fun y=>heatKernel d t x y*g y) := by
  have hm : Measurable (heatKernel d t x) := by unfold heatKernel heat1; fun_prop
  apply ((heatKernel_integrable t x ht).const_mul M).mono'
    ((hm.mul hg).aestronglyMeasurable)
  filter_upwards with y
  change ‖heatKernel d t x y*g y‖≤M*heatKernel d t x y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _),mul_comm]
  exact mul_le_mul_of_nonneg_right (hgb y) (heatKernel_nonneg _ _ _)

lemma heatR_bounded {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) : |heatR t g x|≤M := by
  rw [heatR,if_neg (ne_of_gt ht)]
  calc
    _ = ‖∫ y,heatKernel d t x y*g y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ y,‖heatKernel d t x y*g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y,M*heatKernel d t x y := by
      apply integral_mono (heatR_bounded_integrable t ht hg M hM hgb x).norm
        ((heatKernel_integrable t x ht).const_mul M)
      intro y
      change ‖heatKernel d t x y*g y‖≤M*heatKernel d t x y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _),mul_comm]
      exact mul_le_mul_of_nonneg_right (hgb y) (heatKernel_nonneg _ _ _)
    _ = M := by rw [integral_const_mul,heatKernel_mass _ _ ht,mul_one]

lemma heatR_coord_kernel_deriv {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatR t g (coordLine x i h)) (heatR_DK t g i x) 0 := by
  obtain ⟨C,hC,hD⟩:=heatKernel_local_coord_envelope t ht x i
  let K := fun h y=>heatKernel d t (coordLine x i h) y
  let K' := fun h y=>heatDK t i (coordLine x i h) y
  have hK (u:ℝ) : Measurable (K u) := by dsimp [K]; unfold heatKernel heat1; fun_prop
  have hK' (u:ℝ) : Measurable (K' u) := by dsimp [K']; unfold heatDK heatKernel heat1; fun_prop
  have hI: Integrable (fun y=>K 0 y*g y):=heatR_bounded_integrable t ht hg M hM hgb _
  have H := bounded_param_deriv hg M hM hgb zero_lt_one hK hK' hI
    ((heatKernel_integrable (4*t) x (by positivity)).const_mul C)
    (fun u hu y=>(hD u hu y).2.1)
    (fun u hu y=>by simpa [K,K',heatDK] using heatKernel_coord_deriv t ht x y i u)
  unfold heatR_DK
  simp only [heatR,if_neg (ne_of_gt ht)]
  convert H using 1
  simp [K',coordLine_zero]

lemma heatR_second_kernel_deriv {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatR_DK t g i (coordLine x i h)) (heatR_D2 t g i x) 0 := by
  obtain ⟨C,hC,hD⟩:=heatKernel_local_coord_envelope t ht x i
  let K := fun h y=>heatDK t i (coordLine x i h) y
  let K' := fun h y=>heatD2K t i (coordLine x i h) y
  have hK (u:ℝ) : Measurable (K u) := by dsimp [K]; unfold heatDK heatKernel heat1; fun_prop
  have hK' (u:ℝ) : Measurable (K' u) := by dsimp [K']; unfold heatD2K heatKernel heat1; fun_prop
  have hI: Integrable (fun y=>K 0 y*g y) := by
    apply ((heatKernel_integrable (4*t) x (by positivity)).const_mul (M*C)).mono'
      (((hK 0).mul hg).aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,mul_comm,mul_assoc]
    exact mul_le_mul (hgb y) ((hD 0 (Metric.mem_ball_self zero_lt_one) y).2.1) (abs_nonneg _) hM
  have H := bounded_param_deriv hg M hM hgb zero_lt_one hK hK' hI
    ((heatKernel_integrable (4*t) x (by positivity)).const_mul C)
    (fun u hu y=>(hD u hu y).2.2)
    (fun u hu y=>heatDK_coord_deriv t ht x y i u)
  unfold heatR_D2 heatR_DK
  convert H using 1
  simp [K',coordLine_zero]

lemma heatR_time_kernel_deriv {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) :
    HasDerivAt (fun t=>heatR t g x) (heatR_Dt t g x) t := by
  obtain ⟨C,hC,hD⟩:=heatKernel_all_envelopes (d:=d) (by positivity : 0<t/2) (by linarith : t/2≤3*t/2)
  let K := fun s y=>heatKernel d s x y
  let K' := fun s y=>heatDtK s x y
  have hK (u:ℝ) : Measurable (K u) := by dsimp [K]; unfold heatKernel heat1; fun_prop
  have hK' (u:ℝ) : Measurable (K' u) := by dsimp [K']; unfold heatDtK heatKernel heat1 radiusSq; fun_prop
  have hball (u:ℝ) (hu:u∈Metric.ball t (t/2)) : u∈Icc (t/2) (3*t/2) := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have H := bounded_param_deriv hg M hM hgb (by positivity : 0<t/2) hK hK'
    (heatR_bounded_integrable t ht hg M hM hgb x)
    ((heatKernel_integrable (2*(3*t/2)) x (by positivity)).const_mul C)
    (fun u hu y=>(hD u (hball u hu) x y).2.1)
    (fun u hu y=>heatKernel_time_deriv u (lt_of_lt_of_le (by positivity) (hball u hu).1) x y)
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with u hu
  simp [heatR,ne_of_gt (show 0<u from hu),K]

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

lemma heatR_coord_shift_deriv {d:ℕ} (t:ℝ) (ht:0<t) {g g1:HeatSpace d→ℝ}
    (hg:Measurable g) (hg1:Measurable g1)
    (M M1:ℝ) (hM:0≤M) (hM1:0≤M1) (hgb:∀ y,|g y|≤M) (hg1b:∀ y,|g1 y|≤M1)
    (x:HeatSpace d) (i:Fin d)
    (hderiv:∀ y h,HasDerivAt (fun h=>g (coordLine y i h)) (g1 (coordLine y i h)) h) :
    HasDerivAt (fun h=>heatR t g (coordLine x i h)) (heatR t g1 x) 0 := by
  let F (h:ℝ) (z:HeatSpace d):=heatKernel d t 0 z*g (coordLine (x+z) i h)
  let F' (h:ℝ) (z:HeatSpace d):=heatKernel d t 0 z*g1 (coordLine (x+z) i h)
  have hK : Measurable (heatKernel d t (0:HeatSpace d)):=by unfold heatKernel heat1; fun_prop
  have hline (h:ℝ) : Measurable (fun z:HeatSpace d=>coordLine (x+z) i h) := by
    apply measurable_pi_lambda
    intro j; unfold coordLine
    exact (measurable_const.add (measurable_pi_apply j)).add_const _
  have hI:Integrable (F 0) := by
    apply ((heatKernel_integrable t (0:HeatSpace d) ht).const_mul M).mono'
      ((hK.mul (hg.comp (hline 0))).aestronglyMeasurable)
    filter_upwards with z
    dsimp [F]
    rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hgb _) (heatKernel_nonneg _ _ _)
  have hBound : ∀ᵐ z:HeatSpace d ∂volume,∀ h∈Metric.ball (0:ℝ) 1,
    ‖F' h z‖≤M1*heatKernel d t 0 z := by
    filter_upwards with z h _
    dsimp [F']
    rw [abs_mul,abs_of_nonneg (heatKernel_nonneg _ _ _),mul_comm]
    exact mul_le_mul_of_nonneg_right (hg1b _) (heatKernel_nonneg _ _ _)
  obtain ⟨_,H⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=F') (x₀:=0) (bound:=fun z=>M1*heatKernel d t 0 z) zero_lt_one
    (Eventually.of_forall fun h=>(hK.mul (hg.comp (hline h))).aestronglyMeasurable) hI
    ((hK.mul (hg1.comp (hline 0))).aestronglyMeasurable) hBound
    ((heatKernel_integrable t (0:HeatSpace d) ht).const_mul M1)
    (Eventually.of_forall fun z h _=>(hderiv (x+z) h).const_mul _)
  have he : (fun h=>heatR t g (coordLine x i h))=(fun h=>∫ z,F h z) := by
    funext h
    rw [heatR_shift t ht g _]
    simp [F,coordLine_add]
  rw [he,heatR_shift t ht g1 x]
  convert H using 1
  simp [F',coordLine_zero]

lemma heatR_DK_commute {d:ℕ} (t:ℝ) (ht:0<t) {g g1:HeatSpace d→ℝ}
    (hg:Measurable g) (hg1:Measurable g1)
    (M M1:ℝ) (hM:0≤M) (hM1:0≤M1) (hgb:∀ y,|g y|≤M) (hg1b:∀ y,|g1 y|≤M1)
    (x:HeatSpace d) (i:Fin d)
    (hderiv:∀ y h,HasDerivAt (fun h=>g (coordLine y i h)) (g1 (coordLine y i h)) h) :
    heatR_DK t g i x=heatR t g1 x :=
  (heatR_coord_kernel_deriv t ht hg M hM hgb x i).unique
    (heatR_coord_shift_deriv t ht hg hg1 M M1 hM hM1 hgb hg1b x i hderiv)

lemma heatR_D2_commute {d:ℕ} (t:ℝ) (ht:0<t) {g g1 g2:HeatSpace d→ℝ}
    (hg:Measurable g) (hg1:Measurable g1) (hg2:Measurable g2)
    (M M1 M2:ℝ) (hM:0≤M) (hM1:0≤M1) (hM2:0≤M2)
    (hgb:∀ y,|g y|≤M) (hg1b:∀ y,|g1 y|≤M1) (hg2b:∀ y,|g2 y|≤M2)
    (x:HeatSpace d) (i:Fin d)
    (hderiv:∀ y h,HasDerivAt (fun h=>g (coordLine y i h)) (g1 (coordLine y i h)) h)
    (hderiv2:∀ y h,HasDerivAt (fun h=>g1 (coordLine y i h)) (g2 (coordLine y i h)) h) :
    heatR_D2 t g i x=heatR t g2 x := by
  have H := heatR_second_kernel_deriv t ht hg M hM hgb x i
  have he (y:HeatSpace d) : heatR_DK t g i y=heatR t g1 y :=
    heatR_DK_commute t ht hg hg1 M M1 hM hM1 hgb hg1b y i hderiv
  simp_rw [he] at H
  exact H.unique (heatR_coord_shift_deriv t ht hg1 hg2 M1 M2 hM1 hM2 hg1b hg2b x i hderiv2)

lemma heatR_Dt_sum_D2 {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) :
    heatR_Dt t g x=∑ i,heatR_D2 t g i x := by
  obtain ⟨C,hC,hD⟩:=heatKernel_all_envelopes (d:=d) ht le_rfl
  have hI (i:Fin d) : Integrable (fun y=>heatD2K t i x y*g y) := by
    have hm : Measurable (heatD2K t i x):=by unfold heatD2K heatKernel heat1; fun_prop
    apply ((heatKernel_integrable (2*t) x (by positivity)).const_mul (M*C)).mono'
      ((hm.mul hg).aestronglyMeasurable)
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,mul_comm,mul_assoc]
    exact mul_le_mul (hgb y) ((hD t ⟨le_rfl,le_rfl⟩ x y).2.2 i).2 (abs_nonneg _) hM
  unfold heatR_Dt heatR_D2
  rw [← integral_finset_sum _ (fun i _=>hI i)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← Finset.sum_mul,heatKernel_laplacian_eq_time]

/-- Actual heat equation for bounded differentiable data with bounded
coordinate derivatives: heat smoothing commutes with the true Laplacian. -/
theorem heatR_time_commute {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ} {g1 g2:Fin d→HeatSpace d→ℝ}
    (hg:Measurable g) (hg1:∀ i,Measurable (g1 i)) (hg2:∀ i,Measurable (g2 i))
    (M M1 M2:ℝ) (hM:0≤M) (hM1:0≤M1) (hM2:0≤M2)
    (hgb:∀ y,|g y|≤M) (hg1b:∀ i y,|g1 i y|≤M1) (hg2b:∀ i y,|g2 i y|≤M2)
    (x:HeatSpace d)
    (hderiv:∀ i y h,HasDerivAt (fun h=>g (coordLine y i h)) (g1 i (coordLine y i h)) h)
    (hderiv2:∀ i y h,HasDerivAt (fun h=>g1 i (coordLine y i h)) (g2 i (coordLine y i h)) h) :
    heatR_Dt t g x=heatR t (fun y=>∑ i,g2 i y) x := by
  rw [heatR_Dt_sum_D2 t ht hg M hM hgb x]
  simp_rw [fun i=>heatR_D2_commute t ht hg (hg1 i) (hg2 i) M M1 M2 hM hM1 hM2 hgb (hg1b i) (hg2b i) x i (hderiv i) (hderiv2 i)]
  simp only [heatR,if_neg (ne_of_gt ht),Finset.mul_sum]
  rw [integral_finset_sum _ (fun i _=>heatR_bounded_integrable t ht (hg2 i) M2 hM2 (hg2b i) x)]

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Evolution of an actual probability heat average of evolving
bounded data. Both differentiation of time and of the input are retained. -/
theorem evolving_heatR_deriv {d:ℕ} (c s:ℝ) (hc:0<c) (hs:0<s)
    {g gT:ℝ→HeatSpace d→ℝ}
    (hgm:∀ v,Measurable (g v)) (hgTm:∀ v,Measurable (gT v))
    (r M M1:ℝ) (hr:0<r) (hM:0≤M) (hM1:0≤M1)
    (hgb:∀ v∈Metric.ball s r,∀ y,|g v y|≤M)
    (hgTb:∀ v∈Metric.ball s r,∀ y,|gT v y|≤M1)
    (hderiv:∀ v∈Metric.ball s r,∀ y,HasDerivAt (fun v=>g v y) (gT v y) v)
    (x:HeatSpace d) :
    HasDerivAt (fun v=>heatR (c*v) (g v) x)
      (c*heatR_Dt (c*s) (g s) x+heatR (c*s) (gT s) x) s := by
  let δ:=min r (s/2)
  have hδ : 0<δ:=lt_min hr (by positivity)
  have hball (v:ℝ) (hv:v∈Metric.ball s δ) : v∈Metric.ball s r ∧ v∈Icc (s/2) (3*s/2) := by
    have h1 := Metric.ball_subset_ball (min_le_left r (s/2)) hv
    have h2 := Metric.ball_subset_ball (min_le_right r (s/2)) hv
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at h2
    exact ⟨h1,⟨by linarith [h2.1],by linarith [h2.2]⟩⟩
  obtain ⟨C,hC,hCbound⟩:=heatKernel_all_envelopes (d:=d) (by positivity : 0<c*(s/2))
    (mul_le_mul_of_nonneg_left (by linarith : s/2≤3*s/2) hc.le)
  let K := fun v y=>heatKernel d (c*v) x y
  let K' := fun v y=>heatDtK (c*v) x y
  let F := fun v y=>K v y*g v y
  let F' := fun v y=>c*K' v y*g v y+K v y*gT v y
  let D := fun y=>heatKernel d (2*(c*(3*s/2))) x y
  have hD : Integrable D:=heatKernel_integrable _ _ (by positivity)
  have hDb (v:ℝ) (hv:v∈Metric.ball s δ) (y:HeatSpace d) :
      K v y≤C*D y ∧ |K' v y|≤C*D y := by
    have ht : c*v∈Icc (c*(s/2)) (c*(3*s/2)) :=
      ⟨mul_le_mul_of_nonneg_left (hball v hv).2.1 hc.le,mul_le_mul_of_nonneg_left (hball v hv).2.2 hc.le⟩
    exact ⟨(hCbound _ ht x y).1,(hCbound _ ht x y).2.1⟩
  have hK (v:ℝ) : Measurable (K v) := by dsimp [K]; unfold heatKernel heat1; fun_prop
  have hK' (v:ℝ) : Measurable (K' v) := by dsimp [K']; unfold heatDtK heatKernel heat1 radiusSq; fun_prop
  have hFm (v:ℝ) : Measurable (F v):=(hK v).mul (hgm v)
  have hF'm (v:ℝ) : Measurable (F' v):=((measurable_const.mul (hK' v)).mul (hgm v)).add ((hK v).mul (hgTm v))
  have hI : Integrable (F s) :=
    heatR_bounded_integrable _ (by positivity) (hgm s) M hM (hgb s (Metric.mem_ball_self hr)) x
  have hB : ∀ᵐ y:HeatSpace d ∂volume,∀ v∈Metric.ball s δ,‖F' v y‖≤(c*C*M+C*M1)*D y := by
    filter_upwards with y v hv
    have h1:=hgb v (hball v hv).1 y
    have h2:=hgTb v (hball v hv).1 y
    have h3:0≤K v y:=heatKernel_nonneg _ _ _
    have hDy : 0≤D y:=heatKernel_nonneg _ _ _
    calc
      _ = |F' v y| := Real.norm_eq_abs _
      _ ≤ |c*K' v y*g v y|+|K v y*gT v y| := abs_add_le _ _
      _ = c*|K' v y| *|g v y|+K v y*|gT v y| := by
        rw [abs_mul,abs_mul,abs_of_pos hc,abs_mul,abs_of_nonneg h3]
      _ ≤ c*(C*D y)*M+(C*D y)*M1 :=
        add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (hDb v hv y).2 hc.le) h1 (abs_nonneg _) (by positivity))
          (mul_le_mul (hDb v hv y).1 h2 (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hDiff : ∀ᵐ y:HeatSpace d ∂volume,∀ v∈Metric.ball s δ,
      HasDerivAt (fun v=>F v y) (F' v y) v := by
    filter_upwards with y v hv
    have hvp:0<v:=lt_of_lt_of_le (by positivity : 0<s/2) (hball v hv).2.1
    have H := ((heatKernel_time_deriv (c*v) (by positivity) x y).comp v ((hasDerivAt_id v).const_mul c)).mul
      (hderiv v (hball v hv).1 y)
    convert H using 1 <;> dsimp [F,F',K,K',id] <;> ring
  obtain ⟨_,H⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=F') (x₀:=s)
    (bound:=fun y=>(c*C*M+C*M1)*D y) hδ (Eventually.of_forall fun v=>(hFm v).aestronglyMeasurable)
    hI ((hF'm s).aestronglyMeasurable) hB (hD.const_mul _) hDiff
  have he : (fun v=>heatR (c*v) (g v) x)=ᶠ[𝓝 s](fun v=>∫ y,F v y) := by
    filter_upwards [Ioi_mem_nhds hs] with v hv
    have hvp:0<v:=hv
    rw [heatR,if_neg (ne_of_gt (by positivity : 0<c*v))]
  apply (H.congr_of_eventuallyEq he).congr_deriv
  have hI1 : Integrable (fun y=>K' s y*g s y) := by
    apply (hD.const_mul (M*C)).mono' (((hK' s).mul (hgm s)).aestronglyMeasurable)
    filter_upwards with y
    change ‖K' s y*g s y‖≤M*C*D y
    rw [Real.norm_eq_abs,abs_mul,mul_comm,mul_assoc]
    exact mul_le_mul (hgb s (Metric.mem_ball_self hr) y) (hDb s (Metric.mem_ball_self hδ) y).2 (abs_nonneg _) hM
  have hI2 : Integrable (fun y=>K s y*gT s y) :=
    heatR_bounded_integrable _ (by positivity) (hgTm s) M1 hM1 (hgTb s (Metric.mem_ball_self hr)) x
  have hI1c : Integrable (fun y=>c*K' s y*g s y) := by
    convert hI1.const_mul c using 1
    funext y; ring
  unfold F'
  rw [integral_add hI1c hI2]
  have he' : (fun y=>c*K' s y*g s y)=(fun y=>c*(K' s y*g s y)):=by funext y; ring
  rw [he',integral_const_mul]
  unfold heatR_Dt heatR
  rw [if_neg (ne_of_gt (by positivity : 0<c*s))]

end
end R245
