import R245.ActualBoundedCore
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

lemma coordLine_composition {d:ℕ} (x:HeatSpace d) (i:Fin d) (h k:ℝ) :
    coordLine (coordLine x i h) i k=coordLine x i (h+k) := by
  ext j
  unfold coordLine
  by_cases hj:j=i <;> simp [hj] <;> ring

lemma coordDeriv_recenter {d:ℕ} {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g g1:HeatSpace d→E} (i:Fin d)
    (hderiv:∀ x,HasDerivAt (fun h=>g (coordLine x i h)) (g1 x) 0)
    (x:HeatSpace d) (h:ℝ) :
    HasDerivAt (fun h=>g (coordLine x i h)) (g1 (coordLine x i h)) h := by
  have hA : HasDerivAt (fun k=>k-h) 1 h := (hasDerivAt_id h).sub_const h
  have H0 : HasDerivAt (fun k=>g (coordLine (coordLine x i h) i k)) (g1 (coordLine x i h)) (h-h) := by simpa using hderiv (coordLine x i h)
  have H := H0.scomp (h:=fun k:ℝ=>k-h) h hA
  have H' : HasDerivAt (fun k=>g (coordLine (coordLine x i h) i (k-h))) (g1 (coordLine x i h)) h := by
    convert H using 1 <;> simp
  convert H' using 1
  funext k
  rw [coordLine_composition,show h+(k-h)=k by ring]

def heatG {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ := ‖heatP t f x‖^2
def heatG1 {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  2*⟪heatP t f x,heatGrad t f i x⟫_ℝ
def heatG2 {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  2*(‖heatGrad t f i x‖^2+⟪heatP t f x,heatD2 t f i x⟫_ℝ)
def heatGT {d:ℕ} (t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  2*⟪heatP t f x,heatDt t f x⟫_ℝ

lemma heatG1_deriv {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f)
    (i:Fin d) (x:HeatSpace d) (h:ℝ) :
    HasDerivAt (fun h=>heatG t f (coordLine x i h)) (heatG1 t f i (coordLine x i h)) h := by
  exact (coordDeriv_recenter i (fun x=>heatP_actual_coord_deriv t ht hf x i) x h).norm_sq

lemma heatG2_deriv {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f)
    (i:Fin d) (x:HeatSpace d) (h:ℝ) :
    HasDerivAt (fun h=>heatG1 t f i (coordLine x i h)) (heatG2 t f i (coordLine x i h)) h := by
  have h1:=coordDeriv_recenter i (fun x=>heatP_actual_coord_deriv t ht hf x i) x h
  have h2:=coordDeriv_recenter i (fun x=>heatGrad_second_deriv t ht hf x i) x h
  have H := (h1.inner ℝ h2).const_mul 2
  convert H using 1
  unfold heatG2
  rw [real_inner_self_eq_norm_sq,add_comm]

lemma heatG_time_deriv {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ} (hf:Integrable f)
    (x:HeatSpace d) :
    HasDerivAt (fun t=>heatG t f x) (heatGT t f x) t :=
  (heatP_time_deriv t ht hf x).norm_sq

theorem heatG_energy_density {d:ℕ} (t:ℝ) (ht:0<t) {f:HeatSpace d→ℂ}
    (hf:Integrable f) (x:HeatSpace d) :
    (∑ i,heatG2 t f i x)-heatGT t f x=2*heatGradSq t f x := by
  unfold heatG2 heatGT heatGradSq
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← inner_sum,← heatDt_eq_laplacian t ht hf x]
  ring

lemma heatD2_joint_measurable {d:ℕ} (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatD2 tx.1 f i tx.2) := by
  let K : (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>heatD2K z.1.1 i z.1.2 z.2
  have hK : Measurable K := by dsimp [K]; unfold heatD2K heatKernel heat1; fun_prop
  have hm : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(K z:ℂ)*f z.2) :=
    (Complex.continuous_ofReal.measurable.comp hK).mul (hf.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma heatDt_joint_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatDt tx.1 f tx.2) := by
  let K : (ℝ×HeatSpace d)×HeatSpace d→ℝ := fun z=>heatDtK z.1.1 z.1.2 z.2
  have hK : Measurable K := by dsimp [K]; unfold heatDtK heatKernel heat1 radiusSq; fun_prop
  have hm : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(K z:ℂ)*f z.2) :=
    (Complex.continuous_ofReal.measurable.comp hK).mul (hf.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

lemma heatG_joint_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatG tx.1 f tx.2) :=
  (heatP_joint_measurable hf).norm.pow_const 2
lemma heatG1_joint_measurable {d:ℕ} (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatG1 tx.1 f i tx.2) := by
  unfold heatG1
  exact measurable_const.mul ((continuous_inner (𝕜:=ℝ) (E:=ℂ)).measurable.comp
    ((heatP_joint_measurable hf).prodMk (heatGrad_joint_measurable i hf)))
lemma heatG2_joint_measurable {d:ℕ} (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatG2 tx.1 f i tx.2) := by
  unfold heatG2
  exact measurable_const.mul (((heatGrad_joint_measurable i hf).norm.pow_const 2).add
    ((continuous_inner (𝕜:=ℝ) (E:=ℂ)).measurable.comp ((heatP_joint_measurable hf).prodMk (heatD2_joint_measurable i hf))))
lemma heatGT_joint_measurable {d:ℕ} {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (fun tx:ℝ×HeatSpace d=>heatGT tx.1 f tx.2) := by
  unfold heatGT
  exact measurable_const.mul ((continuous_inner (𝕜:=ℝ) (E:=ℂ)).measurable.comp
    ((heatP_joint_measurable hf).prodMk (heatDt_joint_measurable hf)))

lemma measurable_time_section {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (F:ℝ×X→Y) (hF:Measurable F) (t:ℝ) : Measurable (fun x=>F (t,x)) := hF.comp measurable_prodMk_left

lemma heatG_measurable {d:ℕ} (t:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (heatG t f) := by
  exact measurable_time_section (fun tx:ℝ×HeatSpace d=>heatG tx.1 f tx.2) (heatG_joint_measurable hf) t
lemma heatG1_measurable {d:ℕ} (t:ℝ) (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (heatG1 t f i) := by
  exact measurable_time_section (fun tx:ℝ×HeatSpace d=>heatG1 tx.1 f i tx.2) (heatG1_joint_measurable i hf) t
lemma heatG2_measurable {d:ℕ} (t:ℝ) (i:Fin d) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (heatG2 t f i) := by
  exact measurable_time_section (fun tx:ℝ×HeatSpace d=>heatG2 tx.1 f i tx.2) (heatG2_joint_measurable i hf) t
lemma heatGT_measurable {d:ℕ} (t:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (heatGT t f) := by
  exact measurable_time_section (fun tx:ℝ×HeatSpace d=>heatGT tx.1 f tx.2) (heatGT_joint_measurable hf) t

lemma heatGradSq_measurable {d:ℕ} (t:ℝ) {f:HeatSpace d→ℂ} (hf:Measurable f) :
    Measurable (heatGradSq t f) := by
  exact measurable_time_section (fun tx:ℝ×HeatSpace d=>heatGradSq tx.1 f tx.2) (heatGradSq_joint_measurable hf) t

/-- Uniform positive-time bounds for the true complex heat convolution
and the three types of derivatives, from the explicit Gaussian envelope. -/
theorem heat_complex_bounded_all {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) :
    ∃ B:ℝ,0<B∧∀ t∈Icc a b,∀ x:HeatSpace d,
      ‖heatP t f x‖≤B ∧ ‖heatDt t f x‖≤B ∧
      ∀ i:Fin d,‖heatGrad t f i x‖≤B∧‖heatD2 t f i x‖≤B := by
  have hb:=ha.trans_le hab
  obtain ⟨C,hC,hbound⟩:=heatKernel_all_envelopes (d:=d) ha hab
  let D:=C*heatPref d (2*b)
  let B:=1+D*(∫ y,‖f y‖)
  have hD : 0<D:=by dsimp [D]; exact mul_pos hC (heatPref_pos d (by positivity :0<2*b))
  have hL:0≤∫ y,‖f y‖:=integral_nonneg fun _=>norm_nonneg _
  have hB : 0<B:=by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro t ht x
  have htp:=ha.trans_le ht.1
  have hc (y:HeatSpace d) : C*heatKernel d (2*b) x y≤D :=
    mul_le_mul_of_nonneg_left (heatKernel_upper _ (by positivity) _ _) hC.le
  have hgen (K:HeatSpace d→ℝ) (hK:Measurable K) (hKb:∀ y,|K y|≤D) :
      ‖∫ y,(K y:ℂ)*f y‖≤B := by
    have hI : Integrable (fun y=>(K y:ℂ)*f y) := by
      apply (hf.norm.const_mul D).mono' ((Complex.continuous_ofReal.measurable.comp hK).aestronglyMeasurable.mul hf.aestronglyMeasurable)
      filter_upwards with y
      change ‖(K y:ℂ)*f y‖≤D*‖f y‖
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hKb y) (norm_nonneg _)
    calc
      _ ≤ ∫ y,‖(K y:ℂ)*f y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y,D*‖f y‖ := by
        apply integral_mono hI.norm (hf.norm.const_mul D)
        intro y
        change ‖(K y:ℂ)*f y‖≤D*‖f y‖
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hKb y) (norm_nonneg _)
      _ = D*(∫ y,‖f y‖) := integral_const_mul _ _
      _ ≤ B := by dsimp [B]; linarith
  refine ⟨?_,?_,?_⟩
  · unfold heatP
    rw [if_neg (ne_of_gt htp)]
    apply hgen
    · unfold heatKernel heat1; fun_prop
    · intro y
      rw [abs_of_nonneg (heatKernel_nonneg _ _ _)]
      exact ((hbound t ht x y).1).trans (hc y)
  · unfold heatDt
    apply hgen
    · unfold heatDtK heatKernel heat1 radiusSq; fun_prop
    · intro y; exact (hbound t ht x y).2.1.trans (hc y)
  · intro i
    constructor
    · change ‖∫ y,(heatDK t i x y:ℂ)*f y‖≤B
      apply hgen
      · unfold heatDK heatKernel heat1; fun_prop
      · intro y; exact ((hbound t ht x y).2.2 i).1.trans (hc y)
    · unfold heatD2
      apply hgen
      · unfold heatD2K heatKernel heat1; fun_prop
      · intro y; exact ((hbound t ht x y).2.2 i).2.trans (hc y)

/-- All observables of squared heat evolution have a common actual
finite bound on each compact positive time interval. -/
theorem heatG_bounded_all {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {f:HeatSpace d→ℂ} (hf:Integrable f) :
    ∃ M:ℝ,0<M∧∀ t∈Icc a b,∀ x:HeatSpace d,
      |heatG t f x|≤M∧|heatGT t f x|≤M∧
      ∀ i:Fin d,|heatG1 t f i x|≤M∧|heatG2 t f i x|≤M := by
  obtain ⟨B,hB,h⟩:=heat_complex_bounded_all ha hab hf
  refine ⟨4*B^2,by positivity,?_⟩
  intro t ht x
  obtain ⟨hP,hT,hI⟩:=h t ht x
  have hnorm (u v:ℂ) (hu:‖u‖≤B) (hv:‖v‖≤B) : |⟪u,v⟫_ℝ|≤B^2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (by simpa only [pow_two] using mul_le_mul hu hv (norm_nonneg _) hB.le)
  have hG : ‖heatP t f x‖^2≤B^2:=pow_le_pow_left₀ (norm_nonneg _) hP _
  refine ⟨?_,?_,?_⟩
  · unfold heatG
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · unfold heatGT
    rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
    nlinarith [hnorm _ _ hP hT]
  · intro i
    obtain ⟨h1,h2⟩:=hI i
    constructor
    · unfold heatG1
      rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      nlinarith [hnorm _ _ hP h1]
    · unfold heatG2
      rw [abs_mul,abs_of_pos (by norm_num : 0<(2:ℝ))]
      have hsq:=pow_le_pow_left₀ (norm_nonneg (heatGrad t f i x)) h1 2
      have htri:=abs_add_le (‖heatGrad t f i x‖^2) ⟪heatP t f x,heatD2 t f i x⟫_ℝ
      rw [abs_of_nonneg (show 0≤‖heatGrad t f i x‖^2 from sq_nonneg _)] at htri
      nlinarith [hnorm _ _ hP h2]

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

lemma heatR_linear3 {d:ℕ} (t a b c:ℝ) (ht:0≤t)
    {g h k:HeatSpace d→ℝ} (hg:Measurable g) (hh:Measurable h) (hk:Measurable k)
    (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (hhb:∀ y,|h y|≤M) (hkb:∀ y,|k y|≤M)
    (x:HeatSpace d) :
    heatR t (fun y=>a*g y+b*h y+c*k y) x=
      a*heatR t g x+b*heatR t h x+c*heatR t k x := by
  by_cases hz:t=0
  · simp [heatR,hz]
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  have hI (u:HeatSpace d→ℝ) (hu:Measurable u) (hub:∀ y,|u y|≤M) (c':ℝ) :
      Integrable (fun y=>c'*(heatKernel d t x y*u y)) :=
    (heatR_bounded_integrable t htp hu M hM hub x).const_mul _
  unfold heatR
  simp only [if_neg hz]
  have he (y:HeatSpace d) : heatKernel d t x y*(a*g y+b*h y+c*k y)=
      a*(heatKernel d t x y*g y)+b*(heatKernel d t x y*h y)+c*(heatKernel d t x y*k y) := by ring
  simp_rw [he]
  let A : HeatSpace d→ℝ := fun y=>a*(heatKernel d t x y*g y)
  let B : HeatSpace d→ℝ := fun y=>b*(heatKernel d t x y*h y)
  let C : HeatSpace d→ℝ := fun y=>c*(heatKernel d t x y*k y)
  change (∫ y,A y+B y+C y)=_
  calc
    _ = (∫ y,(A+B) y+C y) := rfl
    _ = (∫ y,(A+B) y)+(∫ y,C y) := integral_add ((hI g hg hgb a).add (hI h hh hhb b)) (hI k hk hkb c)
    _ = (∫ y,A y)+(∫ y,B y)+(∫ y,C y) := by rw [show (∫ y,(A+B) y)=(∫ y,A y+B y) from rfl,integral_add (hI g hg hgb a) (hI h hh hhb b)]
    _ = _ := by dsimp [A,B,C]; rw [integral_const_mul,integral_const_mul,integral_const_mul]

lemma heatR_finsetSum {d:ℕ} {ι:Type*} (t:ℝ) (ht:0≤t) (s:Finset ι) (g:ι→HeatSpace d→ℝ)
    (hg:∀ i∈s,Measurable (g i)) (M:ℝ) (hM:0≤M) (hgb:∀ i∈s,∀ y,|g i y|≤M)
    (x:HeatSpace d) : heatR t (fun y=>∑ i∈s,g i y) x=∑ i∈s,heatR t (g i) x := by
  by_cases hz:t=0
  · simp [heatR,hz]
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  unfold heatR
  simp only [if_neg hz,Finset.mul_sum]
  exact integral_finset_sum _ (fun i hi=>heatR_bounded_integrable t htp (hg i hi) M hM (hgb i hi) x)

lemma heatR_nonneg {d:ℕ} (t:ℝ) (g:HeatSpace d→ℝ) (hg:∀ y,0≤g y) (x:HeatSpace d) :
    0≤heatR t g x := by
  by_cases ht:t=0
  · simp [heatR,ht,hg]
  unfold heatR; rw [if_neg ht]
  exact integral_nonneg fun y=>mul_nonneg (heatKernel_nonneg _ _ _) (hg y)

lemma heatR_to_heatPos {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ} (hg:Measurable g)
    (hgn:∀ y,0≤g y) (M:ℝ) (hM:0≤M) (hgb:∀ y,|g y|≤M) (x:HeatSpace d) :
    ENNReal.ofReal (heatR t g x)=heatPos t (fun y=>ENNReal.ofReal (g y)) x := by
  by_cases hz:t=0
  · simp [heatR,heatPos,hz]
  have hp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  unfold heatR heatPos
  rw [if_neg hz,if_neg hz,ofReal_integral_eq_lintegral_ofReal
    (heatR_bounded_integrable t hp hg M hM hgb x)
    (Eventually.of_forall fun y=>mul_nonneg (heatKernel_nonneg _ _ _) (hgn y))]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (heatKernel_nonneg _ _ _)]

/-- Cauchy--Schwarz for actual heat averages of bounded Hilbert-valued
data, using the nonnegative quadratic test and its discriminant. -/
theorem heatR_inner_CS {d:ℕ} (t:ℝ) (ht:0≤t) {u v:HeatSpace d→ℂ}
    (hu:Measurable u) (hv:Measurable v) (B:ℝ) (hB:0≤B)
    (hub:∀ y,‖u y‖≤B) (hvb:∀ y,‖v y‖≤B) (x:HeatSpace d) :
    (heatR t (fun y=>⟪u y,v y⟫_ℝ) x)^2 ≤
      heatR t (fun y=>‖u y‖^2) x*heatR t (fun y=>‖v y‖^2) x := by
  let A:=heatR t (fun y=>‖u y‖^2) x
  let D:=heatR t (fun y=>‖v y‖^2) x
  let C:=heatR t (fun y=>⟪u y,v y⟫_ℝ) x
  change C^2≤A*D
  have hmu:Measurable (fun y=>‖u y‖^2):=hu.norm.pow_const 2
  have hmv:Measurable (fun y=>‖v y‖^2):=hv.norm.pow_const 2
  have hmi:Measurable (fun y=>⟪u y,v y⟫_ℝ):=(continuous_inner (𝕜:=ℝ) (E:=ℂ)).measurable.comp (hu.prodMk hv)
  have hb1 (y:HeatSpace d) : |‖u y‖^2|≤B^2:=by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hub y) _
  have hb2 (y:HeatSpace d) : |‖v y‖^2|≤B^2:=by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hvb y) _
  have hb3 (y:HeatSpace d) : |⟪u y,v y⟫_ℝ|≤B^2:=by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (by simpa [pow_two] using mul_le_mul (hub y) (hvb y) (norm_nonneg _) hB)
  have hquad (r:ℝ) : 0≤A*(r*r)+(2*C)*r+D := by
    have he (y:HeatSpace d) : ‖r • u y+v y‖^2=r^2*‖u y‖^2+2*r*⟪u y,v y⟫_ℝ+1*‖v y‖^2 := by
      rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left]
      ring
    have H:=heatR_nonneg t (fun y=>‖r • u y+v y‖^2) (fun _=>sq_nonneg _) x
    simp_rw [he,heatR_linear3 t _ _ _ ht hmu hmi hmv (B^2) (sq_nonneg _) hb1 hb3 hb2 x] at H
    change 0≤r^2*A+(2*r)*C+1*D at H
    nlinarith
  have hdisc:=discrim_le_zero hquad
  unfold discrim at hdisc
  nlinarith

def heatF {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  heatR (lam*t) (heatG t f) x
def heatF1 {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  heatR (lam*t) (heatG1 t f i) x
def heatF2 {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (i:Fin d) (x:HeatSpace d) : ℝ :=
  heatR (lam*t) (heatG2 t f i) x
def heatFT {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  lam*(∑ i,heatF2 lam t f i x)+heatR (lam*t) (heatGT t f) x
def heatQReal {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) : ℝ :=
  heatR (lam*t) (heatGradSq t f) x

lemma heatF_nonneg {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) :
    0≤heatF lam t f x := heatR_nonneg _ _ (fun _=>sq_nonneg _) _
lemma heatQReal_nonneg {d:ℕ} (lam t:ℝ) (f:HeatSpace d→ℂ) (x:HeatSpace d) :
    0≤heatQReal lam t f x := heatR_nonneg _ _ (fun _=>heatGradSq_nonneg _ _ _) _

lemma heatF1_actual_deriv {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatF lam t f (coordLine x i h)) (heatF1 lam t f i x) 0 := by
  by_cases hz:lam=0
  · subst lam; simpa [heatF,heatF1,heatR,coordLine_zero] using heatG1_deriv t ht hf i x 0
  have hla':0<lam:=lt_of_le_of_ne hla (Ne.symm hz)
  obtain ⟨M,hM,hb⟩:=heatG_bounded_all ht (le_rfl : t≤t) hf
  exact heatR_coord_shift_deriv _ (by positivity) (heatG_measurable t hfm) (heatG1_measurable t i hfm)
    M M hM.le hM.le (fun y=>(hb t ⟨le_rfl,le_rfl⟩ y).1) (fun y=>((hb t ⟨le_rfl,le_rfl⟩ y).2.2 i).1)
    x i (fun y h=>heatG1_deriv t ht hf i y h)

lemma heatF2_actual_deriv {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) (i:Fin d) :
    HasDerivAt (fun h=>heatF1 lam t f i (coordLine x i h)) (heatF2 lam t f i x) 0 := by
  by_cases hz:lam=0
  · subst lam; simpa [heatF1,heatF2,heatR,coordLine_zero] using heatG2_deriv t ht hf i x 0
  have hla':0<lam:=lt_of_le_of_ne hla (Ne.symm hz)
  obtain ⟨M,hM,hb⟩:=heatG_bounded_all ht (le_rfl : t≤t) hf
  exact heatR_coord_shift_deriv _ (by positivity) (heatG1_measurable t i hfm) (heatG2_measurable t i hfm)
    M M hM.le hM.le (fun y=>((hb t ⟨le_rfl,le_rfl⟩ y).2.2 i).1) (fun y=>((hb t ⟨le_rfl,le_rfl⟩ y).2.2 i).2)
    x i (fun y h=>heatG2_deriv t ht hf i y h)

lemma heatFT_actual_deriv {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    HasDerivAt (fun t=>heatF lam t f x) (heatFT lam t f x) t := by
  by_cases hz:lam=0
  · subst lam; simpa [heatF,heatFT,heatR] using heatG_time_deriv t ht hf x
  have hla':0<lam:=lt_of_le_of_ne hla (Ne.symm hz)
  obtain ⟨M,hM,hb⟩:=heatG_bounded_all (by positivity : 0<t/2) (by linarith : t/2≤3*t/2) hf
  have hball (v:ℝ) (hv:v∈Metric.ball t (t/2)) : v∈Icc (t/2) (3*t/2) := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hv
    exact ⟨by linarith [hv.1],by linarith [hv.2]⟩
  have H := evolving_heatR_deriv lam t hla' ht
    (g:=fun v=>heatG v f) (gT:=fun v=>heatGT v f)
    (fun v=>heatG_measurable v hfm) (fun v=>heatGT_measurable v hfm)
    (t/2) M M (by positivity) hM.le hM.le
    (fun v hv y=>(hb v (hball v hv) y).1)
    (fun v hv y=>(hb v (hball v hv) y).2.1)
    (fun v hv y=>heatG_time_deriv v (lt_of_lt_of_le (by positivity) (hball v hv).1) hf y) x
  have hBt (y:HeatSpace d) := hb t (by constructor <;> linarith : t∈Icc (t/2) (3*t/2)) y
  have hcomm:=heatR_time_commute (lam*t) (by positivity) (heatG_measurable t hfm)
    (fun i=>heatG1_measurable t i hfm) (fun i=>heatG2_measurable t i hfm)
    M M M hM.le hM.le hM.le (fun y=>(hBt y).1) (fun i y=>((hBt y).2.2 i).1)
    (fun i y=>((hBt y).2.2 i).2) x
    (fun i y h=>heatG1_deriv t ht hf i y h)
    (fun i y h=>heatG2_deriv t ht hf i y h)
  rw [hcomm,heatR_finsetSum (lam*t) (by positivity) Finset.univ _
    (fun i _=>heatG2_measurable t i hfm) M hM.le (fun i _ y=>((hBt y).2.2 i).2) x] at H
  exact H

/-- Actual manuscript Eq. (4), first identity. -/
theorem heatF_subcaloric_identity {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    (1+lam)*(∑ i,heatF2 lam t f i x)-heatFT lam t f x=2*heatQReal lam t f x := by
  obtain ⟨M,hM,hb⟩:=heatG_bounded_all ht (le_rfl:t≤t) hf
  let N:=((d:ℝ)+1)*M
  have hN:0≤N:=by dsimp [N]; positivity
  have hMle:M≤N:=by dsimp [N]; nlinarith [Nat.cast_nonneg (α:=ℝ) d]
  have hsumB (y:HeatSpace d) : |∑ i,heatG2 t f i y|≤N := by
    calc
      _ ≤ ∑ i,|heatG2 t f i y|:=Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i:Fin d,M:=Finset.sum_le_sum fun i _=>((hb t ⟨le_rfl,le_rfl⟩ y).2.2 i).2
      _ ≤ _ := by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul,N]; nlinarith
  have hTm : Measurable (fun y=>∑ i:Fin d,heatG2 t f i y):=
    Finset.measurable_sum _ fun i _=>heatG2_measurable t i hfm
  have hR := heatR_linear3 (lam*t) 1 (-1) 0 (mul_nonneg hla ht.le) (k:=fun _=>0)
    hTm (heatGT_measurable t hfm) measurable_const N hN hsumB
    (fun y=>(hb t ⟨le_rfl,le_rfl⟩ y).2.1.trans hMle) (fun _=>by simpa only [abs_zero] using hN) x
  have he (y:HeatSpace d) : 1*(∑ i,heatG2 t f i y)+(-1)*heatGT t f y+0*(0:ℝ)=2*heatGradSq t f y := by
    rw [one_mul,neg_one_mul,zero_mul,add_zero,← sub_eq_add_neg,heatG_energy_density t ht hf y]
  simp_rw [he] at hR
  -- linear scalar factor 2, use directly on integrable heat gradient square.
  have hQ : heatR (lam*t) (fun y=>2*heatGradSq t f y) x=2*heatQReal lam t f x := by
    by_cases hz:lam*t=0
    · simp [heatR,heatQReal,hz]
    · unfold heatQReal heatR
      simp only [if_neg hz]
      simp_rw [show ∀ y:HeatSpace d,heatKernel d (lam*t) x y*(2*heatGradSq t f y)=2*(heatKernel d (lam*t) x y*heatGradSq t f y) by intro y;ring]
      rw [integral_const_mul]
  rw [hQ,heatR_finsetSum _ (mul_nonneg hla ht.le) Finset.univ _
    (fun i _=>heatG2_measurable t i hfm) M hM.le (fun i _ y=>((hb t ⟨le_rfl,le_rfl⟩ y).2.2 i).2) x] at hR
  unfold heatFT heatF2
  simp only [one_mul,neg_one_mul,zero_mul,add_zero] at hR
  linarith

end
end R245
namespace R245
open MeasureTheory Set Filter Finset Complex ProbabilityTheory
open scoped ENNReal NNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

lemma heatR_const_mul {d:ℕ} (t c:ℝ) (g:HeatSpace d→ℝ) (x:HeatSpace d) :
    heatR t (fun y=>c*g y) x=c*heatR t g x := by
  by_cases ht:t=0
  · simp [heatR,ht]
  unfold heatR
  simp only [if_neg ht]
  simp_rw [show ∀ y:HeatSpace d,heatKernel d t x y*(c*g y)=c*(heatKernel d t x y*g y) by intro y;ring]
  exact integral_const_mul _ _

/-- Actual manuscript Eq. (4), second inequality. -/
theorem heatF_grad_bound {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    (∑ i,(heatF1 lam t f i x)^2)≤4*heatF lam t f x*heatQReal lam t f x := by
  obtain ⟨B,hB,hbounded⟩:=heat_complex_bounded_all ht (le_rfl:t≤t) hf
  have hP (y:HeatSpace d) : ‖heatP t f y‖≤B:=(hbounded t ⟨le_rfl,le_rfl⟩ y).1
  have hD (i:Fin d) (y:HeatSpace d) : ‖heatGrad t f i y‖≤B:=((hbounded t ⟨le_rfl,le_rfl⟩ y).2.2 i).1
  have hmP : Measurable (heatP t f) := measurable_time_section (fun tx:ℝ×HeatSpace d=>heatP tx.1 f tx.2) (heatP_joint_measurable hfm) t
  have hmD (i:Fin d) : Measurable (heatGrad t f i) := measurable_time_section
    (fun tx:ℝ×HeatSpace d=>heatGrad tx.1 f i tx.2) (heatGrad_joint_measurable i hfm) t
  have hcoord (i:Fin d) : (heatF1 lam t f i x)^2≤4*heatF lam t f x*heatR (lam*t) (fun y=>‖heatGrad t f i y‖^2) x := by
    unfold heatF1 heatF heatG1 heatG
    rw [heatR_const_mul,mul_pow]
    have h:=heatR_inner_CS (lam*t) (mul_nonneg hla ht.le) hmP (hmD i) B hB.le hP (hD i) x
    nlinarith
  calc
    _ ≤ ∑ i,4*heatF lam t f x*heatR (lam*t) (fun y=>‖heatGrad t f i y‖^2) x :=
      Finset.sum_le_sum fun i _=>hcoord i
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold heatQReal heatGradSq
      rw [heatR_finsetSum _ (mul_nonneg hla ht.le) Finset.univ _ (fun i _=>(hmD i).norm.pow_const 2) (B^2)
        (sq_nonneg _) (fun i _ y=>by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hD i y) _)]

/-- The real Q in the classical differential proof is exactly the
actual nonnegative Gaussian-averaged integrand in the theorem. -/
theorem heatQReal_eq_actualQ {d:ℕ} (lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d) :
    ENNReal.ofReal (heatQReal lam t f x)=actualQ lam t f x := by
  obtain ⟨B,hB,hbounded⟩:=heat_complex_bounded_all ht (le_rfl:t≤t) hf
  have hD (i:Fin d) (y:HeatSpace d) : ‖heatGrad t f i y‖≤B:=((hbounded t ⟨le_rfl,le_rfl⟩ y).2.2 i).1
  have hM (y:HeatSpace d) : |heatGradSq t f y|≤(d:ℝ)*B^2 := by
    rw [abs_of_nonneg (heatGradSq_nonneg t f y)]
    unfold heatGradSq
    calc
      _ ≤ ∑ i:Fin d,B^2 := Finset.sum_le_sum fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hD i y) _
      _ = _ := by simp [Finset.sum_const,Fintype.card_fin,nsmul_eq_mul]
  exact heatR_to_heatPos _ (mul_nonneg hla ht.le) (heatGradSq_measurable t hfm)
    (heatGradSq_nonneg t f) ((d:ℝ)*B^2) (by positivity) hM x

end
end R245
#print axioms R245.heatF_subcaloric_identity
#print axioms R245.heatF_grad_bound
#print axioms R245.heatQReal_eq_actualQ
