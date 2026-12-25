import R411.DistributionInterpolation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3200000

def actualSplitHigh {n : ℕ} (f : DInput n) (b : ℝ) : DInput n :=
  {x|b<‖f x‖}.indicator f

def actualSplitLow {n : ℕ} (f : DInput n) (b : ℝ) : DInput n :=
  {x|‖f x‖≤b}.indicator f

lemma actualSplitHigh_measurable {n : ℕ} {f : DInput n} (hf : Measurable f) (b : ℝ) :
    Measurable (actualSplitHigh f b) := hf.indicator (measurableSet_lt measurable_const hf.norm)

lemma actualSplitLow_measurable {n : ℕ} {f : DInput n} (hf : Measurable f) (b : ℝ) :
    Measurable (actualSplitLow f b) := hf.indicator (measurableSet_le hf.norm measurable_const)

lemma actualSplit_add {n : ℕ} (f : DInput n) (b : ℝ) :
    actualSplitHigh f b + actualSplitLow f b=f := by
  funext x
  by_cases hx : b<‖f x‖ <;> simp [actualSplitHigh,actualSplitLow,Set.indicator,hx,not_lt.mp,not_le_of_gt]

lemma actualSplitHigh_L1 {n : ℕ} (f : DInput n) (b : ℝ) :
    actualInputLp 1 (actualSplitHigh f b)=∫⁻ x,if b<‖f x‖ then ENNReal.ofReal ‖f x‖ else 0 := by
  unfold actualInputLp actualOutputLp
  norm_num
  apply lintegral_congr
  intro x
  by_cases hx : b<‖f x‖ <;> simp [actualSplitHigh,Set.indicator,hx,ofReal_norm]

lemma actualSplitLow_L2_sq {n : ℕ} (f : DInput n) (b : ℝ) :
    (actualInputLp 2 (actualSplitLow f b))^2=
      ∫⁻ x,if ‖f x‖≤b then ENNReal.ofReal (‖f x‖^2) else 0 := by
  unfold actualInputLp actualOutputLp
  rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num
  apply lintegral_congr
  intro x
  by_cases hx : ‖f x‖≤b <;> simp [actualSplitLow,Set.indicator,hx,ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm]

lemma actualInputLp_moment {n : ℕ} (f : DInput n) {p : ℝ} (hp : 0≤p) :
    actualInputLp p f=(∫⁻ x,ENNReal.ofReal (‖f x‖^p))^(1/p) := by
  unfold actualInputLp actualOutputLp
  simp_rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp]

lemma actualSplitHigh_L1_finite {n : ℕ} (f : DInput n) {p b : ℝ}
    (hp : 1<p) (hb : 0<b) (hfl : actualInputLp p f<⊤) : actualInputLp 1 (actualSplitHigh f b)<⊤ := by
  have hP : 0<p := by linarith
  rw [actualInputLp_moment f hP.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hfl
  rw [actualSplitHigh_L1]
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (b^(1-p))*ENNReal.ofReal (‖f x‖^p)) ?_).trans_lt ?_
  · intro x
    dsimp only
    split_ifs with hx
    · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
      apply ENNReal.ofReal_le_ofReal
      have hx' : 0<‖f x‖ := hb.trans hx
      have H : ‖f x‖^(1-p)≤b^(1-p) :=
        Real.rpow_le_rpow_of_exponent_nonpos hb hx.le (by linarith)
      calc
        ‖f x‖=‖f x‖^(1-p)*‖f x‖^p := by rw [← Real.rpow_add hx',show 1-p+p=1 by ring,Real.rpow_one]
        _≤_ := mul_le_mul_of_nonneg_right H (by positivity)
    · exact zero_le _
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfl

lemma actualSplitLow_L2_finite {n : ℕ} (f : DInput n) {p b : ℝ}
    (hp : 0<p) (hp2 : p<2) (hb : 0<b) (hfl : actualInputLp p f<⊤) : actualInputLp 2 (actualSplitLow f b)<⊤ := by
  have hP : 0<p := hp
  rw [actualInputLp_moment f hp.le,ENNReal.rpow_lt_top_iff_of_pos (by positivity)] at hfl
  have H : (actualInputLp 2 (actualSplitLow f b))^2<⊤ := by
    rw [actualSplitLow_L2_sq]
    refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (b^(2-p))*ENNReal.ofReal (‖f x‖^p)) ?_).trans_lt ?_
    · intro x
      dsimp only
      split_ifs with hx
      · rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
        apply ENNReal.ofReal_le_ofReal
        rcases (norm_nonneg (f x)).eq_or_lt with h0|h0
        · rw [← h0,Real.zero_rpow hp.ne']
          simp
        · calc
            ‖f x‖^2=‖f x‖^(2-p)*‖f x‖^p := by
              rw [← Real.rpow_add h0,show 2-p+p=2 by ring,Real.rpow_two]
            _≤_ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx (by linarith)) (by positivity)
      · exact zero_le _
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfl
  rw [← ENNReal.rpow_natCast] at H
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : 0<((2:ℕ):ℝ))).mp H

/-- Chebyshev directly for the all-radius/enorm output, without changing
infinite values into real zeros. -/
lemma actualOutputLp_two_level_bound {n : ℕ} (g : DVec n→ℝ≥0∞) (hg : AEMeasurable g volume)
    {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤(actualOutputLp 2 g)^2/ENNReal.ofReal (t^2) := by
  have H := meas_ge_le_lintegral_div (hg.pow_const (2:ℕ))
    (ε:=ENNReal.ofReal (t^2)) (by positivity) ENNReal.ofReal_ne_top
  refine (measure_mono (show {x|ENNReal.ofReal t<g x}⊆{x|ENNReal.ofReal (t^2)≤g x^2} from ?_)).trans ?_
  · intro x hx
    rw [ENNReal.ofReal_pow ht.le]
    change ENNReal.ofReal t<g x at hx
    exact pow_le_pow_left' hx.le 2
  · unfold actualOutputLp
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
    norm_num
    simpa only [ENNReal.rpow_natCast] using H

lemma actualOutputLp_two_level_from_norm {n : ℕ} (g : DVec n→ℝ≥0∞) (hg : AEMeasurable g volume)
    {t B : ℝ} (ht : 0<t) (hB : 0≤B) (I : ℝ≥0∞)
    (h : actualOutputLp 2 g≤ENNReal.ofReal B*I) :
    volume {x|ENNReal.ofReal (t/2)<g x}≤ENNReal.ofReal ((2*B)^2/t^2)*I^2 := by
  refine (actualOutputLp_two_level_bound g hg (show 0<t/2 by positivity)).trans ?_
  have h' := pow_le_pow_left' h 2
  refine (ENNReal.div_le_div_right h' _).trans_eq ?_
  rw [mul_pow,← ENNReal.ofReal_pow hB]
  calc
    _ = (ENNReal.ofReal (B^2)/ENNReal.ofReal ((t/2)^2))*I^2 := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 2; ring

lemma actualWeakL1_level_from_norm {n : ℕ} (g : DVec n→ℝ≥0∞) {t A : ℝ} (ht : 0<t)
    (I : ℝ≥0∞) (hA : 0≤A) (h : actualWeakL1 g≤ENNReal.ofReal A*I) :
    volume {x|ENNReal.ofReal (t/2)<g x}≤ENNReal.ofReal (2*A/t)*I := by
  have H := (le_iSup (fun a : {a : ℝ//0<a}=>ENNReal.ofReal a.val*volume {x|ENNReal.ofReal a.val<g x})
      ⟨t/2,by positivity⟩).trans h
  have H' : volume {x|ENNReal.ofReal (t/2)<g x}≤(ENNReal.ofReal A*I)/ENNReal.ofReal (t/2) :=
    (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).mpr (by simpa [mul_comm] using H)
  refine H'.trans_eq ?_
  calc
    _ = (ENNReal.ofReal A/ENNReal.ofReal (t/2))*I := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 2; ring

lemma actualSplit_tail_union {n : ℕ} {g u v : DVec n→ℝ≥0∞} (h : g≤ᵐ[volume] fun x=>u x+v x)
    {t : ℝ} (ht : 0<t) :
    volume {x|ENNReal.ofReal t<g x}≤volume {x|ENNReal.ofReal (t/2)<u x}+volume {x|ENNReal.ofReal (t/2)<v x} := by
  refine (measure_mono_ae (t:={x|ENNReal.ofReal (t/2)<u x}∪{x|ENNReal.ofReal (t/2)<v x}) ?_).trans (measure_union_le _ _)
  filter_upwards [h] with x hx hx'
  change ENNReal.ofReal t<g x at hx'
  by_contra! H
  have hu : u x≤ENNReal.ofReal (t/2) := le_of_not_gt (fun hh=>H (Or.inl hh))
  have hv : v x≤ENNReal.ofReal (t/2) := le_of_not_gt (fun hh=>H (Or.inr hh))
  have H' := hx.trans (add_le_add hu hv)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show t/2+t/2=t by ring] at H'
  exact not_lt_of_ge H' hx'

/-- Genuine complex-input interpolation, allowing a.e.-measurable
outputs and a.e. subadditivity for the admissible high/low decomposition.
No assumed Lp operator bound enters the proof. -/
theorem actualOperator_interpolation {n : ℕ} (T : DInput n→DVec n→ℝ≥0∞)
    {p A B : ℝ} (hp1 : 1<p) (hp2 : p<2) (hA : 0<A) (hB : 0<B)
    (hMeas : ∀ f : DInput n,Measurable f→∀ r : ℝ, 1 ≤ r → r ≤ 2 → actualInputLp r f < ⊤ → AEMeasurable (T f) volume)
    (hWeak : ∀ f : DInput n,Measurable f→actualInputLp 1 f<⊤→actualWeakL1 (T f)≤ENNReal.ofReal A*actualInputLp 1 f)
    (hStrong : ∀ f : DInput n,Measurable f→actualInputLp 2 f<⊤→actualOutputLp 2 (T f)≤ENNReal.ofReal B*actualInputLp 2 f)
    (hSub : ∀ f : DInput n,Measurable f→actualInputLp p f<⊤→∀ b : ℝ,0<b→
      T f≤ᵐ[volume] fun x=>T (actualSplitHigh f b) x+T (actualSplitLow f b) x)
    (f : DInput n) (hf : Measurable f) (hfl : actualInputLp p f<⊤) :
    actualOutputLp p (T f)≤
      ENNReal.ofReal ((p*(1/(p-1)+1/(2-p)))^(1/p)*(2*A)^(2/p-1)*(2*B)^(2-2/p))*actualInputLp p f := by
  have hp0 : 0<p := by linarith
  let F (x : DVec n) := ‖f x‖
  have hg := hMeas f hf p hp1.le hp2.le hfl
  let g := hg.mk (T f)
  have he := hg.ae_eq_mk
  have hM : Measurable g := hg.measurable_mk
  have hTail (t : ℝ) (ht : 0<t) : volume {x|ENNReal.ofReal t<g x}≤
      ENNReal.ofReal ((2*A)/t)*(∫⁻ x, if (2*A)/(2*B)^2*t<F x then ENNReal.ofReal (F x) else 0)+
      ENNReal.ofReal ((2*B)^2/t^2)*(∫⁻ x, if F x≤(2*A)/(2*B)^2*t then ENNReal.ofReal (F x^2) else 0) := by
    let b := (2*A)/(2*B)^2*t
    have hb : 0<b := by positivity
    let u := actualSplitHigh f b
    let v := actualSplitLow f b
    have hu := actualSplitHigh_measurable hf b
    have hv := actualSplitLow_measurable hf b
    have hU := actualSplitHigh_L1_finite f hp1 hb hfl
    have hV := actualSplitLow_L2_finite f hp0 hp2 hb hfl
    have H1 := actualWeakL1_level_from_norm (T u) ht _ hA.le (hWeak u hu hU)
    have H2 := actualOutputLp_two_level_from_norm (T v) (hMeas v hv 2 (by norm_num) le_rfl hV)
      ht hB.le _ (hStrong v hv hV)
    rw [← measure_congr (show {x|ENNReal.ofReal t<T f x}=ᵐ[volume]{x|ENNReal.ofReal t<g x} from by
      filter_upwards [he] with x h
      change (ENNReal.ofReal t<T f x)=(ENNReal.ofReal t<g x)
      exact congrArg (fun z : ℝ≥0∞=>ENNReal.ofReal t<z) h)]
    refine ((actualSplit_tail_union (hSub f hf hfl b hb) ht).trans (add_le_add H1 H2)).trans_eq ?_
    unfold u v b F
    rw [actualSplitHigh_L1,actualSplitLow_L2_sq]
  have H := interpolation_tail_optimized volume volume F hf.norm (fun _=>norm_nonneg _) g hM hp1 hp2
    (by positivity : 0<2*A) (by positivity : 0<2*B) hTail
  unfold actualOutputLp
  have hh : (fun x=>T f x^p)=ᵐ[volume] (fun x=>g x^p) := by
    filter_upwards [he] with x hx
    exact congrArg (fun z : ℝ≥0∞=>z^p) hx
  rw [lintegral_congr_ae hh,actualInputLp_moment f hp0.le]
  exact H

lemma actualLineMax_add_le {n : ℕ} (v : DVec n) {f g : DInput n} (hf : Measurable f) (hg : Measurable g)
    (x : DVec n) : actualLineMax v (f+g) x≤actualLineMax v f x+actualLineMax v g x := by
  apply iSup_le
  intro r
  have H := lintegral_mono (μ:=(volume:Measure ℝ).restrict (Icc (-r.val) r.val))
    (fun t=>enorm_add_le (f (x-t•v)) (g (x-t•v)))
  have hM : Measurable (fun t : ℝ=>‖f (x-t•v)‖ₑ) := hf.enorm.comp (by fun_prop)
  rw [lintegral_add_left hM] at H
  unfold actualLineAverage
  refine (mul_le_mul_left' H _).trans ?_
  rw [mul_add]
  exact add_le_add (le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage v r.val f x) r)
    (le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage v r.val g x) r)

lemma actualFinitePositive_add_le {n : ℕ} (V : Finset (DVec n)) {f g : DInput n}
     (hf : Measurable f) (hg : Measurable g) (x : DVec n) :
     actualFiniteMax DirectionalKind.positive V (f+g) x≤
       actualFiniteMax DirectionalKind.positive V f x+actualFiniteMax DirectionalKind.positive V g x := by
  apply iSup_le
  intro v
  exact (actualLineMax_add_le v.val hf hg x).trans (add_le_add
    (le_iSup (fun v : {v//v∈V}=>actualLineMax v.val f x) v)
    (le_iSup (fun v : {v//v∈V}=>actualLineMax v.val g x) v))

lemma actualFinitePositive_measurable {n : ℕ} (V : Finset (DVec n)) {f : DInput n} (hf : Measurable f) :
    Measurable (actualFiniteMax DirectionalKind.positive V f) :=
  Measurable.iSup (fun v=>actualLineMax_measurable v.val hf)

lemma actualInterpolation_Npower {n : ℕ} (hn : 3≤n) {p N Cw Cs : ℝ}
    (hp1 : 1<p) (hp2 : p<2) (hN : 0<N) (hCw : 0<Cw) (hCs : 0<Cs) :
    (p*(1/(p-1)+1/(2-p)))^(1/p)*(2*(Cw*N))^(2/p-1)*(2*(Cs*N^(an n)))^(2-2/p)=
      ((p*(1/(p-1)+1/(2-p)))^(1/p)*(2*Cw)^(2/p-1)*(2*Cs)^(2-2/p))*N^(en n p) := by
  rw [show 2*(Cw*N)=2*Cw*N by ring,show 2*(Cs*N^(an n))=2*Cs*N^(an n) by ring,
    Real.mul_rpow (x:=2*Cw) (y:=N) (by positivity) hN.le,
    Real.mul_rpow (x:=2*Cs) (y:=N^(an n)) (by positivity) (by positivity),
    ← Real.rpow_mul hN.le]
  have H : N^(2/p-1)*N^(an n*(2-2/p))=N^(en n p) := by
    rw [← Real.rpow_add hN]
    congr 1
    have hh := marcinkiewicz_exponent (show 2≤n by omega) (show 0<p by linarith)
    dsimp only at hh
    linarith
  rw [← H]
  ring

/-- Full original positive strong upper, all real p in (1,2], from
only the sharp L² part. The actual weak endpoint and the complete
Marcinkiewicz interpolation are proved, not imported assumptions. -/
theorem paper_positive_all_p_upper_from_L2 (hL2 : PaperLineL2Upper) :
    ∀ n : ℕ,3≤n→∀ p : ℝ,1<p→p≤2→∃ C : ℝ,0<C ∧ ∀ N : ℕ,1≤N→
    ∀ V : Finset (DVec n),AdmissibleDirections V N→∀ f : DInput n,Measurable f→actualInputLp p f<⊤→
      actualOutputLp p (actualFiniteMax DirectionalKind.positive V f)≤
        ENNReal.ofReal (C*(N:ℝ)^(en n p))*actualInputLp p f := by
  intro n hn p hp hp2
  obtain ⟨Cs,hCs,hStrong⟩ := hL2 n hn
  rcases hp2.eq_or_lt with rfl|hp2
  · exact ⟨Cs,hCs,by intro N hN V hV f hf hfl; rw [en_two]; exact hStrong N hN V hV f hf hfl _⟩
  let C := (p*(1/(p-1)+1/(2-p)))^(1/p)*(20:ℝ)^(2/p-1)*(2*Cs)^(2-2/p)
  have h1 : 0<p-1 := by linarith
  have h2 : 0<2-p := by linarith
  refine ⟨C,by unfold C; positivity,?_⟩
  intro N hN V hV f hf hfl
  have hN' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let T := actualFiniteMax DirectionalKind.positive V
  have H := actualOperator_interpolation T hp hp2 (A:=10*N) (B:=Cs*(N:ℝ)^(an n))
    (by positivity) (by positivity)
    (fun g hg r hr hr' hgl=>(actualFinitePositive_measurable V hg).aemeasurable)
    (fun g hg hgl=>paper_line_positive_weak_upper n N V hV g hg)
    (fun g hg hgl=>hStrong N hN V hV g hg hgl DirectionalKind.positive)
    (fun g hg hgl b hb=>Eventually.of_forall (fun x=>by
      have HH := actualFinitePositive_add_le V (actualSplitHigh_measurable hg b) (actualSplitLow_measurable hg b) x
      rw [actualSplit_add g b] at HH
      exact HH))
    f hf hfl
  rw [actualInterpolation_Npower hn hp hp2 hN' (by norm_num : 0<(10:ℝ)) hCs] at H
  simpa [C,T,show (2:ℝ)*10=20 by norm_num] using H

end
end R411
