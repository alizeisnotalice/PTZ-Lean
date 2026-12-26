import R363.ActualPrimitive
namespace R363
open MeasureTheory Set Real Filter Topology Finset
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

/-- True substitution through a monotone primitive, with measurable
integrable test (not merely continuous tests). -/
theorem Primitive.monotone_substitution {f a g:ℝ→ℝ} (hm:Monotone f)
    (ha:∀ x,0≤a x) (h:Primitive f a) (hg:Measurable g)
    {u v:ℝ} (huv:u≤v) (hgi:IntegrableOn g (Ioc (f u) (f v))):
    IntegrableOn (fun x=>a x*g (f x)) (Ioc u v) ∧
    (∫ x in u..v,a x*g (f x))=∫ y in f u..f v,g y:=by
  let μ:Measure ℝ:=volume.restrict (Ioc u v)
  let ν:Measure ℝ:=μ.withDensity (fun x=>ENNReal.ofReal (a x))
  have hν:ν=((stieltjesOf f hm h.continuous).measure).restrict (Ioc u v):=by
    unfold ν μ
    rw [←restrict_withDensity measurableSet_Ioc,h.density_eq_stieltjes hm h.continuous ha]
  have hMap:Measure.map f ν=volume.restrict (Ioc (f u) (f v)):=by
    rw [hν,stieltjes_map_interval hm h.continuous u v huv]
  have hInt:Integrable (g ∘ f) ν:=
    (integrable_map_measure hg.aestronglyMeasurable h.continuous.measurable.aemeasurable).mp (hMap ▸ hgi)
  have hMeas:Measurable (fun x=>ENNReal.ofReal (a x)):=h.meas.ennreal_ofReal
  have hFin:∀ᵐ x ∂μ,ENNReal.ofReal (a x)<⊤:=Eventually.of_forall fun _=>ENNReal.ofReal_lt_top
  have H:Integrable (fun x=>(ENNReal.ofReal (a x)).toReal • (g ∘ f) x) μ:=
    (integrable_withDensity_iff_integrable_smul' hMeas hFin).mp hInt
  refine ⟨H.congr (Eventually.of_forall fun x=>by simp [ENNReal.toReal_ofReal (ha x),Function.comp_def,smul_eq_mul]),?_⟩
  rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le (hm huv)]
  change (∫ x,a x*g (f x) ∂μ)=∫ y,g y ∂volume.restrict (Ioc (f u) (f v))
  rw [←hMap,integral_map h.continuous.measurable.aemeasurable hg.aestronglyMeasurable]
  change (∫ x,a x*g (f x) ∂μ)=∫ x,g (f x) ∂ν
  unfold ν
  rw [integral_withDensity_eq_integral_toReal_smul hMeas hFin]
  exact integral_congr_ae (Eventually.of_forall fun x=>by simp [ENNReal.toReal_ofReal (ha x),smul_eq_mul])

lemma Primitive.comp_mono {f a G g:ℝ→ℝ} (hm:Monotone f) (ha:∀ x,0≤a x)
    (h:Primitive f a) (hG:Primitive G g):
    Primitive (G ∘ f) (fun x=>a x*g (f x)):=by
  refine ⟨h.meas.mul (hG.meas.comp h.continuous.measurable),?_,?_⟩
  · intro u v
    rcases le_total u v with huv|huv
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        (h.monotone_substitution hm ha hG.meas huv (hG.integrable (f u) (f v)).1).1
    · apply IntervalIntegrable.symm
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        (h.monotone_substitution hm ha hG.meas huv (hG.integrable (f v) (f u)).1).1
  · intro u v
    rcases le_total u v with huv|huv
    · exact (h.monotone_substitution hm ha hG.meas huv (hG.integrable (f u) (f v)).1).2.trans (hG.increment _ _)
    · rw [intervalIntegral.integral_symm,(h.monotone_substitution hm ha hG.meas huv (hG.integrable (f v) (f u)).1).2,hG.increment]
      simp only [Function.comp_apply];ring

lemma Primitive.of_cont_deriv {G g:ℝ→ℝ} (hg:Continuous g) (hG:∀ x,HasDerivAt G (g x) x):Primitive G g:=
  ⟨hg.measurable,hg.intervalIntegrable,fun u v=>intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hG x) (hg.intervalIntegrable _ _)⟩

lemma Primitive.add {f a g b:ℝ→ℝ} (hf:Primitive f a) (hg:Primitive g b):
    Primitive (fun x=>f x+g x) (fun x=>a x+b x):=by
  refine ⟨hf.meas.add hg.meas,fun u v=>(hf.integrable u v).add (hg.integrable u v),?_⟩
  intro u v
  rw [intervalIntegral.integral_add (hf.integrable u v) (hg.integrable u v),hf.increment,hg.increment]
  ring

lemma Primitive.const (c:ℝ):Primitive (fun _=>c) (fun _=>0):=⟨measurable_const,fun _ _=>intervalIntegrable_const,by intro u v;simp⟩
lemma Primitive.neg {f a:ℝ→ℝ} (h:Primitive f a):Primitive (fun x=>-f x) (fun x=>-a x):=by
  refine ⟨h.meas.neg,fun u v=>(h.integrable u v).neg,?_⟩
  intro u v;rw [intervalIntegral.integral_neg,h.increment];ring
lemma Primitive.const_mul {f a:ℝ→ℝ} (h:Primitive f a) (c:ℝ):
    Primitive (fun x=>c*f x) (fun x=>c*a x):=by
  refine ⟨measurable_const.mul h.meas,fun u v=>(h.integrable u v).const_mul c,?_⟩
  intro u v;rw [intervalIntegral.integral_const_mul,h.increment];ring
lemma Primitive.congr_rate {f a b:ℝ→ℝ} (h:Primitive f a) (hb:Measurable b)
    (hEq:a=ᵐ[volume] b):Primitive f b:=by
  refine ⟨hb,fun u v=>⟨(h.integrable u v).1.congr (ae_restrict_of_ae hEq),(h.integrable u v).2.congr (ae_restrict_of_ae hEq)⟩,?_⟩
  intro u v
  rw [←intervalIntegral.integral_congr_ae (hEq.mono (fun _ hx _=>hx)),h.increment]

lemma Primitive.sum {I:Type*} [Fintype I] (f a:I→ℝ→ℝ) (h:∀ i,Primitive (f i) (a i)):
    Primitive (fun x=>∑ i,f i x) (fun x=>∑ i,a i x):=by
  classical
  have hM:Measurable (fun x:ℝ=>∑ i:I,a i x):=Finset.measurable_sum _ (fun i _=>(h i).meas)
  have hI (u v:ℝ):IntervalIntegrable (fun x:ℝ=>∑ i:I,a i x) volume u v:=by
    have H:IntervalIntegrable (∑ i:I,a i) volume u v:=IntervalIntegrable.sum (univ:Finset I) (fun i _=>(h i).integrable u v)
    have he:(∑ i:I,a i)=(fun x:ℝ=>∑ i:I,a i x):=funext fun x=>Finset.sum_apply x _ _
    rwa [he] at H
  refine ⟨hM,hI,?_⟩
  intro u v
  rw [intervalIntegral.integral_finset_sum (fun i _=>(h i).integrable u v)]
  simp_rw [(fun i:I=>(h i).increment)]
  rw [sum_sub_distrib]

end
end R363
