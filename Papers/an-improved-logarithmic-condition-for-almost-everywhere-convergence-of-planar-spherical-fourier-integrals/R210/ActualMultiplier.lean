import R493.FourierInverse
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
abbrev Plane := R493.DVec 2
abbrev L2 := R493.ActualL2 2
abbrev F := R493.actualFourierL2 2

/-- The actual bounded measurable frequency symbol; its bound is a genuine
sup bound, not a hypothesis about the Fourier operator norm. -/
structure Symbol where
  fn : Plane → ℂ
  meas : Measurable fn
  bounded : ∃ C : ℝ, ∀ x, ‖fn x‖ ≤ C
instance : CoeFun Symbol (fun _ => Plane → ℂ) := ⟨Symbol.fn⟩

def Symbol.const (c:ℂ) : Symbol := ⟨fun _=>c,measurable_const,⟨‖c‖,fun _=>le_rfl⟩⟩

def Symbol.sub (a b:Symbol) : Symbol := ⟨fun x=>a x-b x,a.meas.sub b.meas,by
  obtain ⟨A,hA⟩:=a.bounded; obtain ⟨B,hB⟩:=b.bounded
  exact ⟨A+B,fun x=>(norm_sub_le _ _).trans (add_le_add (hA x) (hB x))⟩⟩

def Symbol.mul (a b:Symbol) : Symbol := ⟨fun x=>a x*b x,a.meas.mul b.meas,by
  obtain ⟨A,hA⟩:=a.bounded; obtain ⟨B,hB⟩:=b.bounded
  refine ⟨A*B,fun x=>?_⟩
  rw [norm_mul]; exact mul_le_mul (hA x) (hB x) (norm_nonneg _) ((norm_nonneg _).trans (hA x))⟩

theorem frequency_mem (m:Symbol) (f:L2):MemLp (fun ξ=>m ξ*f ξ) 2 volume:=by
  obtain ⟨C,hC⟩:=m.bounded
  apply (Lp.memLp f).norm.const_mul C |>.mono' (m.meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  filter_upwards with ξ
  change ‖m ξ*f ξ‖≤C*‖f ξ‖
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

def frequency (m:Symbol) (f:L2):L2:=(frequency_mem m f).toLp _
def T (m:Symbol) (f:L2):L2:=F.symm (frequency m (F f))
theorem frequency_ae (m:Symbol) (f:L2):frequency m f=ᵐ[volume] fun ξ=>m ξ*f ξ:=(frequency_mem m f).coeFn_toLp
theorem T_fourier (m:Symbol) (f:L2):F (T m f)=frequency m (F f):=F.apply_symm_apply _
theorem T_norm_le (m:Symbol) {C:ℝ} (hC:∀ ξ,‖m ξ‖≤C) (f:L2):‖T m f‖≤C*‖f‖:=by
  rw [←F.norm_map (T m f),T_fourier,←F.norm_map f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [frequency_ae m (F f)] with ξ h
  rw [h,norm_mul];exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _)

theorem T_add (m:Symbol) (f g:L2):T m (f+g)=T m f+T m g:=by
  apply F.injective
  rw [map_add,T_fourier,T_fourier,T_fourier]
  rw [map_add]
  apply Lp.ext
  filter_upwards [frequency_ae m (F f+F g),Lp.coeFn_add (F f) (F g),
    frequency_ae m (F f),frequency_ae m (F g),Lp.coeFn_add (frequency m (F f)) (frequency m (F g))] with x h1 h2 h3 h4 h5
  rw [h1,h2,h5,Pi.add_apply,Pi.add_apply,h3,h4,mul_add]

theorem T_subsymbol (a b:Symbol) (f:L2):T (a.sub b) f=T a f-T b f:=by
  apply F.injective
  rw [map_sub,T_fourier,T_fourier,T_fourier]
  apply Lp.ext
  filter_upwards [frequency_ae (a.sub b) (F f),frequency_ae a (F f),frequency_ae b (F f),
    Lp.coeFn_sub (frequency a (F f)) (frequency b (F f))] with x h1 h2 h3 h4
  rw [h1,h4,Pi.sub_apply,h2,h3];change (a x-b x)*(F f) x=_;ring

theorem T_mul (a b:Symbol) (f:L2):T (a.mul b) f=T a (T b f):=by
  apply F.injective
  rw [T_fourier,T_fourier,T_fourier]
  apply Lp.ext
  filter_upwards [frequency_ae (a.mul b) (F f),frequency_ae a (frequency b (F f)),frequency_ae b (F f)] with x h1 h2 h3
  rw [h1,h2,h3];change (a x*b x)*(F f) x=_;ring

theorem T_ae_congr (a b:Symbol) (h:a.fn=ᵐ[volume] b.fn) (f:L2):T a f=T b f:=by
  apply F.injective
  rw [T_fourier,T_fourier]
  apply Lp.ext
  filter_upwards [frequency_ae a (F f),frequency_ae b (F f),h] with ξ h1 h2 h3
  rw [h1,h2];change a.fn ξ*_=b.fn ξ*_;rw [h3]

theorem l2_energy (f:L2):‖f‖^2=∫ x,‖f x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem l2_energy_integrable (f:L2):Integrable (fun x=>‖f x‖^2):=by
  apply ((MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f f).re).congr
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem frequency_energy_bound {ι:Type*} [Fintype ι] (m:ι→Symbol) {A:ℝ}
    (hA:∀ ξ,∑ i,‖m i ξ‖^2≤A) (f:L2):∑ i,‖T (m i) f‖^2≤A*‖f‖^2:=by
  simp_rw [←F.norm_map (T (m _) f),T_fourier,l2_energy]
  rw [←integral_finset_sum _ (fun i _=>l2_energy_integrable (frequency (m i) (F f)))]
  have hAE:∀ᵐ x ∂(volume:Measure Plane),∀ i,frequency (m i) (F f) x=m i x*F f x:=by
    rw [ae_all_iff]; exact fun i=>frequency_ae _ _
  have hh:(∫ x,‖f x‖^2)=(∫ x,‖F f x‖^2):=by rw [←l2_energy,←l2_energy,F.norm_map]
  rw [hh,←integral_const_mul]
  apply integral_mono_ae (integrable_finset_sum _ (fun i _=>l2_energy_integrable _)) ((l2_energy_integrable (F f)).const_mul _)
  filter_upwards [hAE] with x hx
  simp only [hx,norm_mul,mul_pow,←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hA x) (sq_nonneg _)

end
end R210.Actual
