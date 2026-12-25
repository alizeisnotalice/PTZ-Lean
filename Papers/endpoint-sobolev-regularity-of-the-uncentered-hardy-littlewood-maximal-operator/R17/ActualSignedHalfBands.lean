import R17.SignedBandBVLimit
import R17.ActualSmoothVariation
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000

def smallExhaust (t:ℝ)(N:ℕ):Set ℝ:=Icc (t/(2:ℝ)^(N+1)) t
def largeExhaust (t:ℝ)(N:ℕ):Set ℝ:=Icc t (t*(2:ℝ)^(N+1))

lemma smallExhaust_lower_pos {t:ℝ}(ht:0<t)(N:ℕ):0<t/(2:ℝ)^(N+1):=by positivity
lemma smallExhaust_nonempty {t:ℝ}(ht:0<t)(N:ℕ):(smallExhaust t N).Nonempty:=by
  refine ⟨t,?_,le_rfl⟩
  exact (div_le_iff₀ (by positivity:0<(2:ℝ)^(N+1))).mpr
    (le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num:1≤(2:ℝ))))
lemma smallExhaust_mono {t:ℝ}(ht:0<t):Monotone (smallExhaust t):=by
  intro n m hnm r hr
  exact ⟨(div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega))).trans hr.1,hr.2⟩
lemma smallExhaust_cover {t:ℝ}(ht:0<t):Ioc 0 t⊆⋃N,smallExhaust t N:=by
  intro r hr
  have H:Tendsto (fun n:ℕ=>t/(2:ℝ)^(n+1)) atTop (𝓝 0):=by
    have HH:=tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv,mul_zero] using HH.const_mul t
  obtain ⟨N,hN⟩:∃N:ℕ,t/(2:ℝ)^(N+1)<r:=(H.eventually (Iio_mem_nhds hr.1)).exists
  exact mem_iUnion.mpr ⟨N,hN.le,hr.2⟩

lemma largeExhaust_nonempty {t:ℝ}(ht:0<t)(N:ℕ):(largeExhaust t N).Nonempty:=
  ⟨t,le_rfl,le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num:1≤(2:ℝ)))⟩
lemma largeExhaust_mono {t:ℝ}(ht:0<t):Monotone (largeExhaust t):=by
  intro n m hnm r hr
  exact ⟨hr.1,hr.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega)) ht.le)⟩
lemma largeExhaust_cover {t:ℝ}(ht:0<t):Ici t⊆⋃N,largeExhaust t N:=by
  intro r hr
  have H:Tendsto (fun n:ℕ=>(2:ℝ)^(n+1)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩:∃N:ℕ,r/t≤(2:ℝ)^(N+1):=(H.eventually_ge_atTop (r/t)).exists
  exact mem_iUnion.mpr ⟨N,hr,((div_le_iff₀ ht).mp hN).trans_eq (mul_comm _ _)⟩

lemma dyadicRadius_end {s L:ℝ}(hL:0<L)(N:ℕ):
    dyadicRadius s N L N=s/L ∧ 2*dyadicRadius s N L 0=2*s*(2:ℝ)^N/L:=by
  constructor <;> unfold dyadicRadius forwardScale
  · field_simp [ne_of_gt hL]
  · simp
    ring

/-- Signed actual small (0,t] and large [t,∞) maximal bands have one
uniform global BV coefficient, for every positive cutoff t, with actual
arbitrary integrable input and no hypothesis on the signs. -/
theorem actual_signed_halfBands_BV (d:ℕ)(hd:2≤d)(a A:ℝ)(ha:0<a)(hA:a≤A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤A→∀t:ℝ,0<t→∀g:X d→ℝ,Integrable g volume→
      ∀G:R136.PolarGradient univ g,∀I:Set ℝ,I=Ioc 0 t ∨ I=Ici t→
      LocallyIntegrable (signedBand I α g) volume ∧
      ∃ H:R136.PolarGradient univ (signedBand I α g),
        H.mass univ≤ENNReal.ofReal C*G.mass univ:=by
  cases d with
  | zero=>omega
  | succ n=>
    letI:Nonempty (Fin (n+1)):=⟨⟨0,by omega⟩⟩
    let L:ℝ:=2*A+4
    have hL:0<L:=by unfold L;linarith
    obtain ⟨C,hC,H⟩:=actual_smooth_dyadic_variation n hd ha hA
    refine ⟨3*((n+1:ℕ):ℝ)*C,by positivity,?_⟩
    intro α hα hαA t ht g hg G I hI
    have hα0:0≤α:=ha.le.trans hα
    rcases hI with rfl|rfl
    · apply actual_signed_interval_from_smooth (I:=Ioc 0 t) hd hα0 hC (fun r hr=>hr.1) (smallExhaust t)
          (fun _=>isCompact_Icc) (smallExhaust_nonempty ht) (smallExhaust_mono ht)
          (fun N r hr=>⟨(smallExhaust_lower_pos ht N).trans_le hr.1,hr.2⟩)
          (smallExhaust_cover ht) (fun N=>t/(2:ℝ)^(N+1)) (smallExhaust_lower_pos ht)
          (fun _ _ hr=>hr.1) _ hg G
      intro f hf hfK N
      let s:=L*t/(2:ℝ)^(N+1)
      have hs:0<s:=by unfold s;positivity
      have HH:=H α hα hαA f hf hfK s hs N
      change (∫x,‖gradient (signedBand (Icc (dyadicRadius s N L N) (2*dyadicRadius s N L 0)) α f) x‖ ∂volume)≤_ at HH
      rw [(dyadicRadius_end (s:=s) hL N).1,(dyadicRadius_end (s:=s) hL N).2] at HH
      have h1:s/L=t/(2:ℝ)^(N+1):=by unfold s;field_simp;ring
      have h2:2*s*(2:ℝ)^N/L=t:=by unfold s;rw [pow_succ];field_simp;ring
      rw [h1,h2] at HH
      exact HH
    · apply actual_signed_interval_from_smooth (I:=Ici t) hd hα0 hC (fun r hr=>ht.trans_le hr) (largeExhaust t)
          (fun _=>isCompact_Icc) (largeExhaust_nonempty ht) (largeExhaust_mono ht)
          (fun N r hr=>hr.1) (largeExhaust_cover ht) (fun _=>t) (fun _=>ht)
          (fun _ _ hr=>hr.1) _ hg G
      intro f hf hfK N
      let s:=L*t
      have hs:0<s:=mul_pos hL ht
      have HH:=H α hα hαA f hf hfK s hs N
      change (∫x,‖gradient (signedBand (Icc (dyadicRadius s N L N) (2*dyadicRadius s N L 0)) α f) x‖ ∂volume)≤_ at HH
      rw [(dyadicRadius_end (s:=s) hL N).1,(dyadicRadius_end (s:=s) hL N).2] at HH
      have h1:s/L=t:=by unfold s;field_simp
      have h2:2*s*(2:ℝ)^N/L=t*(2:ℝ)^(N+1):=by unfold s;rw [pow_succ];field_simp;ring
      rw [h1,h2] at HH
      exact HH

end
end R17
