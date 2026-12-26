import Mathlib
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Classical BigOperators Topology NNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- The genuine nonsticky excess forces a scale uniformly away from
both ends of the depth interval (CSWZ II (3.20)). The source terminal
error is explicit. -/
theorem nonsticky_scale_interior {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hm:Monotone f)
    {k ξ e N x:ℝ}(hD:0<(D:ℝ))(hk:0≤k)(hkD:k≤(D:ℝ))
    (hξ:0<ξ)(he:e≤ξ/2)(hN:0≤N)(hx:x∈Icc (0:ℝ) N)
    (h0:f 0=0)(hEnd:f N≤(k+e)*N)(hEx:k*x+ξ*N≤f x):
    ξ*N/(2*(D:ℝ)) ≤ min x (N-x):=by
  have H:=hf.dist_le_mul x 0
  simp only [Real.dist_eq,h0,sub_zero,abs_of_nonneg hx.1] at H
  have H1:= (abs_le.mp H).2
  have hFx:f x≤f N:=hm hx.2
  have hE:=mul_le_mul_of_nonneg_right he hN
  have HK:=mul_le_mul_of_nonneg_right hkD (sub_nonneg.mpr hx.2)
  have Hx:=mul_nonneg hk hx.1
  apply le_min
  · apply (div_le_iff₀ (by positivity:0<2*(D:ℝ))).mpr
    nlinarith only [H1,hEx,Hx,mul_nonneg hξ.le hN]
  · apply (div_le_iff₀ (by positivity:0<2*(D:ℝ))).mpr
    nlinarith only [hEx,hFx,hEnd,hE,HK]

/-- Exact critical slablet scale (CSWZ II (3.26)–(3.31) scalar
part). On a finite actual sparse scale set, the maximum deficit either
gives all-level lower branching or a long terminal subcritical block,
with a critical tail upper bound at every sampled earlier scale. -/
theorem slablet_critical_scale (H:Finset ℕ)(n:ℕ)(g:ℕ→ℝ)
    (h0:0∈H)(hH:∀h∈H,h≤n)(hg:Monotone g)(hg0:g 0=0)
    {k σ:ℝ}(hk:0<k)(hσ:0≤σ):
    ∃a∈H,∃R:ℝ,0≤R∧R=k*(a:ℝ)-g a∧
      (∀h∈H,k*(h:ℝ)-g h≤R)∧
      (∀h∈H,h≤a → g a-g h≤k*((a:ℝ)-(h:ℝ)))∧
      (R≤σ*(n:ℝ) → ∀h∈H,k*(h:ℝ)-σ*(n:ℝ)≤g h)∧
      (σ*(n:ℝ)≤R → σ*(n:ℝ)/k≤(a:ℝ)∧g a≤(k-σ)*(a:ℝ)):=by
  obtain ⟨a,ha,hM⟩:=Finset.exists_max_image H (fun h=>k*(h:ℝ)-g h) ⟨0,h0⟩
  let R:=k*(a:ℝ)-g a
  have hR:0≤R:=by simpa [R,hg0] using hM 0 h0
  refine ⟨a,ha,R,hR,rfl,hM,?_,?_,?_⟩
  · intro h hh hha
    have HH:=hM h hh
    unfold R at HH
    nlinarith only [HH]
  · intro hR h hh
    have HH:=hM h hh
    change k*(h:ℝ)-g h≤R at HH
    linarith only [hR,HH]
  · intro hR
    have hga:0≤g a:=by rw [←hg0];exact hg (Nat.zero_le _)
    have hAn:(a:ℝ)≤n:=by exact_mod_cast hH a ha
    have Hσ:=mul_le_mul_of_nonneg_left hAn hσ
    unfold R at hR
    refine ⟨(div_le_iff₀ hk).mpr (by nlinarith only [hR,hga]),?_⟩
    nlinarith only [hR,Hσ]

/-- An integer maximizer of the nonsticky excess exists whenever a
linearly interpolated monotone profile exceeds the critical line.
Here H is the full finite depth index set. -/
lemma finite_branching_dichotomy (n:ℕ)(b:ℕ→ℝ)(k ξ:ℝ)
    (hLower:∀i≤n,k*(i:ℝ)-ξ*(n:ℝ)≤b i):
    (∀i≤n,|b i-k*(i:ℝ)|≤ξ*(n:ℝ))∨
      ∃i≤n,k*(i:ℝ)+ξ*(n:ℝ)<b i:=by
  by_cases h:∀i≤n,b i≤k*(i:ℝ)+ξ*(n:ℝ)
  · left
    intro i hi
    exact abs_le.mpr ⟨by have H:=hLower i hi;linarith only [H],by have H:=h i hi;linarith only [H]⟩
  · right
    push_neg at h
    exact h
end
end R339.CSWZ
