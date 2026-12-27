import Caloric.ActualJWWeightedCriticalMerge

/-! Reusable local sector/descent receiver for a real function
with an actual monomial chart; applies to functions changed away
from the pole, such as the flattened Green plateau function.
Source-only. -/
noncomputable section
open scoped Topology Classical
namespace Caloric.Actual
open Set Filter Metric Real Complex
set_option maxHeartbeats 3000000

theorem jw_monomial_local_certificate {G:ℂ→ℝ}{ξ a:ℂ}{n:ℕ}
    (ha:a≠0)(hn:0<n)(e:OpenPartialHomeomorph ℂ ℂ)(hMem:ξ∈e.source)
    (hZero:e ξ=0)(hEq:(fun z=>G z-G ξ)=ᶠ[𝓝 ξ](fun z=>(a*(e z)^n).re)):
    jwLowerSectorCertificate G ξ n:=by
  have hN₀:∀ᶠz in 𝓝 ξ,G z-G ξ=(a*(e z)^n).re:=hEq
  have hTarget:0∈e.target:=by rw [←hZero];exact e.map_source hMem
  have hInv:e.symm 0=ξ:=by rw [←hZero,e.left_inv hMem]
  have hInvC:ContinuousAt e.symm 0:=e.continuousAt_symm hTarget
  have hNear:∀ᶠw in 𝓝 (0:ℂ),w∈e.target ∧ G (e.symm w)-G ξ=(a*(e (e.symm w))^n).re:=by
    have hh:∀ᶠz in 𝓝 (e.symm 0),G z-G ξ=(a*(e z)^n).re:=by rwa [hInv]
    have hT:∀ᶠw in 𝓝 (0:ℂ),w∈e.target:=e.open_target.mem_nhds hTarget
    exact hT.and (hInvC.tendsto.eventually hh)
  obtain ⟨R,hR,hB⟩:=Metric.mem_nhds_iff.mp hNear
  let N:=e.symm '' ball (0:ℂ) R
  have hNT:N∈𝓝 ξ:=by
    have hF:∀ᶠz in 𝓝 ξ,e z∈ball (0:ℂ) R:=by
      have hh:ball (0:ℂ) R∈𝓝 (e ξ):=by rw [hZero];exact ball_mem_nhds _ hR
      exact (e.continuousAt hMem).tendsto.eventually hh
    filter_upwards [hF,e.open_source.mem_nhds hMem] with z hz hz'
    exact ⟨e z,hz,e.left_inv hz'⟩
  obtain ⟨T,S,hCard,hSC,hCover⟩:=jw_monomial_sector_cover ha hn hR
  let S'(q:ℂ):Set ℂ:=e.symm '' S q
  have hSub(q:ℂ)(hq:q∈T):S q⊆ball (0:ℂ) R:=by
    intro w hw
    have he:w∈⋃j∈T,S j:=mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,hw⟩⟩
    rw [←hCover] at he
    exact he.1
  refine ⟨N,hNT,T,S',hCard,?_,?_⟩
  · intro q hq
    exact (hSC q hq).image _ (e.continuousOn_symm.mono fun w hw=>(hB (hSub q hq hw)).1)
  · ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hz⟩
      have hSign:(a*w^n).re<0:=by
        have h:= (hB hw).2
        rw [e.right_inv (hB hw).1] at h
        change G (e.symm w)<G ξ at hz
        linarith
      have hIn:w∈⋃q∈T,S q:=hCover ▸ (show w∈ball (0:ℂ) R∩{w|(a*w^n).re<0} from ⟨hw,hSign⟩)
      obtain ⟨q,hq⟩:=mem_iUnion.mp hIn
      obtain ⟨hqt,hwq⟩:=mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqt,w,hwq,rfl⟩⟩
    · intro hz
      obtain ⟨q,hq⟩:=mem_iUnion.mp hz
      obtain ⟨hqt,w,hw,rfl⟩:=mem_iUnion.mp hq
      have hIn:w∈⋃q∈T,S q:=mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqt,hw⟩⟩
      rw [←hCover] at hIn
      refine ⟨⟨w,hIn.1,rfl⟩,?_⟩
      have h:= (hB hIn.1).2
      rw [e.right_inv (hB hIn.1).1] at h
      change G (e.symm w)<G ξ
      have hs:(a*w^n).re<0:=hIn.2
      linarith

/-- Strict local descent in every neighborhood, by taking the
actual left-half-plane root of a small negative number in the
inverse chart. In particular the monomial chart is never a local
minimum. -/
theorem jw_monomial_local_descent {G:ℂ→ℝ}{ξ a:ℂ}{n:ℕ}
    (ha:a≠0)(hn:0<n)(e:OpenPartialHomeomorph ℂ ℂ)(hMem:ξ∈e.source)
    (hZero:e ξ=0)(hEq:(fun z=>G z-G ξ)=ᶠ[𝓝 ξ](fun z=>(a*(e z)^n).re)):
    ξ∈closure (jwStrictSublevel G (G ξ)):=by
  rw [mem_closure_iff_nhds]
  intro W hW
  have hTarget:0∈e.target:=by rw [←hZero];exact e.map_source hMem
  have hInv:e.symm 0=ξ:=by rw [←hZero,e.left_inv hMem]
  have hInvC:ContinuousAt e.symm 0:=e.continuousAt_symm hTarget
  have hAt:∀ᶠz in 𝓝 (e.symm 0),z∈W ∧ G z-G ξ=(a*(e z)^n).re:=by
    rw [hInv]
    exact (show ∀ᶠz in 𝓝 ξ,z∈W from hW).and hEq
  have hNear:∀ᶠw in 𝓝 (0:ℂ),w∈e.target∧e.symm w∈W∧
      G (e.symm w)-G ξ=(a*(e (e.symm w))^n).re:=
    (show ∀ᶠw in 𝓝 (0:ℂ),w∈e.target from e.open_target.mem_nhds hTarget).and
      (hInvC.tendsto.eventually hAt)
  obtain ⟨R,hR,hB⟩:=Metric.mem_nhds_iff.mp hNear
  let z:ℂ:=(-(‖a‖*(R/2)^n):ℝ)
  have hz:z.re<0:=by change -(‖a‖*(R/2)^n)<0;exact neg_neg_of_pos (by positivity)
  let w:=jwLeftRoot a n z
  have hPow:a*w^n=z:=by unfold w;rw [jwLeftRoot_pow ha hn hz];field_simp
  have hNorm:=congrArg norm hPow
  rw [norm_mul,norm_pow] at hNorm
  have hZ:‖z‖=‖a‖*(R/2)^n:=by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_neg (neg_lt_zero.mpr (by positivity))]
    ring
  rw [hZ] at hNorm
  have hWlt:‖w‖<R:=by
    apply lt_of_pow_lt_pow_left₀ n hR.le
    have h1:‖a‖*(R/2)^n<‖a‖*R^n:=
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by positivity) hn.ne')
        (norm_pos_iff.mpr ha)
    rw [←hNorm] at h1
    exact lt_of_mul_lt_mul_left h1 (norm_nonneg _)
  have hwB:w∈ball (0:ℂ) R:=by simpa [mem_ball,dist_zero_right] using hWlt
  have hh:=hB hwB
  refine ⟨e.symm w,hh.2.1,?_⟩
  have h:=hh.2.2
  rw [e.right_inv hh.1,hPow] at h
  change G (e.symm w)<G ξ
  linarith

#print axioms jw_monomial_local_certificate
#print axioms jw_monomial_local_descent
end Caloric.Actual
