import Caloric.ActualJWCriticalNormalForm
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Convex.Topology

/-! Actual local strict sublevel at a Green critical point consists
of at most m+1 preconnected sectors. Instead of a Jordan turning
theorem, use the genuine n-th-root branches over a convex left
half-disk. The finite branch index is the actual polynomial set
of n-th roots of unity, with its proved degree bound. Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real
set_option maxHeartbeats 3000000

def jwLeftHalfDisk (R:ℝ):Set ℂ:=ball 0 R∩{z|z.re<0}

def jwLeftRoot (a:ℂ)(n:ℕ)(z:ℂ):ℂ:=
  Complex.exp ((Complex.log (-z)+Complex.log (-(a⁻¹)))/(n:ℂ))

theorem jwLeftRoot_pow {a z:ℂ}{n:ℕ}(ha:a≠0)(hn:0<n)(hz:z.re<0):
    (jwLeftRoot a n z)^n=z/a:=by
  have hZ:z≠0:=by intro h;simpa [h] using hz
  have hnC:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  unfold jwLeftRoot
  rw [←Complex.exp_nat_mul,
    show (n:ℂ)*((Complex.log (-z)+Complex.log (-(a⁻¹)))/(n:ℂ))=
        Complex.log (-z)+Complex.log (-(a⁻¹)) by field_simp [hnC],
    Complex.exp_add,Complex.exp_log (neg_ne_zero.mpr hZ),
    Complex.exp_log (neg_ne_zero.mpr (inv_ne_zero ha))]
  ring

theorem jwLeftRoot_ne_zero (a:ℂ)(n:ℕ)(z:ℂ):jwLeftRoot a n z≠0:=Complex.exp_ne_zero _

theorem jwLeftRoot_continuousOn (a:ℂ)(n:ℕ)(R:ℝ):
    ContinuousOn (jwLeftRoot a n) (jwLeftHalfDisk R):=by
  intro z hz
  have hSlit:-z∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (by
    have h:z.re<0:=hz.2
    simpa using neg_pos.mpr h))
  have hLog:ContinuousAt (fun w:ℂ=>Complex.log (-w)) z:=
    (continuousAt_clog hSlit).comp continuous_neg.continuousAt
  have h:ContinuousAt (jwLeftRoot a n) z:=by unfold jwLeftRoot;fun_prop
  exact h.continuousWithinAt

theorem jwLeftHalfDisk_convex (R:ℝ):Convex ℝ (jwLeftHalfDisk R):=
  (convex_ball (0:ℂ) R).inter (convex_halfSpace_lt Complex.reCLM.toLinearMap.isLinear 0)

theorem jw_monomial_sector_cover {a:ℂ}(ha:a≠0){n:ℕ}(hn:0<n){R:ℝ}(hR:0<R):
    ∃T:Finset ℂ,∃S:ℂ→Set ℂ,T.card≤n∧
      (∀q∈T,IsPreconnected (S q))∧
      (ball (0:ℂ) R∩{w|(a*w^n).re<0})=⋃q∈T,S q:=by
  let T:=Polynomial.nthRootsFinset n (1:ℂ)
  let H:=jwLeftHalfDisk (‖a‖*R^n)
  let S(q:ℂ):Set ℂ:=(fun z=>q*jwLeftRoot a n z) '' H
  have hCard:T.card≤n:=by
    unfold T
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n (1:ℂ))
  refine ⟨T,S,hCard,?_,?_⟩
  · intro q hq
    exact (jwLeftHalfDisk_convex (‖a‖*R^n)).isPreconnected.image _
      (continuousOn_const.mul (jwLeftRoot_continuousOn a n _))
  · ext w
    constructor
    · intro hw
      let z:=a*w^n
      let q:=w/jwLeftRoot a n z
      have hwR:‖w‖<R:=by simpa [mem_ball,dist_zero_right] using hw.1
      have hz:z∈H:=by
        refine ⟨?_,hw.2⟩
        rw [mem_ball,dist_zero_right]
        unfold z
        rw [norm_mul,norm_pow]
        exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hwR (norm_nonneg _) hn.ne')
          (norm_pos_iff.mpr ha)
      have hw0:w≠0:=by intro hh;simpa [hh,zero_pow hn.ne'] using hw.2
      have hRoot:=jwLeftRoot_pow ha hn hz.2
      have hRootN:=jwLeftRoot_ne_zero a n z
      have hQ:q∈T:=by
        apply (Polynomial.mem_nthRootsFinset hn (1:ℂ)).mpr
        unfold q
        rw [div_pow,hRoot]
        have hh:z/a=w^n:=by unfold z;field_simp
        rw [hh,div_self (pow_ne_zero _ hw0)]
      apply mem_iUnion.mpr
      refine ⟨q,mem_iUnion.mpr ⟨hQ,z,hz,?_⟩⟩
      unfold q
      exact div_mul_cancel₀ _ hRootN
    · intro hw
      obtain ⟨q,hq'⟩:=mem_iUnion.mp hw
      obtain ⟨hq,z,hz,rfl⟩:=mem_iUnion.mp hq'
      have hQ:q^n=1:=(Polynomial.mem_nthRootsFinset hn (1:ℂ)).mp hq
      have hPow:a*(q*jwLeftRoot a n z)^n=z:=by
        rw [mul_pow,hQ,one_mul,jwLeftRoot_pow ha hn hz.2]
        field_simp
      refine ⟨?_,?_⟩
      swap
      · change (a*(q*jwLeftRoot a n z)^n).re<0
        rw [hPow]
        exact hz.2
      have hN:‖z‖<‖a‖*R^n:=by simpa [H,jwLeftHalfDisk,mem_ball,dist_zero_right] using hz.1
      have hE:=congrArg norm hPow
      rw [norm_mul,norm_pow] at hE
      rw [←hE] at hN
      apply mem_ball.mpr
      rw [dist_zero_right]
      exact lt_of_pow_lt_pow_left₀ n hR.le (lt_of_mul_lt_mul_left hN (norm_nonneg _))

/-- Pulling back the actual sector cover through the genuine inverse
chart supplies a *neighborhood* whose strict sublevel has at most
m+1 preconnected pieces. This is valid at order zero as well (one
piece), hence also at any ordinary regular point. No global
level-component or critical counting theorem is asserted here. -/
theorem jw_actual_Green_local_sector_cover (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(γ:ℝ){ξ:ℂ}(hξ:ξ∉K){m:ℕ}
    (hm:analyticOrderAt (jwCauchy μ K) ξ=m):
    ∃N:Set ℂ,N∈𝓝 ξ ∧ N⊆Kᶜ∧
      ∃T:Finset ℂ,∃S:ℂ→Set ℂ,T.card≤m+1∧
        (∀q∈T,IsPreconnected (S q))∧
        (N∩{z|jwExteriorPotential μ K z+γ<jwExteriorPotential μ K ξ+γ})=⋃q∈T,S q:=by
  let G(z:ℂ):ℝ:=jwExteriorPotential μ K z+γ
  obtain ⟨a,ha,e,hMem,hZero,hEq⟩:=jw_actual_Green_critical_normal_form μ hK γ hξ hm
  have hKnear:∀ᶠz in 𝓝 ξ,z∉K:=hK.isClosed.isOpen_compl.mem_nhds hξ
  have hN₀:∀ᶠz in 𝓝 ξ,z∉K ∧ G z-G ξ=(a*(e z)^(m+1)).re:=hKnear.and hEq
  have hTarget:0∈e.target:=by rw [←hZero];exact e.map_source hMem
  have hInv:e.symm 0=ξ:=by rw [←hZero,e.left_inv hMem]
  have hInvC:ContinuousAt e.symm 0:=e.continuousAt_symm hTarget
  have hNear:∀ᶠw in 𝓝 (0:ℂ),w∈e.target ∧
      e.symm w∉K ∧ G (e.symm w)-G ξ=(a*(e (e.symm w))^(m+1)).re:=by
    have hh:∀ᶠz in 𝓝 (e.symm 0),z∉K ∧ G z-G ξ=(a*(e z)^(m+1)).re:=by rwa [hInv]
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
  have hNsub:N⊆Kᶜ:=by
    rintro z ⟨w,hw,rfl⟩
    exact (hB hw).2.1
  obtain ⟨T,S,hCard,hSC,hCover⟩:=jw_monomial_sector_cover ha (Nat.succ_pos m) hR
  let S'(q:ℂ):Set ℂ:=e.symm '' S q
  have hSub(q:ℂ)(hq:q∈T):S q⊆ball (0:ℂ) R:=by
    intro w hw
    have he:w∈⋃j∈T,S j:=mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hq,hw⟩⟩
    rw [←hCover] at he
    exact he.1
  refine ⟨N,hNT,hNsub,T,S',hCard,?_,?_⟩
  · intro q hq
    exact (hSC q hq).image _ (e.continuousOn_symm.mono fun w hw=>(hB (hSub q hq hw)).1)
  · ext z
    constructor
    · rintro ⟨⟨w,hw,rfl⟩,hz⟩
      have hSign:(a*w^(m+1)).re<0:=by
        have h:= (hB hw).2.2
        rw [e.right_inv (hB hw).1] at h
        change G (e.symm w)<G ξ at hz
        linarith
      have hIn:w∈⋃q∈T,S q:=hCover ▸ (show w∈ball (0:ℂ) R∩{w|(a*w^(m+1)).re<0} from ⟨hw,hSign⟩)
      obtain ⟨q,hq⟩:=mem_iUnion.mp hIn
      obtain ⟨hqt,hwq⟩:=mem_iUnion.mp hq
      exact mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqt,w,hwq,rfl⟩⟩
    · intro hz
      obtain ⟨q,hq⟩:=mem_iUnion.mp hz
      obtain ⟨hqt,w,hw,rfl⟩:=mem_iUnion.mp hq
      have hIn:w∈⋃q∈T,S q:=mem_iUnion.mpr ⟨q,mem_iUnion.mpr ⟨hqt,hw⟩⟩
      rw [←hCover] at hIn
      refine ⟨⟨w,hIn.1,rfl⟩,?_⟩
      have h:= (hB hIn.1).2.2
      rw [e.right_inv (hB hIn.1).1] at h
      change G (e.symm w)<G ξ
      have hs:(a*w^(m+1)).re<0:=hIn.2
      linarith

#print axioms jwLeftRoot_pow
#print axioms jw_monomial_sector_cover
#print axioms jw_actual_Green_local_sector_cover
end Caloric.Actual
