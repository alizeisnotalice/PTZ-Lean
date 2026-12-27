import Caloric.ActualEllipticMeanTransfer
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Lattice

/-! Elementary approximation on any compact convex carrier by a
difference of two actual convex continuous functions. No regularity
assumption on boundary data. Finite minimum of equal-curvature
quadratics; the complementary term is a finite maximum of affine
functions. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical RealInnerProductSpace
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Real
set_option maxHeartbeats 2200000

theorem ellipticContinuousOn_compact_extend {X:Type*}[MetricSpace X]
    {K:Set X}(hK:IsCompact K){f:X→ℝ}(hf:ContinuousOn f K):
    ∃F:X→ᵇℝ,∀x∈K,F x=f x:=by
  letI:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  let g:C(K,ℝ):=⟨fun x=>f x,(continuousOn_iff_continuous_restrict.mp hf)⟩
  have hB:(Bornology.IsBounded (range fun x:K=>g x)):=
    (isCompact_range g.continuous).isBounded
  obtain ⟨R,hR,hBound⟩:=hB.exists_pos_norm_lt
  let G:K→ᵇℝ:=BoundedContinuousFunction.ofNormedAddCommGroup g g.continuous R
    (fun x=>(hBound _ (mem_range_self x)).le)
  obtain ⟨F,_,hF⟩:=BoundedContinuousFunction.exists_norm_eq_domRestrict_eq_of_closed G hK.isClosed
  refine ⟨F,?_⟩
  intro x hx
  exact congrArg (fun H:K→ᵇℝ=>H ⟨x,hx⟩) hF

theorem ellipticQuadratic_convex {n:ℕ}{K:Set (Spatial n)}(hK:Convex ℝ K)
    {A:ℝ}(hA:0≤A):ConvexOn ℝ K (fun x=>A*‖x‖^2):=by
  refine ⟨hK,?_⟩
  intro x hx y hy a b ha hb hab
  have hN:‖a • x+b • y‖≤a*‖x‖+b*‖y‖:=by
    simpa [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] using norm_add_le (a • x) (b • y)
  have hN2:‖a • x+b • y‖^2≤(a*‖x‖+b*‖y‖)^2:=
    pow_le_pow_left₀ (norm_nonneg _) hN 2
  have hC:(a*‖x‖+b*‖y‖)^2≤a*‖x‖^2+b*‖y‖^2:=by
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖)),
      congrArg (fun t:ℝ=>t*(a*‖x‖^2+b*‖y‖^2)) hab]
  change A*‖a • x+b • y‖^2≤a*(A*‖x‖^2)+b*(A*‖y‖^2)
  nlinarith [mul_le_mul_of_nonneg_left (hN2.trans hC) hA]

def ellipticAffinePart {n:ℕ}(A:ℝ)(f:Spatial n→ℝ)(p x:Spatial n):ℝ:=
  2*A*⟪x,p⟫ - A*‖p‖^2 - f p

theorem ellipticAffinePart_affine {n:ℕ}(A:ℝ)(f:Spatial n→ℝ)(p x y:Spatial n)
    (a b:ℝ)(hab:a+b=1):
    ellipticAffinePart A f p (a • x+b • y)=
      a*ellipticAffinePart A f p x+b*ellipticAffinePart A f p y:=by
  unfold ellipticAffinePart
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  nlinarith [congrArg (fun t:ℝ=>t*(A*‖p‖^2+f p)) hab]

theorem ellipticDCApprox {n:ℕ}{K:Set (Spatial n)}(hK:IsCompact K)
    (hConv:Convex ℝ K)(hNe:K.Nonempty)(f:Spatial n→ᵇℝ){ε:ℝ}(hε:0<ε):
    ∃g h:Spatial n→ᵇℝ,ConvexOn ℝ K g∧ConvexOn ℝ K h∧
      ∀x∈K,‖g x-h x-f x‖≤ε:=by
  have hUni:=hK.uniformContinuousOn_of_continuous f.continuous.continuousOn
  obtain ⟨δ,hδ,hMod⟩:=Metric.uniformContinuousOn_iff.mp hUni ε hε
  let A:ℝ:=(2*‖f‖+1)/δ^2
  have hA:0<A:=by unfold A;positivity
  let q(p x:Spatial n):ℝ:=f p+A*‖x-p‖^2
  have hLower:∀p∈K,∀x∈K,f x-ε≤q p x:=by
    intro p hp x hx
    by_cases hD:dist x p<δ
    · have hDiff:‖f x-f p‖<ε:=by simpa [dist_eq_norm] using hMod x hx p hp hD
      rw [Real.norm_eq_abs,abs_lt] at hDiff
      unfold q
      linarith [mul_nonneg hA.le (sq_nonneg ‖x-p‖)]
    · have hD':δ≤‖x-p‖:=by simpa [dist_eq_norm] using le_of_not_gt hD
      have hSq:δ^2≤‖x-p‖^2:=pow_le_pow_left₀ hδ.le hD' 2
      have hQ:A*δ^2=2*‖f‖+1:=by unfold A;field_simp
      have hV:=mul_le_mul_of_nonneg_left hSq hA.le
      rw [hQ] at hV
      have hfx:=f.norm_coe_le_norm x
      have hfp:=f.norm_coe_le_norm p
      rw [Real.norm_eq_abs,abs_le] at hfx hfp
      unfold q
      linarith
  let U(p:K):Set (Spatial n):={x|q p x<f x+ε}
  have hU:∀p:K,IsOpen (U p):=by
    intro p
    apply isOpen_lt
    · unfold q
      fun_prop
    · exact f.continuous.add continuous_const
  have hCover:K⊆⋃p:K,U p:=by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change f x+A*‖x-x‖^2<f x+ε
    simp [hε]
  obtain ⟨S,hS⟩:=hK.elim_finite_subcover U hU hCover
  have hSN:S.Nonempty:=by
    obtain ⟨x,hx⟩:=hNe
    obtain ⟨p,hp⟩:=mem_iUnion.mp (hS hx)
    exact ⟨p,(mem_iUnion.mp hp).1⟩
  let G(x:Spatial n):ℝ:=A*‖x‖^2
  let H(x:Spatial n):ℝ:=S.sup' hSN (fun p=>ellipticAffinePart A f p x)
  have hGc:Continuous G:=by unfold G;fun_prop
  have hHc:Continuous H:=by
    apply Continuous.finset_sup'_apply hSN
    intro p hp
    unfold ellipticAffinePart
    fun_prop
  have hGv:ConvexOn ℝ K G:=ellipticQuadratic_convex hConv hA.le
  have hHv:ConvexOn ℝ K H:=by
    refine ⟨hConv,?_⟩
    intro x hx y hy a b ha hb hab
    change S.sup' hSN (fun p=>ellipticAffinePart A f p (a • x+b • y))≤a*H x+b*H y
    apply Finset.sup'_le
    intro p hp
    rw [ellipticAffinePart_affine A f p x y a b hab]
    have h1:ellipticAffinePart A f p x≤H x:=Finset.le_sup' (fun q:K=>ellipticAffinePart A f q x) hp
    have h2:ellipticAffinePart A f p y≤H y:=Finset.le_sup' (fun q:K=>ellipticAffinePart A f q y) hp
    exact add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hQ(p:K)(x:Spatial n):G x-ellipticAffinePart A f p x=q p x:=by
    unfold G q ellipticAffinePart
    rw [norm_sub_sq_real]
    ring
  have hDiff:∀x∈K,‖G x-H x-f x‖≤ε:=by
    intro x hx
    have hHL:H x≤G x-f x+ε:=by
      apply Finset.sup'_le
      intro p hp
      linarith [hLower p p.property x hx,hQ p x]
    obtain ⟨p,hp⟩:=mem_iUnion.mp (hS hx)
    obtain ⟨hpS,hpx⟩:=mem_iUnion.mp hp
    have hpx':q p x<f x+ε:=hpx
    have hHR:ellipticAffinePart A f p x≤H x:=Finset.le_sup' (fun q:K=>ellipticAffinePart A f q x) hpS
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hQ p x]
  obtain ⟨g,hg⟩:=ellipticContinuousOn_compact_extend hK hGc.continuousOn
  obtain ⟨h,hh⟩:=ellipticContinuousOn_compact_extend hK hHc.continuousOn
  refine ⟨g,h,?_,?_,?_⟩
  · exact hGv.congr (fun x hx=> (hg x hx).symm)
  · exact hHv.congr (fun x hx=> (hh x hx).symm)
  · intro x hx
    rw [hg x hx,hh x hx]
    exact hDiff x hx

#print axioms ellipticContinuousOn_compact_extend
#print axioms ellipticDCApprox
end Caloric.Actual
