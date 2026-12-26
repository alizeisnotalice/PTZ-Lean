import R356.ActualAddition
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000

local instance imageFinite (d k:ℕ) [Fact (0<d)]:FiniteDimensional ℝ (sphereHarmonicImage d k):=by
  letI:=sphereHarmonicSubspace_finiteDimensional d k
  unfold sphereHarmonicImage
  infer_instance

theorem harmImage_nontrivial {d:ℕ} [Fact (0<d)] (hd:2≤d) (k:ℕ):
    Nontrivial (sphereHarmonicImage d k):=by
  let i:Fin d:=⟨0,by omega⟩
  let j:Fin d:=⟨1,by omega⟩
  have hij:i≠j:=by intro h;exact (by norm_num: (0:ℕ)≠1) (congrArg Fin.val h)
  let P:sphereHarmonicSubspace d k:=⟨⟨realPlanePower i j k,(realPlanePower_harmonic hij k).1⟩,
    (realPlanePower_harmonic hij k).2⟩
  have hp:P≠0:=by
    intro h
    have hE:=congrArg (fun q:sphereHarmonicSubspace d k=>q.1.1 (sphereAxis i)) h
    change realPlanePower i j k (sphereAxis i)=0 at hE
    rw [realPlanePower_axis hij k] at hE
    norm_num at hE
  exact ⟨⟨harmEquiv d k P,0,by intro h;apply hp;apply (harmEquiv d k).injective;simpa only [map_zero] using h⟩⟩

lemma harmBasis_card_pos {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)):0<Fintype.card ι:=by
  letI:=harmImage_nontrivial hd k
  rw [←Module.finrank_eq_card_basis b.toBasis]
  exact Module.finrank_pos

/-- The paper's renormalized harmonic vector; the basis is arbitrary and
orthonormal in the genuine surface L² inner product. -/
def harmY {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι) (x:Space d):ℝ:=
  (Real.sqrt (Fintype.card ι:ℝ))⁻¹*harmEval d k x (b i)

theorem harmY_harmonic {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i:ι):SphereHarmonic k (harmY b i):=by
  let f:= (harmEquiv d k).symm (b i)
  let Q:sphereHarmonicSubspace d k:=(Real.sqrt (Fintype.card ι:ℝ))⁻¹ • f
  exact sphereHarmonicSubspace_harmonic Q

theorem harmY_addition {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    ∑ i,harmY b i u.1^2=1:=by
  have hN:0<(Fintype.card ι:ℝ):=by exact_mod_cast harmBasis_card_pos hd b
  unfold harmY
  simp_rw [mul_pow]
  rw [←mul_sum,harmEval_addition b u,inv_pow,Real.sq_sqrt hN.le,inv_mul_cancel₀ hN.ne']

lemma harmY_inner {d k:ℕ} [Fact (0<d)] (hd:2≤d) {ι:Type*} [Fintype ι] [DecidableEq ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (i j:ι):
    ∫ u:UnitSphere d,harmY b i u.1*harmY b j u.1 ∂sphereProb d =
      if i=j then (Fintype.card ι:ℝ)⁻¹ else 0:=by
  have hN:0<(Fintype.card ι:ℝ):=by exact_mod_cast harmBasis_card_pos hd b
  let C:ℝ:=(Real.sqrt (Fintype.card ι:ℝ))⁻¹
  have hE:(fun u:UnitSphere d=>harmY b i u.1*harmY b j u.1)=
      fun u=>C^2*(harmEval d k u.1 (b i)*harmEval d k u.1 (b j)):=by
    funext u;unfold harmY C;ring
  rw [hE,integral_const_mul,←harmEval_inner,orthonormal_iff_ite.mp b.orthonormal]
  unfold C
  rw [inv_pow,Real.sq_sqrt hN.le]
  split_ifs <;> ring

#print axioms harmY_addition
#print axioms harmY_inner
end
end R356.Actual
