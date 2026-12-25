import R163.ActualConeAvoidance
import R163.ActualWallPurityGeometry

/-! Geometry of the actual chosen monic-elimination projection.
The image of a genuine irreducible component is algebraic, irreducible,
and of exactly the original dimension. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def elimRows {n:ℕ} (c:RealCoords (n+1)) : Fin n→RealCoords (n+1) :=
  fun j=>elimLiftRow c (fun i=>if i=j then 1 else 0)

theorem elimRows_projection {n:ℕ} (c:RealCoords (n+1)) :
    complexMatrixProjection (elimRows c)=hypersurfaceFiberLine c := by
  apply LinearMap.ext
  intro x
  funext j
  change (∑ i:Fin (n+1),(elimRows c j i:ℂ)*x i)=x j.succ-(c j.succ:ℂ)/(c 0:ℂ)*x 0
  rw [Fin.sum_univ_succ]
  simp only [elimRows,elimLiftRow,Fin.cons_zero,Fin.cons_succ]
  have h1 : ∑ i:Fin n,(if i=j then (1:ℝ) else 0)*c i.succ/c 0=c j.succ/c 0 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne; simp [hne]
    · simp
  have h2 : ∑ i:Fin n,Complex.ofReal (if i=j then (1:ℝ) else 0)*x i.succ=x j.succ := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i hi hne; simp [hne]
    · simp
  rw [h1,h2]
  push_cast
  ring

theorem linearElimStep_rows {n:ℕ} (V:Set (ComplexCoords (n+1))) (c:RealCoords (n+1))
    (hc:c 0≠0) (i:Fin n) :
    linearElimStep (vanishingIdeal V) c hc (MvPolynomial.X i)=Ideal.Quotient.mk _
      (realLinearForm (elimRows c i)) := by
  rw [←realLinearForm_basis i,linearElimStep_form]
  rfl

theorem actual_monic_projection_image {n d:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    {F:CoordRing (n+1)} (hF:F∈vanishingIdeal V) (c:RealCoords (n+1))
    (hc:∀ i,c i≠0) (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)≠0) :
    IsIrreducibleAlgebraic ((hypersurfaceFiberLine c) '' V) ∧
      complexDimension ((hypersurfaceFiberLine c) '' V)=(d:WithBot ℕ∞) := by
  let I:=vanishingIdeal V
  letI : I.IsPrime:=hV.2
  letI : IsDomain (CoordRing (n+1)⧸I):=Ideal.Quotient.isDomain I
  let g:=linearElimStep I c (hc 0)
  have hg:g.IsIntegral:=linearElimStep_integral hF hc htop
  let J:=RingHom.ker g.toRingHom
  haveI:J.IsPrime:=by
    unfold J
    rw [RingHom.ker_eq_comap_bot]
    haveI : (⊥:Ideal (CoordRing (n+1)⧸I)).IsPrime:=Ideal.bot_prime
    exact Ideal.comap_isPrime _ ⊥
  have himage:(hypersurfaceFiberLine c) '' V=zeroLocus J := by
    rw [←elimRows_projection]
    exact integral_linear_image_eq_kernelZeroLocus hV.1 g (elimRows c) (linearElimStep_rows V c (hc 0)) hg
  have hvi:vanishingIdeal ((hypersurfaceFiberLine c) '' V)=J := by
    rw [himage]
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  refine ⟨⟨himage.symm ▸ actual_zeroLocus_algebraic _,hvi.symm ▸ inferInstance⟩,?_⟩
  let φ:=Ideal.kerLiftAlg g
  have hφcomp : φ.comp (Ideal.Quotient.mkₐ ℂ J)=g := by ext; rfl
  have hφint : φ.IsIntegral := by
    have H : (φ.comp (Ideal.Quotient.mkₐ ℂ J)).IsIntegral := by rw [hφcomp];exact hg
    exact H.tower_top (Ideal.Quotient.mkₐ ℂ J).toRingHom φ.toRingHom
  have hd':=actual_integral_injective_dimension φ.toRingHom hφint (Ideal.kerLiftAlg_injective g)
  change ringKrullDim (CoordRing n⧸vanishingIdeal ((hypersurfaceFiberLine c) '' V))=_
  rw [hvi]
  exact hd'.symm.trans hd

end
end R163.Actual
