import R163.ActualPlaneBezoutBound

/-! Actual affine curve Bézout: finite linear normalization, one separating
real row for both the exterior point and every point of the finite true
intersection, and the actual filtered bivariate Bézout inequality. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def translationHom {n : ℕ} (t : ComplexCoords n) : CoordRing n →ₐ[ℂ] CoordRing n :=
  MvPolynomial.aeval (fun i=>MvPolynomial.X i-MvPolynomial.C (t i))

theorem translationHom_apply {n : ℕ} (t : ComplexCoords n) (p : CoordRing n) :
    translationHom t p=translatePoly t p := rfl

theorem translationHom_comp_neg {n : ℕ} (t : ComplexCoords n) :
    (translationHom t).comp (translationHom (-t))=AlgHom.id ℂ (CoordRing n) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [translationHom,map_sub]

def translationEquiv {n : ℕ} (t : ComplexCoords n) : CoordRing n ≃ₐ[ℂ] CoordRing n :=
  AlgEquiv.ofAlgHom (translationHom t) (translationHom (-t)) (translationHom_comp_neg t)
    (by convert translationHom_comp_neg (-t) using 1; simp)

theorem translatePoly_prime {n : ℕ} (t : ComplexCoords n) {p : CoordRing n} (hp : Prime p) :
    Prime (translatePoly t p) := by
  exact (MulEquiv.prime_iff (translationEquiv t)).2 hp

theorem exists_real_row_joint_separating {n : ℕ} {T I : Set (ComplexCoords n)}
    (hT : T.Finite) (hI : I.Finite) {x : ComplexCoords n} (hx : x∉T) :
    ∃ a : RealCoords n,
      (∀ z∈T,(∑ j:Fin n,(a j:ℂ)*x j)≠∑ j:Fin n,(a j:ℂ)*z j) ∧
      Set.InjOn (fun z : ComplexCoords n=>∑ j:Fin n,(a j:ℂ)*z j) I := by
  classical
  let D := ((fun z=>x-z) '' T) ∪
    (fun z : ComplexCoords n×ComplexCoords n=>z.1-z.2) '' {z ∈ I×ˢ I | z.1≠z.2}
  have hDf : D.Finite := (hT.image _).union ((hI.prod hI).subset (by intro z hz; exact hz.1) |>.image _)
  have h0 : (0:ComplexCoords n)∉D := by
    rintro (⟨z,hz,he⟩|⟨⟨u,v⟩,hz,he⟩)
    · exact hx ((sub_eq_zero.mp he) ▸ hz)
    · exact hz.2 (sub_eq_zero.mp he)
  obtain ⟨a,ha⟩ := exists_real_row_separating_finite hDf h0
  refine ⟨a,?_,?_⟩
  · intro z hz he
    have H := ha (x-z) (Or.inl ⟨z,hz,rfl⟩)
    apply H
    simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,he]
  · intro u hu v hv he
    by_contra hne
    have H := ha (u-v) (Or.inr ⟨(u,v),⟨⟨hu,hv⟩,hne⟩,rfl⟩)
    apply H
    simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,he]

theorem actual_curveBezout (n : ℕ) : CurveBezout n := by
  classical
  intro B V hV t ht hI
  let I := V∩translated V (realEmbed t)
  have hIf : I.Finite := hI
  obtain ⟨g,M,hgi,hgint,hM⟩ := actual_exact_linear_normalization hV.1 hV.2.1
  let π := complexMatrixProjection M
  have hsurj : π '' V=Set.univ := linearNormalization_surjective hV.1.1 g M hM hgint hgi
  letI : Infinite (ComplexCoords 1) :=
    Infinite.of_injective (fun z : ℂ=>fun _ : Fin 1=>z) (fun a b h=>congrFun h 0)
  obtain ⟨w,hw⟩ := (hIf.image π).exists_not_mem
  have hy0 : w-π (realEmbed t)∈π '' V := by rw [hsurj]; trivial
  obtain ⟨y,hy,hye⟩ := hy0
  let x := y+realEmbed t
  have hxπ : π x=w := by simp [x,map_add,hye]
  have hxW : x∈translated V (realEmbed t) := by
    change x-realEmbed t∈V
    simpa [x] using hy
  have hxV : x∉V := by
    intro hx
    exact hw ⟨x,⟨hx,hxW⟩,hxπ⟩
  let T := V∩π ⁻¹' {π x}
  have hTf : T.Finite := linearNormalization_finite_fibers g M hM hgint _
  obtain ⟨a,ha,haI⟩ := exists_real_row_joint_separating hTf hIf (fun h=>hxV h.1)
  let π' := complexMatrixProjection (Fin.cons a M)
  obtain ⟨p,hp,himage⟩ := integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgint a
  have hPd : p.totalDegree≤B := actual_extra_image_degree hV g M hM hgint a hp himage
  have hpI : InjOn π' I := by
    intro u hu v hv he
    apply haI hu hv
    exact congrFun he 0
  have hpx : MvPolynomial.eval (π' x) p≠0 := by
    intro hz
    have H : π' x∈π' '' V := by
      rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage]
      exact hz
    obtain ⟨z,hz,he⟩ := H
    have hzT : z∈T := ⟨hz,by
      have H := congrArg Fin.tail he
      change Fin.tail (complexMatrixProjection (Fin.cons a M) z)=
        Fin.tail (complexMatrixProjection (Fin.cons a M) x) at H
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    exact ha z hzT (congrFun he 0).symm
  let q := translatePoly (π' (realEmbed t)) p
  have hq : Prime q := translatePoly_prime _ hp
  have hqzero (z : ComplexCoords n) (hz : z∈translated V (realEmbed t)) :
      MvPolynomial.eval (π' z) q=0 := by
    change z-realEmbed t∈V at hz
    dsimp [q]
    rw [translatePoly_eval,←map_sub]
    have H : π' (z-realEmbed t)∈π' '' V := ⟨_,hz,rfl⟩
    rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage] at H
    exact H
  have hnotdiv : ¬p∣q := by
    rintro ⟨r,hr⟩
    have hu : IsUnit r := (hq.irreducible.isUnit_or_isUnit hr).resolve_left hp.not_unit
    have hev : MvPolynomial.eval (π' x) q=0 := hqzero x hxW
    rw [hr,map_mul] at hev
    exact (hu.map (MvPolynomial.eval (π' x))).ne_zero ((mul_eq_zero.mp hev).resolve_left hpx)
  let J := π' '' I
  have hJ : J.Finite := hIf.image _
  let F := hJ.toFinset
  have hF : ∀ z∈F, MvPolynomial.eval z p=0∧MvPolynomial.eval z q=0 := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := hJ.mem_toFinset.mp hz
    have H : π' u∈π' '' V := ⟨u,hu.1,rfl⟩
    rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage] at H
    exact ⟨H,hqzero u hu.2⟩
  have hc := actual_plane_bezout hp hq.ne_zero hnotdiv F hF
  have hcard : F.card=I.ncard := (Set.ncard_eq_toFinset_card J hJ).symm.trans (Set.ncard_image_of_injOn hpI)
  rw [hcard] at hc
  rw [Nat.pow_two]
  exact hc.trans (Nat.mul_le_mul hPd ((translatePoly_degree _ _).trans hPd))

end
end R163.Actual

namespace R163.Actual

/-- Unconditional actual dimension-one theorem in the affine-section
degree convention. No polynomial partition, wall or real-component
count theorem occurs in this statement. -/
theorem actual_curve_energy_unconditional {n B : ℕ}
    (V : Set (ComplexCoords n)) (hV : VarietyBudget 1 B V)
    (hl : ¬ContainsRealLine (realPart V)) (A : Finset (RealCoords n))
    (hA : (A:Set (RealCoords n))⊆realPart V) :
    addEnergy A≤2*B^6*A.card^2 :=
  realVariety_dim_one_bound (actual_curveBezout n) ⟨V,hV,rfl,hl⟩ A hA

/-- The only remaining analytic-geometric bridge parameters, in the actual
affine-section degree convention. Three of the original six are supplied
by Lean proofs, not assumed in this structure. -/
structure RemainingHigherGeometryBridges (n : ℕ) where
  C : ℝ
  C_pos : 0<C
  partition : PolynomialPartitionBridge n C
  wall : WallDegreeBridge n
  components : ComponentCountBridge n C

noncomputable def RemainingHigherGeometryBridges.completeGeometry {n : ℕ}
    (G : RemainingHigherGeometryBridges n) : GeometryBridges n :=
  ⟨G.C,G.C_pos,actual_curveBezout n,actual_realProjectionBridge n,G.partition,
    actual_lowDegreeEquationBridge n,G.wall,G.components⟩

theorem actual_energy_epsilon_remaining (n : ℕ) (G : RemainingHigherGeometryBridges n)
    (k : ℕ) (ε : ℝ) (hε : 0<ε) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ B : ℕ,1≤B → ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(B:ℝ)^L*(A.card:ℝ)^(exponent k+ε) :=
  actual_energy_epsilon n G.completeGeometry k ε hε

theorem actual_energy_log_remaining (n : ℕ) (G : RemainingHigherGeometryBridges n)
    (k B : ℕ) (hk : 3≤k) (hB : 1≤B) :
    ∃ C L : ℝ,0<C ∧ 0≤L ∧
      ∀ V : Set (ComplexCoords n), VarietyBudget k B V →
        ¬ContainsRealLine (realPart V) → ∀ A : Finset (RealCoords n),
          (A:Set (RealCoords n))⊆realPart V →
            (addEnergy A:ℝ)≤C*(A.card:ℝ)^(exponent k)*(Real.log (2+A.card))^L :=
  actual_energy_log n G.completeGeometry k B hk hB

end R163.Actual
