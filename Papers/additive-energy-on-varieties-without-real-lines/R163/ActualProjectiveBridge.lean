import R163.ActualNormalizationDensity
import R163.ActualGenericFiberOpen
import R163.ActualProjectiveDegree

/-! Degree conversion from genuine generic complementary projective
sections. The actual separating equations retain degree B; a coarse
affine budget B^(2^n−1) then follows from independently established
finite systems. This is sufficient to prove the original polynomial
dependence of the ultimate energy estimates. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def twistedProjectionRows {n k:ℕ} (a:RealCoords n) (M:Fin k → RealCoords n)
    (c:RealCoords (k+1)) : Fin k → RealCoords n :=
  fun i j=>M i j-c i.succ/c 0*a j

theorem twistedProjectionRows_projection {n k:ℕ} (a:RealCoords n) (M:Fin k → RealCoords n)
    (c:RealCoords (k+1)):
    complexMatrixProjection (twistedProjectionRows a M c)=
      (hypersurfaceFiberLine c).comp (complexMatrixProjection (Fin.cons a M)) := by
  apply LinearMap.ext
  intro x;funext i
  change (∑ j:Fin n,((M i j-c i.succ/c 0*a j:ℝ):ℂ)*x j)=
    (∑ j:Fin n,(M i j:ℂ)*x j)-(c i.succ:ℂ)/(c 0:ℂ)*(∑ j:Fin n,(a j:ℂ)*x j)
  push_cast
  rw [Finset.mul_sum]
  simp only [sub_mul,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _;ring

theorem actual_projective_extra_image_degree {n k B:ℕ} {V:Set (ComplexCoords n)}
    (H:CoordRing (k*(n+1)))
    (hH:∀ C:Fin k → ComplexCoords (n+1),MvPolynomial.eval (sectionParameters C) H≠0 →
      (projectiveSection V C).Finite∧(projectiveSection V C).ncard≤B)
    (M:Fin k → RealCoords n) (y0:RealCoords k)
    (hM:MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0)
    (a:RealCoords n) {p:CoordRing (k+1)} (hp:Prime p)
    (himage:(complexMatrixProjection (Fin.cons a M)) '' V={z | MvPolynomial.eval z p=0}) :
    p.totalDegree≤B := by
  let c0:RealCoords (k+1):=Fin.cons (1:ℝ) (fun _:Fin k=>0)
  let F:=twistedProjectionRows a M
  have hF0:F c0=M:=by
    funext i j
    simp [F,c0,twistedProjectionRows]
  have hc0:c0 0≠0:=by simp [c0]
  have hF:ContinuousAt F c0:=by
    apply continuousAt_pi.mpr;intro i
    apply continuousAt_pi.mpr;intro j
    exact continuousAt_const.sub (((continuous_apply i.succ).continuousAt.div
      (continuous_apply 0).continuousAt hc0).mul continuousAt_const)
  let U: Set (Fin k → RealCoords n):={M'|MvPolynomial.eval (sectionParameters (affineSectionParameters M' (realEmbed y0))) H≠0}
  have hU:IsOpen U:=section_coeff_matrix_open H (realEmbed y0)
  have hpre:F⁻¹'U∈𝓝 c0:=hF (hU.mem_nhds (by rw [hF0];exact hM))
  obtain ⟨W,hWsub,hWopen,hcW⟩:=mem_nhds_iff.mp hpre
  obtain ⟨c,hcW',hc,htop⟩:=exists_real_linear_direction_in_open hp.ne_zero W hWopen ⟨c0,hcW⟩
  let N:=F c
  have hN:N∈U:=hWsub hcW'
  obtain ⟨G,hG,HG⟩:=actual_hypersurface_generic_fiber_open hp c hc htop
  let U':Set (RealCoords k):={y|MvPolynomial.eval (sectionParameters (affineSectionParameters N (realEmbed y))) H≠0}
  have hU':IsOpen U':=section_coeff_y_open H N
  have hU'ne:U'.Nonempty:=⟨y0,hN⟩
  obtain ⟨y,hyU,hyG⟩:∃ y∈U',MvPolynomial.eval (realEmbed y) G≠0:=by
    by_contra! H'
    exact hG (complexPoly_zero_of_real_open G U' hU' hU'ne H')
  obtain ⟨hS,hSc⟩:=HG (realEmbed y) hyG
  let π':=complexMatrixProjection (Fin.cons a M)
  let L:=hypersurfaceFiberLine c
  let S:={z | MvPolynomial.eval z p=0}∩L⁻¹'{realEmbed y}
  let R:=V∩(complexMatrixProjection N)⁻¹'{realEmbed y}
  have hproj:complexMatrixProjection N=L.comp π':=twistedProjectionRows_projection a M c
  have hRS:π' '' R=S:=by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨himage ▸ (show π' x∈π' '' V from ⟨x,hx.1,rfl⟩),?_⟩
      have Hx:complexMatrixProjection N x=realEmbed y:=hx.2
      rwa [hproj] at Hx
    · intro hz
      obtain ⟨x,hx,hxz⟩:=himage.symm ▸ hz.1
      refine ⟨x,⟨hx,?_⟩,hxz⟩
      change complexMatrixProjection N x=realEmbed y
      rw [hproj,LinearMap.comp_apply,hxz]
      exact hz.2
  obtain ⟨hR,hRc⟩:=projective_degree_controls_generic_affine_sections H hH N (realEmbed y) hyU
  have h:=Set.ncard_image_le (f:=π') hR
  rw [hRS,hSc] at h
  exact h.trans hRc

theorem actual_projective_lowDegree_separating {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hB:ProjectiveDegreeLE V k B) {x:ComplexCoords n} (hx:x∉V):
    ∃ p:CoordRing n,p.totalDegree≤B∧p∈vanishingIdeal V∧MvPolynomial.eval x p≠0 := by
  obtain ⟨H,hH,hdeg⟩:=hB
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin k → RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgint,hM⟩:=actual_normalization_dense n k hV hd U
    (section_coeff_matrix_open H _) ⟨M0,h0⟩
  let T:=V∩(complexMatrixProjection M)⁻¹'{complexMatrixProjection M x}
  have hTf:T.Finite:=linearNormalization_finite_fibers g M hM hgint _
  have hxT:x∉T:=fun h=>hx h.1
  obtain ⟨a,ha⟩:=exists_real_row_separating_finite hTf hxT
  let W:Fin (k+1) → RealCoords n:=Fin.cons a M
  obtain ⟨p,hp,himage⟩:=integral_extension_image_hypersurface hV hd g M hM hgint a
  refine ⟨realLinearPullback W p,(realLinearPullback_degree W p).trans
    (actual_projective_extra_image_degree H hdeg M y0 hMU a hp himage),?_ ,?_⟩
  · intro y hy
    rw [realLinearPullback_eval]
    change complexMatrixProjection (Fin.cons a M) y∈{z | MvPolynomial.eval z p=0}
    rw [←himage]
    exact ⟨y,hy,rfl⟩
  · rw [realLinearPullback_eval]
    intro h
    have h' : complexMatrixProjection W x∈(complexMatrixProjection W) '' V := by
      change complexMatrixProjection (Fin.cons a M) x∈(complexMatrixProjection (Fin.cons a M)) '' V
      rw [himage]
      exact h
    obtain ⟨y,hy,he⟩ := h'
    have hyT : y∈T := ⟨hy,by
      have H := congrArg Fin.tail he
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    have H := congrFun he 0
    change (∑ j:Fin n,(a j:ℂ)*y j) = ∑ j:Fin n,(a j:ℂ)*x j at H
    exact ha y hyT H.symm

theorem actual_projective_lowDegree_equations {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (hB:ProjectiveDegreeLE V k B):
    ∃ (m:ℕ) (P:Fin m → CoordRing n),systemZeros P=V∧∀ i,(P i).totalDegree≤B := by
  classical
  let S := {p : CoordRing n | p.totalDegree≤B∧p∈vanishingIdeal V}
  let I := Ideal.span S
  have hIV : I≤vanishingIdeal V := Ideal.span_le.mpr (fun p hp=>hp.2)
  have hzero : zeroLocus I=V := by
    apply le_antisymm
    · intro x hx
      by_contra hn
      obtain ⟨p,hp,hpV,hpx⟩ := actual_projective_lowDegree_separating hV hd hB hn
      exact hpx (hx p (Ideal.subset_span (show p∈S from ⟨hp,hpV⟩)))
    · intro x hx p hp
      exact hIV hp x hx
  obtain ⟨A,hAf,hA⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (R:=CoordRing n) (M:=CoordRing n) I)
  have hA' : (hAf.toFinset : Set (CoordRing n))⊆Submodule.span (CoordRing n) S := by
    rw [hAf.coe_toFinset]
    change A⊆(I : Set (CoordRing n))
    rw [←hA]
    exact Submodule.subset_span
  obtain ⟨F,hFS,hAF⟩ := Submodule.subset_span_finite_of_subset_span hA'
  have hspan : Ideal.span (F:Set (CoordRing n))=I := by
    apply le_antisymm
    · exact Ideal.span_mono hFS
    · change I≤Submodule.span (CoordRing n) ↑F
      rw [←hA,Submodule.span_le]
      rw [←hAf.coe_toFinset]
      exact hAF
  let P : Fin F.card → CoordRing n := fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,P,?_,fun i=>(hFS (F.equivFin.symm i).2).1⟩
  rw [←hzero,←hspan,zeroLocus_span]
  ext x
  constructor
  · intro hx p hp
    simpa [P] using hx (F.equivFin ⟨p,hp⟩)
  · intro hx i
    exact hx (P i) (F.equivFin.symm i).2

end
end R163.Actual
