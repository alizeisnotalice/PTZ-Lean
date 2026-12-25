import R163.ActualProjectiveSectionConstructible
import R163.ActualExactProjectiveProjection

/-! Actual affine homogenization and unnormalized projective cone. -/
namespace R163.Actual
open Set Ideal MvPolynomial Matrix
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def affineHomogenize {n:ℕ} (p:CoordRing n):CoordRing (n+1):=
  ∑ r ∈ Finset.range (p.totalDegree+1),
    MvPolynomial.X 0^(p.totalDegree-r) *
      MvPolynomial.rename Fin.succ (homogeneousComponent r p)

theorem affineHomogenize_homogeneous {n:ℕ} (p:CoordRing n):
    (affineHomogenize p).IsHomogeneous p.totalDegree := by
  apply IsHomogeneous.sum
  intro r hr
  have hle:r≤p.totalDegree:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have h: p.totalDegree-r+r=p.totalDegree:=Nat.sub_add_cancel hle
  have hh := (MvPolynomial.isHomogeneous_X_pow (R:=ℂ) (0:Fin (n+1)) (p.totalDegree-r)).mul
    ((homogeneousComponent_isHomogeneous r p).rename_isHomogeneous (f:=Fin.succ))
  simpa only [h] using hh

theorem affineHomogenize_eval_one {n:ℕ} (p:CoordRing n) (x:ComplexCoords n):
    MvPolynomial.eval (Fin.cons (1:ℂ) x) (affineHomogenize p)=MvPolynomial.eval x p := by
  simp only [affineHomogenize,map_sum,map_mul,map_pow,MvPolynomial.eval_X,Fin.cons_zero,
    one_pow,one_mul,MvPolynomial.eval_rename]
  change (∑ r∈Finset.range (p.totalDegree+1),
    MvPolynomial.eval x (homogeneousComponent r p))=_
  rw [←map_sum,sum_homogeneousComponent]

theorem affineHomogenize_eval_zero {n:ℕ} (p:CoordRing n) (x:ComplexCoords n):
    MvPolynomial.eval (Fin.cons (0:ℂ) x) (affineHomogenize p)=
      MvPolynomial.eval x (homogeneousComponent p.totalDegree p) := by
  simp only [affineHomogenize,map_sum,map_mul,map_pow,MvPolynomial.eval_X,Fin.cons_zero,
    MvPolynomial.eval_rename]
  rw [Finset.sum_eq_single p.totalDegree]
  · simp; rfl
  · intro r hr hne
    have hlt:r<p.totalDegree:=lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt),zero_mul]
  · simp

def ProjectiveConePred {n:ℕ} (V:Set (ComplexCoords n)) (z:ComplexCoords (n+1)):Prop:=
  ∀ (m:ℕ) (H: CoordRing (n+1)), H.IsHomogeneous m →
    (∀ x∈V,MvPolynomial.eval (Fin.cons (1:ℂ) x) H=0) → MvPolynomial.eval z H=0

theorem projective_cone_affine_iff {n:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (x:ComplexCoords n):
    ProjectiveConePred V (Fin.cons (1:ℂ) x) ↔ x∈V := by
  constructor
  · intro hx
    rw [hV]
    intro p hp
    have h:=hx p.totalDegree (affineHomogenize p) (affineHomogenize_homogeneous p)
      (by intro y hy; rw [affineHomogenize_eval_one];exact hp y hy)
    rwa [affineHomogenize_eval_one] at h
  · intro hx m H hH hzero
    exact hzero x hx

theorem homogeneous_eval_smul {n m:ℕ} {p:CoordRing n} (hp:p.IsHomogeneous m)
    (t:ℂ) (x:ComplexCoords n):
    MvPolynomial.eval (t • x) p=t^m*MvPolynomial.eval x p := by
  rw [←p.support_sum_monomial_coeff]
  simp only [map_sum,Finset.mul_sum,MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro d hd
  have he:d.sum (fun _ e=>e)=m:=by
    have h:=hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply] using h
  rw [Finsupp.prod_fintype _ _ (fun _=>pow_zero _),Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have he' : (∑ i:Fin n,d i)=m:=by
    rw [←he]; exact (Finsupp.sum_fintype d (fun (_:Fin n) e=>e) (fun _=>rfl)).symm
  rw [he'];ring

theorem linearComponentPoly_homogeneous {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k) (i:Fin k):
    (linearComponentPoly π i).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j hj
  exact MvPolynomial.isHomogeneous_C_mul_X _ _

theorem complexLinearPullback_homogeneous {n k m:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    {q:CoordRing k} (hq:q.IsHomogeneous m): (complexLinearPullback π q).IsHomogeneous m := by
  unfold complexLinearPullback
  simpa only [one_mul] using hq.aeval (linearComponentPoly π) (linearComponentPoly_homogeneous π)

def projectiveLinearLift {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k):
    ComplexCoords (n+1)→ₗ[ℂ]ComplexCoords (k+1) where
  toFun z:=Fin.cons (z 0) (π (Fin.tail z))
  map_add' x y:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact congrFun (map_add π (Fin.tail x) (Fin.tail y)) j
  map_smul' t x:=by
    funext i
    cases i using Fin.cases with
    | zero=>rfl
    | succ j=>exact congrFun (map_smul π t (Fin.tail x)) j

theorem projectiveLinearLift_cons {n k:ℕ} (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (a:ℂ) (x:ComplexCoords n):
    projectiveLinearLift π (Fin.cons a x)=Fin.cons a (π x) := rfl

theorem projective_cone_linear_image {n k:ℕ} {V:Set (ComplexCoords n)}
    (π:ComplexCoords n→ₗ[ℂ]ComplexCoords k) {z:ComplexCoords (n+1)}
    (hz:ProjectiveConePred V z):
    ProjectiveConePred (π '' V) (projectiveLinearLift π z) := by
  intro m H hH hzero
  rw [←complexLinearPullback_eval]
  apply hz m _ (complexLinearPullback_homogeneous _ hH)
  intro x hx
  rw [complexLinearPullback_eval,projectiveLinearLift_cons]
  exact hzero (π x) ⟨x,hx,rfl⟩

/-- For a genuine real monic elimination direction, the associated line
at infinity has no nonzero element in the actual projective cone. -/
theorem actual_monic_center_avoids {n:ℕ} {V:Set (ComplexCoords (n+1))}
    {p:CoordRing (n+1)} (hp:p∈vanishingIdeal V)
    (c:RealCoords (n+1)) (hc:c 0≠0)
    (htop:MvPolynomial.eval (realEmbed c) (homogeneousComponent p.totalDegree p)≠0)
    {x:ComplexCoords (n+1)} (hx:ProjectiveConePred V (Fin.cons (0:ℂ) x))
    (hπ:hypersurfaceFiberLine c x=0): x=0 := by
  have h:=hx p.totalDegree (affineHomogenize p) (affineHomogenize_homogeneous p)
    (by intro z hz; rw [affineHomogenize_eval_one];exact hp z hz)
  rw [affineHomogenize_eval_zero] at h
  have hcx:x=(x 0/(c 0:ℂ)) • realEmbed c:=by
    conv_lhs => rw [hypersurfaceFiberLine_reconstruct hc hπ]
    funext i
    cases i using Fin.cases <;> simp [Pi.smul_apply,smul_eq_mul,realEmbed,mul_comm]
  rw [hcx,homogeneous_eval_smul (homogeneousComponent_isHomogeneous p.totalDegree p)] at h
  have hscalar:(x 0/(c 0:ℂ))^p.totalDegree=0:= (mul_eq_zero.mp h).resolve_right htop
  have hzero:x 0/(c 0:ℂ)=0:=pow_eq_zero hscalar
  exact hcx.trans (by rw [hzero,zero_smul])

/-! Dense avoidance of actual projective centers by monic elimination. -/
theorem actual_projective_centers_dense (n k:ℕ) {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(k:WithBot ℕ∞))
    (U:Set (Fin k→RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty) :
    ∃ (M:Fin k→RealCoords n),M∈U∧
      ∀ x:ComplexCoords n, ProjectiveConePred V (Fin.cons 0 x) →
        complexMatrixProjection M x=0 → x=0 := by
  induction n generalizing k with
  | zero =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    have hk:k=0:=by omega
    subst k
    obtain ⟨M,hM⟩:=hne
    exact ⟨M,hM,fun x _ _=>Subsingleton.elim x 0⟩
  | succ n ih =>
    have hkn:=actual_irred_dimension_le_ambient hV hd
    by_cases hk:k=n+1
    · subst k
      obtain ⟨M,hM,hdet⟩:=dense_nonsingular_minor _root_.id Function.injective_id U hU hne
      let A:Matrix (Fin (n+1)) (Fin (n+1)) ℂ:=fun i j=>(M i j:ℂ)
      have hA : A.det≠0:=by
        have H:Complex.ofRealHom.mapMatrix (M:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)=A:=rfl
        rw [←H,←Complex.ofRealHom.map_det]
        exact fun h=>hdet (Complex.ofReal_injective (by simpa using h))
      have hAi:Function.Injective A.mulVecLin:=Matrix.mulVec_injective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det A).mpr hA.isUnit)
      refine ⟨M,hM,?_⟩
      intro x hx hMx
      apply hAi
      change complexMatrixProjection M x=complexMatrixProjection M 0
      rw [hMx,map_zero]
    · have hkle:k≤n:=by omega
      let e:Fin k→Fin n:=Fin.castLE hkle
      have hei:Function.Injective e:=Fin.castLE_injective hkle
      obtain ⟨M0,hM0,hdet⟩:=dense_nonsingular_minor (Fin.succ ∘ e) (fun i j h=>hei (Fin.ext (by have hh:=congrArg Fin.val h; simp only [Function.comp_apply,Fin.val_succ] at hh;omega))) U hU hne
      let T:Fin k→RealCoords n:=fun i j=>M0 i j.succ
      have hs:Function.Surjective (realMatrixProjection T):=real_minor_surjectivity hei T hdet
      obtain ⟨z,hz⟩:=hs (fun i=> -(M0 i 0))
      let c0:RealCoords (n+1):=Fin.cons 1 z
      let F (c:RealCoords (n+1)):Fin k→RealCoords (n+1):=fun i=>elimLiftRow c (T i)
      have hF0:F c0=M0:=by
        funext i j
        cases j using Fin.cases with
        | zero =>
          simp only [F,elimLiftRow,Fin.cons_zero,c0,Fin.cons_succ,div_one]
          exact neg_eq_iff_eq_neg.mpr (congrFun hz i)
        | succ j => rfl
      have hc0:c0 0≠0:=by simp [c0]
      have hcont:ContinuousAt F c0:=by
        apply continuousAt_pi.mpr; intro i
        apply continuousAt_pi.mpr; intro j
        cases j using Fin.cases with
        | zero =>
          simp only [F,elimLiftRow,Fin.cons_zero]
          simp_rw [←Finset.sum_div]
          exact (((continuous_finset_sum _ (fun l _ => continuous_const.mul (continuous_apply l.succ))).continuousAt).div (continuous_apply 0).continuousAt hc0).neg
        | succ j => exact continuousAt_const
      have hpre:F⁻¹'U∈𝓝 c0:=hcont (hU.mem_nhds (by rwa [hF0]))
      obtain ⟨W,hWsub,hWopen,hcW⟩:=mem_nhds_iff.mp hpre
      have hIn:(vanishingIdeal V)≠⊥:=by
        intro he
        have hVu:V=univ:=by rw [hV.1,he,MvPolynomial.zeroLocus_bot];rfl
        have hdim:complexDimension V=((n+1:ℕ):WithBot ℕ∞):=by
          rw [hVu]
          change ringKrullDim (CoordRing (n+1)⧸vanishingIdeal (univ:Set (ComplexCoords (n+1))))=_
          rw [actual_vanishingIdeal_univ,ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),actual_polynomial_krullDim]
        rw [hd] at hdim
        exact hk (by exact_mod_cast hdim)
      obtain ⟨p,hp,hp0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hIn
      obtain ⟨c,hcW',hc,htop⟩:=exists_real_linear_direction_in_open hp0 W hWopen ⟨c0,hcW⟩
      have hFc:F c∈U:=hWsub hcW'
      let W' := (hypersurfaceFiberLine c) '' V
      have hW':IsIrreducibleAlgebraic W'∧complexDimension W'=(k:WithBot ℕ∞):=
        actual_monic_projection_image hV hd hp c hc htop
      let G (M:Fin k→RealCoords n):Fin k→RealCoords (n+1):=fun i=>elimLiftRow c (M i)
      have hG:Continuous G:=by
        apply continuous_pi;intro i;apply continuous_pi;intro j
        cases j using Fin.cases with
        | zero =>
          simp only [G,elimLiftRow,Fin.cons_zero]
          exact (continuous_finset_sum _ (fun l _ => ((((continuous_apply l).comp (continuous_apply i)).mul continuous_const).div_const _))).neg
        | succ j => exact (continuous_apply j).comp (continuous_apply i)
      obtain ⟨M,hMU,hcenter⟩:=ih k hW'.1 hW'.2 (G⁻¹'U) (hG.isOpen_preimage _ hU) ⟨T,hFc⟩
      refine ⟨G M,hMU,?_⟩
      intro x hx hMx
      have hCone:=projective_cone_linear_image (hypersurfaceFiberLine c) hx
      rw [projectiveLinearLift_cons] at hCone
      have hzero:complexMatrixProjection M (hypersurfaceFiberLine c x)=0:=by
        change complexMatrixProjection (fun i=>elimLiftRow c (M i)) x=0 at hMx
        rwa [complexMatrixProjection_lift] at hMx
      exact actual_monic_center_avoids hp c (hc 0) htop hx (hcenter _ hCone hzero)


theorem actual_projective_centers_aux_closed {n:ℕ} (V:Set (ComplexCoords n)):
    IsClosed {x:ComplexCoords n | ProjectiveConePred V (Fin.cons 0 x)} := by
  have he : {x:ComplexCoords n | ProjectiveConePred V (Fin.cons 0 x)} =
      ⋂ (m:ℕ) (H:CoordRing (n+1)) (_:H.IsHomogeneous m)
        (_:∀ z∈V,MvPolynomial.eval (Fin.cons (1:ℂ) z) H=0),
        {x:ComplexCoords n | MvPolynomial.eval (Fin.cons (0:ℂ) x) H=0} := by
    ext x; simp [ProjectiveConePred]
  rw [he]
  refine isClosed_iInter (fun m=>isClosed_iInter (fun H=>isClosed_iInter (fun hH=>isClosed_iInter (fun hV=>?_))))
  have hc:Continuous (fun x:ComplexCoords n=>(Fin.cons (0:ℂ) x:ComplexCoords (n+1))):=by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero=>exact continuous_const
    | succ j=>exact continuous_apply j
  exact isClosed_eq ((MvPolynomial.continuous_eval H).comp hc) continuous_const

theorem projective_cone_smul {n:ℕ} {V:Set (ComplexCoords n)} {z:ComplexCoords (n+1)}
    (hz:ProjectiveConePred V z) (t:ℂ): ProjectiveConePred V (t • z) := by
  intro m H hH hzero
  rw [homogeneous_eval_smul hH,hz m H hH hzero,mul_zero]

theorem actual_projective_center_open {n k:ℕ} (V:Set (ComplexCoords n)):
    IsOpen {M:Fin k→RealCoords n | ∀ x:ComplexCoords n,
      ProjectiveConePred V (Fin.cons 0 x) → complexMatrixProjection M x=0 → x=0} := by
  let S:Set (ComplexCoords n):={x|ProjectiveConePred V (Fin.cons 0 x)} ∩ Metric.sphere 0 1
  have hS:IsCompact S:=(isCompact_sphere 0 1).of_isClosed_subset
    ((actual_projective_centers_aux_closed V).inter Metric.isClosed_sphere) inter_subset_right
  letI:CompactSpace S:=isCompact_iff_compactSpace.mp hS
  let T:Set ((Fin k→RealCoords n)×S):={p|complexMatrixProjection p.1 p.2.1=0}
  have hc:Continuous (fun p:(Fin k→RealCoords n)×S=>complexMatrixProjection p.1 p.2.1) := by
    apply continuous_pi
    intro i
    change Continuous (fun p:(Fin k→RealCoords n)×S=>∑ j:Fin n,(p.1 i j:ℂ)*p.2.1 j)
    apply continuous_finset_sum
    intro j _
    exact (Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst))).mul
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  have hT:IsClosed T:=isClosed_eq hc continuous_const
  have hclosed:IsClosed ((Prod.fst:(Fin k→RealCoords n)×S→(Fin k→RealCoords n)) '' T):=
    isClosedMap_fst_of_compactSpace _ hT
  convert hclosed.isOpen_compl using 1
  ext M
  change (∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x)→complexMatrixProjection M x=0→x=0) ↔ _
  constructor
  · intro H hM
    obtain ⟨⟨M',w⟩,hw,rfl⟩:=hM
    have hw0:=H w.1 w.2.1 hw
    have hs:=w.2.2
    simp [hw0] at hs
  · intro H x hx hMx
    by_contra hne
    let t:ℂ:=((‖x‖)⁻¹:ℝ)
    let w:ComplexCoords n:=t • x
    have hwcone:ProjectiveConePred V (Fin.cons 0 w):=by
      have Ht:=projective_cone_smul hx t
      have he:t • (Fin.cons (0:ℂ) x:ComplexCoords (n+1))=Fin.cons 0 w:=by
        funext j
        cases j using Fin.cases <;> simp [w,Pi.smul_apply]
      rwa [he] at Ht
    have hws:w∈Metric.sphere 0 1:=by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul]
      have hp:0<‖x‖:=norm_pos_iff.mpr hne
      have htn:‖t‖=‖x‖⁻¹:=by simp [t,abs_of_nonneg (le_of_lt hp)]
      rw [htn,inv_mul_cancel₀ (ne_of_gt hp)]
    let wS:S:=⟨w,⟨hwcone,hws⟩⟩
    apply H
    refine ⟨(M,wS),?_,rfl⟩
    change complexMatrixProjection M (t • x)=0
    rw [map_smul,hMx,smul_zero]

theorem actual_projective_section_affine_eq {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (M:Fin k→RealCoords n)
    (hM:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0)
    (y:ComplexCoords k):
    projectiveSection V (affineSectionParameters M y)=
      (fun x:ComplexCoords n=>Fin.cons (1:ℂ) x) '' (V∩(complexMatrixProjection M)⁻¹'{y}) := by
  ext z
  constructor
  · intro hz
    have hz0:z 0≠0:=by
      intro hzero
      have he:z=Fin.cons (0:ℂ) (Fin.tail z):=by rw [←hzero];exact (Fin.cons_self_tail z).symm
      have hCone:ProjectiveConePred V (Fin.cons (0:ℂ) (Fin.tail z)):=he ▸ hz.1.2
      have hkernel:complexMatrixProjection M (Fin.tail z)=0:=by
        funext i
        have h:=hz.2 i
        rw [he,Fin.sum_univ_succ] at h
        simpa [affineSectionParameters,realEmbed,complexMatrixProjection] using h
      have htail:=hM _ hCone hkernel
      have hnz: z=0:=by rw [he,htail];funext i;cases i using Fin.cases <;> rfl
      exact normalized_projective_nonzero hz.1.1 hnz
    have hz1:z 0=1:=by
      obtain ⟨i,hi,hiz⟩:=hz.1.1
      have he:i=0:=by
        by_contra hn; exact hz0 (hiz 0 (Fin.pos_iff_ne_zero.mpr hn))
      rwa [he] at hi
    have he:z=Fin.cons (1:ℂ) (Fin.tail z):=by rw [←hz1];exact (Fin.cons_self_tail z).symm
    have hCone:ProjectiveConePred V (Fin.cons (1:ℂ) (Fin.tail z)):=he ▸ hz.1.2
    refine ⟨Fin.tail z,⟨(projective_cone_affine_iff hV _).mp hCone,?_⟩,he.symm⟩
    change complexMatrixProjection M (Fin.tail z)=y
    funext i
    have h:=hz.2 i
    rw [he,Fin.sum_univ_succ] at h
    simp only [affineSectionParameters,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_one] at h
    change (∑ j:Fin n,(M i j:ℂ)*Fin.tail z j)=y i
    change -y i + (∑ j:Fin n,(M i j:ℂ)*Fin.tail z j)=0 at h
    linear_combination h
  · rintro ⟨x,hx,rfl⟩
    refine ⟨affine_embedding_projectiveClosure hx.1,?_⟩
    intro i
    rw [Fin.sum_univ_succ]
    simp only [affineSectionParameters,Fin.cons_zero,Fin.cons_succ,neg_mul,mul_one]
    have H:=congrFun (show complexMatrixProjection M x=y from hx.2) i
    change -y i + (∑ j:Fin n,(M i j:ℂ)*x j)=0
    change (∑ j:Fin n,(M i j:ℂ)*x j)=y i at H
    linear_combination H

end
end R163.Actual
