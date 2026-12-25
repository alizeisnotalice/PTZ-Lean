import R163.ActualRegularProjection

/-! Compactness of actual finite tuples of affine-section witnesses at a
projective center avoiding infinity. No analytic branch or fiber cardinality
assertion is assumed in the compactness receiver. -/
namespace R163.Actual
open Set Ideal MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_cone_closed {n:ℕ} (V:Set (ComplexCoords n)):
    IsClosed {z:ComplexCoords (n+1)|ProjectiveConePred V z} := by
  have he:{z:ComplexCoords (n+1)|ProjectiveConePred V z}=
      ⋂ (m:ℕ) (H:CoordRing (n+1)) (_:H.IsHomogeneous m)
        (_:∀ x∈V,MvPolynomial.eval (Fin.cons (1:ℂ) x) H=0),
        {z:ComplexCoords (n+1)|MvPolynomial.eval z H=0}:=by
    ext z;simp [ProjectiveConePred]
  rw [he]
  refine isClosed_iInter (fun m=>isClosed_iInter (fun H=>isClosed_iInter (fun _=>isClosed_iInter (fun _=>?_))))
  exact isClosed_eq (MvPolynomial.continuous_eval _) continuous_const

theorem actual_algebraic_closed {n:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V):IsClosed V := by
  rw [hV]
  change IsClosed {x:ComplexCoords n|∀ p∈(vanishingIdeal V:Set (CoordRing n)),MvPolynomial.eval x p=0}
  rw [show {x:ComplexCoords n|∀ p∈(vanishingIdeal V:Set (CoordRing n)),MvPolynomial.eval x p=0} =
    ⋂ p:CoordRing n,⋂ (_:p∈vanishingIdeal V),{x:ComplexCoords n|MvPolynomial.eval x p=0} from by ext x;simp]
  exact isClosed_iInter (fun p=>isClosed_iInter (fun _=>isClosed_eq (MvPolynomial.continuous_eval _) continuous_const))

def unitVec {n:ℕ} (x:ComplexCoords n):ComplexCoords n:=((‖x‖⁻¹:ℝ):ℂ) • x

theorem unitVec_norm {n:ℕ} {x:ComplexCoords n} (hx:x≠0):‖unitVec x‖=1 := by
  have hp:0<‖x‖:=norm_pos_iff.mpr hx
  rw [unitVec,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ (ne_of_gt hp)]

theorem actual_section_tuple_subsequence {n k r:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsAlgebraic V) (M:Fin k → RealCoords n) (y:ComplexCoords k)
    (hcenter:∀ x:ComplexCoords n,ProjectiveConePred V (Fin.cons 0 x) →
      complexMatrixProjection M x=0 → x=0)
    (C:ℕ → (Fin k → ComplexCoords (n+1)))
    (hClim:Tendsto C atTop (𝓝 (affineSectionParameters M y)))
    (x:ℕ → Fin r → ComplexCoords n)
    (hx:∀ l i,x l i∈affineComplexSection V (C l)):
    ∃ (z:Fin r → ComplexCoords n) (φ:ℕ → ℕ),StrictMono φ ∧
      (∀ i,Tendsto (fun l=>x (φ l) i) atTop (𝓝 (z i))) ∧
      ∀ i,z i∈V∩(complexMatrixProjection M)⁻¹'{y} := by
  let U (l:ℕ) (i:Fin r):ComplexCoords (n+1):=unitVec (Fin.cons (1:ℂ) (x l i))
  have hxnorm:∀ l i,(Fin.cons (1:ℂ) (x l i):ComplexCoords (n+1))≠0:=by
    intro l i he
    exact (one_ne_zero : (1:ℂ)≠0) (congrFun he 0)
  let S:Set (Fin r → ComplexCoords (n+1)):=Set.pi univ (fun _=>Metric.sphere 0 1)
  have hS:IsCompact S:=isCompact_univ_pi (fun _=>isCompact_sphere _ _)
  have hUS:∀ l,U l∈S:=by
    intro l i _
    rw [Metric.mem_sphere,dist_zero_right]
    exact unitVec_norm (hxnorm l i)
  obtain ⟨u,huS,φ,hφ,hlim⟩:=hS.tendsto_subseq hUS
  have hUi:∀ i,Tendsto (fun l=>U (φ l) i) atTop (𝓝 (u i)):=fun i=>
    (tendsto_pi_nhds.mp hlim) i
  have hC':Tendsto (C∘φ) atTop (𝓝 (affineSectionParameters M y)):=hClim.comp hφ.tendsto_atTop
  have hCone:∀ i,ProjectiveConePred V (u i):=by
    intro i
    apply (actual_cone_closed V).mem_of_tendsto (hUi i)
    apply Eventually.of_forall
    intro l
    exact projective_cone_smul ((projective_cone_affine_iff hV _).mpr (hx (φ l) i).1) _
  have hSec:∀ i j,∑ a:Fin (n+1),affineSectionParameters M y j a*u i a=0:=by
    intro i j
    have ht:Tendsto (fun l=>∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a) atTop
        (𝓝 (∑ a:Fin (n+1),affineSectionParameters M y j a*u i a)):=by
      apply tendsto_finset_sum
      intro a ha
      exact (((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC') j)) a)).mul
        ((tendsto_pi_nhds.mp (hUi i)) a)
    have hz:∀ l,(∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a)=0:=by
      intro l
      let t:ℂ:=((‖(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1))‖⁻¹:ℝ):ℂ)
      have he:(∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a)=
          t*(∑ a:Fin (n+1),C (φ l) j a*(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1)) a):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        change C (φ l) j a*(t*(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1)) a)=_
        ring
      rw [he,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,mul_one]
      rw [(hx (φ l) i).2 j,mul_zero]
    have ht0:Tendsto (fun l=>∑ a:Fin (n+1),C (φ l) j a*U (φ l) i a) atTop (𝓝 (0:ℂ)):=by
      simp_rw [hz];exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  have hu0:∀ i,u i 0≠0:=by
    intro i he
    have heu:u i=Fin.cons (0:ℂ) (Fin.tail (u i)):=by rw [←he];exact (Fin.cons_self_tail _).symm
    have hk:complexMatrixProjection M (Fin.tail (u i))=0:=by
      funext j
      have H:=hSec i j
      rw [heu,Fin.sum_univ_succ] at H
      simpa [affineSectionParameters,complexMatrixProjection,realEmbed] using H
    have htail:=hcenter _ (heu ▸ hCone i) hk
    have huZ:u i=0:=by rw [heu,htail];funext j;cases j using Fin.cases <;> rfl
    have h:=huS i (mem_univ _)
    simp [huZ] at h
  let z (i:Fin r):ComplexCoords n:=fun j=>u i j.succ/(u i 0)
  have hzlim:∀ i,Tendsto (fun l=>x (φ l) i) atTop (𝓝 (z i)):=by
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hr:Tendsto (fun l=>U (φ l) i j.succ/U (φ l) i 0) atTop (𝓝 (z i j)):=
      ((tendsto_pi_nhds.mp (hUi i)) j.succ).div ((tendsto_pi_nhds.mp (hUi i)) 0) (hu0 i)
    have he:∀ l,U (φ l) i j.succ/U (φ l) i 0=x (φ l) i j:=by
      intro l
      let t:ℂ:=((‖(Fin.cons (1:ℂ) (x (φ l) i):ComplexCoords (n+1))‖⁻¹:ℝ):ℂ)
      have ht:t≠0:=by unfold t;exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr (hxnorm (φ l) i))
      change (t*x (φ l) i j)/(t*1)=x (φ l) i j
      rw [mul_one,mul_div_cancel_left₀ _ ht]
    simpa only [he] using hr
  refine ⟨z,φ,hφ,hzlim,?_⟩
  intro i
  have hzV:z i∈V:=(actual_algebraic_closed hV).mem_of_tendsto (hzlim i) (Eventually.of_forall (fun l=>(hx (φ l) i).1))
  refine ⟨hzV,?_⟩
  change complexMatrixProjection M (z i)=y
  funext j
  have H:=hSec i j
  rw [Fin.sum_univ_succ] at H
  simp only [affineSectionParameters,Fin.cons_zero,Fin.cons_succ] at H
  change (∑ a:Fin n,(M j a:ℂ)*(u i a.succ/u i 0))=y j
  have he:(∑ a:Fin n,(M j a:ℂ)*(u i a.succ/u i 0))=
      (∑ a:Fin n,(M j a:ℂ)*u i a.succ)/u i 0:=by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he,div_eq_iff (hu0 i)]
  change -(y j)*u i 0 + ∑ a:Fin n,(M j a:ℂ)*u i a.succ=0 at H
  linear_combination H

theorem actual_regular_section_limit_injective {n k r:ℕ} {V:Set (ComplexCoords n)}
    (M:Fin k → RealCoords n) (y:ComplexCoords k) (P:Fin n → CoordRing (k+1))
    (hP:∀ z∈V,∀ j:Fin n,MvPolynomial.eval (Fin.cons (z j) (complexMatrixProjection M z)) (P j)=0)
    (hreg:∀ z∈V,complexMatrixProjection M z=y → ∀ j:Fin n,
      MvPolynomial.eval (Fin.cons (z j) y) (MvPolynomial.pderiv 0 (P j))≠0)
    (C:ℕ → (Fin k → ComplexCoords (n+1)))
    (hClim:Tendsto C atTop (𝓝 (affineSectionParameters M y)))
    (x:ℕ → Fin r → ComplexCoords n)
    (hx:∀ l i,x l i∈affineComplexSection V (C l)) (hinj:∀ l,Function.Injective (x l))
    (z:Fin r → ComplexCoords n)
    (hzlim:∀ i,Tendsto (fun l=>x l i) atTop (𝓝 (z i)))
    (hz:∀ i,z i∈V∩(complexMatrixProjection M)⁻¹'{y}):
    Function.Injective z := by
  intro i j hij
  by_cases he:i=j
  · exact he
  exfalso
  let D (l:ℕ):ComplexCoords n:=x l i-x l j
  have hD:∀ l,D l≠0:=fun l h=>he (hinj l (sub_eq_zero.mp h))
  let U (l:ℕ):ComplexCoords n:=unitVec (D l)
  have hU:∀ l,U l∈Metric.sphere (0:ComplexCoords n) 1:=by
    intro l
    rw [Metric.mem_sphere,dist_zero_right]
    exact unitVec_norm (hD l)
  obtain ⟨u,hu,φ,hφ,hulim⟩:=(isCompact_sphere (0:ComplexCoords n) 1).tendsto_subseq hU
  have hC':Tendsto (C∘φ) atTop (𝓝 (affineSectionParameters M y)):=hClim.comp hφ.tendsto_atTop
  have hker:complexMatrixProjection M u=0:=by
    funext a
    have hlim:Tendsto (fun l=>∑ b:Fin n,C (φ l) a b.succ*U (φ l) b) atTop
        (𝓝 (∑ b:Fin n,(M a b:ℂ)*u b)):=by
      apply tendsto_finset_sum
      intro b _
      have hC'':Tendsto (fun l=>C (φ l) a b.succ) atTop (𝓝 (M a b:ℂ)):=
        (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hC') a)) b.succ
      exact hC''.mul ((tendsto_pi_nhds.mp hulim) b)
    have hZero:∀ l,(∑ b:Fin n,C (φ l) a b.succ*U (φ l) b)=0:=by
      intro l
      have h1:=(hx (φ l) i).2 a
      have h2:=(hx (φ l) j).2 a
      have hEq:(∑ b:Fin n,C (φ l) a b.succ*D (φ l) b)=0:=by
        simp only [D,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
        linear_combination h1-h2
      let t:ℂ:=((‖D (φ l)‖⁻¹:ℝ):ℂ)
      have heq:(∑ b:Fin n,C (φ l) a b.succ*U (φ l) b)=
          t*(∑ b:Fin n,C (φ l) a b.succ*D (φ l) b):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        change C (φ l) a b.succ*(t*D (φ l) b)=_
        ring
      rw [heq,hEq,mul_zero]
    have hlim0:Tendsto (fun l=>∑ b:Fin n,C (φ l) a b.succ*U (φ l) b) atTop (𝓝 (0:ℂ)):=by
      simp_rw [hZero];exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hlim0
  have hu0:u=0:=actual_regular_projection_no_kernel_secant M P hP (z i)
    (fun b=>by have H:=hreg (z i) (hz i).1 (hz i).2 b; rwa [show complexMatrixProjection M (z i)=y from (hz i).2])
    (fun l=>x (φ l) i) (fun l=>x (φ l) j)
    (fun l=>(hx (φ l) i).1) (fun l=>(hx (φ l) j).1)
    ((hzlim i).comp hφ.tendsto_atTop) (hij.symm ▸ ((hzlim j).comp hφ.tendsto_atTop))
    (fun l=>((‖D (φ l)‖⁻¹:ℝ):ℂ)) u hulim hker
  simp [hu0] at hu

end
end R163.Actual
