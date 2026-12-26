import R157.TorusOrbitErasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import R157.SimpleMaskReceivers
import R157.PhysicalMaskBudget
namespace R157
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
open Set Filter MeasureTheory Finset Function UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d m:ℕ}

lemma simple_erase_small (C:ℝ)(hC:0≤C){ε:ℝ}(hε:0<ε)
    (g:Torus (d+1)→ₛ ChannelEnd m)(hB:simpleNormBound g≤C)
    (S:Set (Torus (d+1)))(hS:MeasurableSet S)
    (hMeas:torusVol (d+1) S<(ENNReal.ofReal (ε/(2*(C+1))))^2):
    eLpNorm (⇑g-⇑(simpleErase g S hS)) 2 (torusVol (d+1))<ENNReal.ofReal (ε/2):=by
  let ρ:=ENNReal.ofReal (ε/(2*(C+1)))
  have hρ:0<ρ:=ENNReal.ofReal_pos.mpr (by positivity)
  have hEq:⇑(simpleErase g S hS)=Sᶜ.indicator (⇑g):=funext (simpleErase_apply g S hS)
  rw [hEq]
  refine (simple_erase_cost g S hS).trans_lt ?_
  have hPow:(torusVol (d+1) S)^((1:ℝ)/2)≤ρ:=by
    refine (ENNReal.rpow_le_rpow hMeas.le (by norm_num:0≤(1:ℝ)/2)).trans_eq ?_
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num <;> rfl
  have hLe:ENNReal.ofReal (simpleNormBound g)*(torusVol (d+1) S)^((1:ℝ)/2)≤ENNReal.ofReal C*ρ:=
    mul_le_mul' (ENNReal.ofReal_le_ofReal hB) hPow
  refine hLe.trans_lt ?_
  unfold ρ
  rw [←ENNReal.ofReal_mul hC]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
  rw [←mul_div_assoc,div_lt_iff₀ (by positivity:0<2*(C+1))]
  nlinarith

lemma actualFullMask_zeroLevel (P:TorusMaskData d m)(h:P.l=0):
    actualFullMaskOp P=actualZeroMask P:=by
  unfold actualFullMaskOp
  rw [h,show Finset.Icc 0 0=({0}:Finset ℕ) by ext j;simp,Finset.sum_singleton,actual_zero_term_eq]

/-- Full constructive bounded mask approximation: actual pointwise
invertible finite zero mask, one actual common small erasure for all
positive masks, literal finite nilpotent geometric-series inverse.
Every prescribed mask up to level l is approximated in operator-valued
L². This is the matrix part of the source Theorem 5.1. -/
theorem actual_finite_torus_mask_approx (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A)(l:ℕ)
    (a:ℕ→Torus (d+1)→ChannelEnd m)(hL:∀j,MemLp (a j) 2 (torusVol (d+1)))
    {ε:ℝ}(hε:0<ε):
    ∃P:TorusMaskData (d+1) m,P.τ=torusMatrix M.transpose∧P.l=l∧
      (∀j,Measurable (P.b j))∧
      (∀j∈Finset.Icc 0 l,eLpNorm (P.b j-a j) 2 (torusVol (d+1))<ENNReal.ofReal ε)∧
      IsUnit (actualFullMaskOp P):=by
  classical
  let μ:=torusVol (d+1)
  let τ:=torusMatrix M.transpose
  have hτ:MeasurePreserving τ μ μ:=torusMatrix_preserving (adjointAut A) M.transpose (integerCompatible_adjoint A M hA)
  obtain ⟨g0,hg0,hE0⟩:=actual_invertible_simple_mask_approx (hL 0) (ε:=ε/2) (by positivity)
  choose g hE using fun j=>actual_simple_approx (hL j) (ε:=ε/2) (by positivity)
  let C:=∑j∈Finset.Icc 1 l,simpleNormBound (g j)
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>simpleNormBound_nonneg _)
  let ρ:=ENNReal.ofReal (ε/(2*(C+1)))
  have hρ:0<ρ:=by unfold ρ;exact ENNReal.ofReal_pos.mpr (by positivity)
  let η:=ρ^2
  have hη:0<η:=ENNReal.pow_pos hρ _
  have hExist:∃q:ℕ,∃S:Set (Torus (d+1)),MeasurableSet S∧μ S<η∧
      (0<l→∀x,∃s:ℕ,l≤s∧s<l+q∧∀ i : ℕ, s - l + 1 ≤ i → i ≤ s → (τ^[i]) x∈S):=by
    by_cases hl:0<l
    · obtain ⟨q,hq,S,hS,hSmall,hBlock⟩:=actual_integer_torus_erasure A M hA hexp hl hη
      exact ⟨q,S,hS,hSmall,fun _=>hBlock⟩
    · exact ⟨1,∅,MeasurableSet.empty,by rwa [measure_empty],fun h=>False.elim (hl h)⟩
  obtain ⟨q,S,hS,hSmall,hBlock⟩:=hExist
  let b:ℕ→Torus (d+1)→ₛ ChannelEnd m:=fun j=>if j=0 then g0 else simpleErase (g j) S hS
  let P:TorusMaskData (d+1) m:={
    τ:=τ
    hτ:=hτ
    l:=l
    b:=fun j=>b j
    hMe:=fun j=>(b j).measurable.aestronglyMeasurable
    C:=fun j=>simpleNormBound (b j)
    hC:=fun j=>simpleNormBound_nonneg (b j)
    hBound:=fun j=>Eventually.of_forall (simpleNormBound_bound (b j)) }
  have hb0:b 0=g0:=by simp [b]
  have hErr:∀j∈Finset.Icc 0 l,eLpNorm (P.b j-a j) 2 μ<ENNReal.ofReal ε:=by
    intro j hj
    by_cases hj0:j=0
    · subst j
      change eLpNorm (⇑(b 0)-a 0) 2 μ<_
      rw [hb0,←eLpNorm_neg,neg_sub]
      exact hE0.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
    · have hj1:j∈Finset.Icc 1 l:=by rw [Finset.mem_Icc] at *;omega
      have hCb:simpleNormBound (g j)≤C:=by
        unfold C
        exact Finset.single_le_sum (f:=fun k=>simpleNormBound (g k))
          (fun k _=>simpleNormBound_nonneg (g k)) hj1
      have hbJ:b j=simpleErase (g j) S hS:=by simp [b,hj0]
      have hCut:=simple_erase_small C hC hε (g j) hCb S hS hSmall
      change eLpNorm (⇑(b j)-a j) 2 μ<_
      rw [hbJ,←eLpNorm_neg,neg_sub,
        show a j-⇑(simpleErase (g j) S hS)=(a j-⇑(g j))+(⇑(g j)-⇑(simpleErase (g j) S hS)) by abel]
      refine (eLpNorm_add_le (by norm_num:1≤(2:ℝ≥0∞))).trans_lt ?_
      have H:=ENNReal.add_lt_add (hE j) hCut
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),show ε/2+ε/2=ε by ring] at H
      exact H
  let c:=simpleUnitInverse g0
  have hc:∀x,‖c x‖≤simpleNormBound c:=simpleNormBound_bound c
  have hci:∀x,∀v:VChannel m,c x (P.b 0 x v)=v:=by
    intro x v
    change c x (b 0 x v)=v
    rw [hb0,←ContinuousLinearMap.mul_apply,simpleUnitInverse_mul g0 hg0]
    rfl
  have hic:∀x,∀v:VChannel m,P.b 0 x (c x v)=v:=by
    intro x v
    change b 0 x (c x v)=v
    rw [hb0,←ContinuousLinearMap.mul_apply,mul_simpleUnitInverse g0 hg0]
    rfl
  refine ⟨P,rfl,rfl,(fun j=>(b j).measurable),hErr,?_⟩
  by_cases hl:0<l
  · let Q:TorusMaskData (d+1) m:={
      τ:=τ
      hτ:=hτ
      l:=l
      b:=fun j x=>c x*P.b j x
      hMe:=fun j=>(c.measurable.mul (b j).measurable).aestronglyMeasurable
      C:=fun j=>simpleNormBound c*P.C j
      hC:=fun j=>mul_nonneg (simpleNormBound_nonneg c) (P.hC j)
      hBound:=fun j=>Eventually.of_forall (fun x=>(norm_mul_le _ _).trans
        (mul_le_mul (hc x) (simpleNormBound_bound (b j) x) (norm_nonneg _) (simpleNormBound_nonneg c))) }
    have hMul:∀j,1≤j→j≤P.l→∀x,P.b 0 x*Q.b j x=P.b j x:=by
      intro j h1 h2 x
      apply ContinuousLinearMap.ext
      intro v
      change P.b 0 x (c x (P.b j x v))=P.b j x v
      exact hic x _
    have hZero:∀j,1≤j→j≤Q.l→∀x∈S,Q.b j x=0:=by
      intro j h1 h2 x hx
      change c x*b j x=0
      have hj:j≠0:=by omega
      have hbJ:b j=simpleErase (g j) S hS:=by simp [b,hj]
      rw [hbJ,simpleErase_zero (g j) S hS hx,mul_zero]
    exact actualFullMask_isUnit P Q rfl rfl hMul c c.measurable.aestronglyMeasurable
      (simpleNormBound_nonneg c) (Eventually.of_forall hc) hci hic q hl S hZero (hBlock hl)
  · have h0:l=0:=Nat.eq_zero_of_not_pos hl
    rw [actualFullMask_zeroLevel P h0]
    exact actualZeroMask_isUnit P c c.measurable.aestronglyMeasurable (simpleNormBound_nonneg c)
      (Eventually.of_forall hc) hci hic
end
end R157
