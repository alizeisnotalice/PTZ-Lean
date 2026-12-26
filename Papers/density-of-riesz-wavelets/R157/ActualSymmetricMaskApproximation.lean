import R157.RealMaskTupleSymmetry
namespace R157
local infixr:25 " →ₛ " => MeasureTheory.SimpleFunc
open Set Filter MeasureTheory Finset Function UnitAddTorus
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d m:ℕ}

/-- Actual invertible-mask construction respecting reflection and
complex coefficient conjugation, for real physical tuples. -/
theorem actual_finite_symmetric_torus_mask_approx (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(hexp:Expansive A)(l:ℕ)
    (a:ℕ→Torus (d+1)→ChannelEnd m)(hL:∀j,MemLp (a j) 2 (torusVol (d+1)))
    (hSym:∀j,∀ᵐu∂torusVol (d+1),a j (-u)=channelEndConj m (a j u))
    {ε:ℝ}(hε:0<ε):
    ∃P:TorusMaskData (d+1) m,P.τ=torusMatrix M.transpose ∧ P.l=l ∧ 
      (∀j,Measurable (P.b j)) ∧ (∀j u,P.b j (-u)=channelEndConj m (P.b j u)) ∧ 
      (∀j∈Finset.Icc 0 l,eLpNorm (P.b j-a j) 2 (torusVol (d+1))<ENNReal.ofReal ε) ∧ 
      IsUnit (actualFullMaskOp P):=by
  classical
  let μ:=torusVol (d+1)
  let τ:=torusMatrix M.transpose
  have hτ:MeasurePreserving τ μ μ:=torusMatrix_preserving (adjointAut A) M.transpose (integerCompatible_adjoint A M hA)
  obtain ⟨g0,hg0Sym,hg0,hE0⟩:=actual_symmetric_invertible_simple_channel_mask
    (fun u:Torus (d+1)=>-u) (torus_neg_preserving (d+1)) neg_neg (hL 0) (hSym 0) (ε:=ε/2) (by positivity)
  choose g hgSym hE using fun j=>actual_equivariant_simple_mask_approx
    (fun u:Torus (d+1)=>-u) (torus_neg_preserving (d+1)) neg_neg (channelEndConj m)
    conjugatedChannelEnd_involutive (hL j) (hSym j) (ε:=ε/2) (by positivity)
  let C:=∑j∈Finset.Icc 1 l,simpleNormBound (g j)
  have hC:0 ≤ C:=Finset.sum_nonneg (fun _ _=>simpleNormBound_nonneg _)
  let ρ:=ENNReal.ofReal (ε/(2*(C+1)))
  have hρ:0<ρ:=by unfold ρ;exact ENNReal.ofReal_pos.mpr (by positivity)
  let η:=ρ^2
  have hη:0<η:=ENNReal.pow_pos hρ _
  have hExist:∃q:ℕ,∃S:Set (Torus (d+1)),MeasurableSet S ∧ μ S<η ∧ (∀x,-x∈S ↔ x∈S) ∧ 
      (0<l→∀x,∃s:ℕ,l ≤ s ∧ s<l+q ∧ ∀ i : ℕ, s - l + 1  ≤  i → i  ≤  s → (τ^[i]) x∈S):=by
    by_cases hl:0<l
    · obtain ⟨q,hq,S,hS,hSmall,hSymS,hBlock⟩:=actual_integer_torus_symmetric_erasure A M hA hexp hl hη
      exact ⟨q,S,hS,hSmall,hSymS,fun _=>hBlock⟩
    · exact ⟨1,∅,MeasurableSet.empty,by rwa [measure_empty],(fun _=>by simp),fun h=>False.elim (hl h)⟩
  obtain ⟨q,S,hS,hSmall,hSymS,hBlock⟩:=hExist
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
      have hCb:simpleNormBound (g j) ≤ C:=by
        unfold C
        exact Finset.single_le_sum (f:=fun k=>simpleNormBound (g k))
          (fun k _=>simpleNormBound_nonneg (g k)) hj1
      have hbJ:b j=simpleErase (g j) S hS:=by simp [b,hj0]
      have hCut:=simple_erase_small C hC hε (g j) hCb S hS hSmall
      change eLpNorm (⇑(b j)-a j) 2 μ<_
      rw [hbJ,←eLpNorm_neg,neg_sub,
        show a j-⇑(simpleErase (g j) S hS)=(a j-⇑(g j))+(⇑(g j)-⇑(simpleErase (g j) S hS)) by abel]
      refine (eLpNorm_add_le (by norm_num:1 ≤ (2:ℝ≥0∞))).trans_lt ?_
      have H:=ENNReal.add_lt_add (hE j) hCut
      rw [←ENNReal.ofReal_add (by positivity) (by positivity),show ε/2+ε/2=ε by ring] at H
      exact H
  let c:=simpleUnitInverse g0
  have hc:∀x,‖c x‖ ≤ simpleNormBound c:=simpleNormBound_bound c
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
  have hSymP:∀j u,P.b j (-u)=channelEndConj m (P.b j u):=by
    intro j u
    by_cases hj:j=0
    · subst j
      change b 0 (-u)=channelEndConj m (b 0 u)
      rw [hb0,hg0Sym]
    · change b j (-u)=channelEndConj m (b j u)
      simp only [b,if_neg hj,simpleErase_apply]
      by_cases hu:u∈S
      · have hu':-u∈S:=(hSymS u).2 hu
        simp [hu,hu']
      · have hu':-u∉S:=fun H=>hu ((hSymS u).1 H)
        simp [hu,hu',hgSym]
  refine ⟨P,rfl,rfl,(fun j=>(b j).measurable),hSymP,hErr,?_⟩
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
    have hMul:∀j,1 ≤ j→j ≤ P.l→∀x,P.b 0 x*Q.b j x=P.b j x:=by
      intro j h1 h2 x
      apply ContinuousLinearMap.ext
      intro v
      change P.b 0 x (c x (P.b j x v))=P.b j x v
      exact hic x _
    have hZero:∀j,1 ≤ j→j ≤ Q.l→∀x∈S,Q.b j x=0:=by
      intro j h1 h2 x hx
      change c x*b j x=0
      have hj:j ≠ 0:=by omega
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
