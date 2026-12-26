import R157.VectorTorusChartBasis
import R157.ActualFullMask
namespace R157
open Set Filter MeasureTheory Finset Function UnitAddTorus
open scoped ENNReal Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1300000
variable {d m:ℕ}
abbrev TorusMaskData (d m:ℕ):=ActualMaskData (E:=VChannel m) (torusVol d)
def maskGeneratorChart (P:TorusMaskData d m)(β:Fin m):VectorTorusChart d m:=
  actualFullMaskOp P (channelAtom d m ((0,0),β))

lemma mask_atom_ae (P:TorusMaskData d m)(v:MultiIndex d m):
    actualFullMaskOp P (channelAtom d m v)=ᵐ[torusChartVolume d]
      fun z=>∑j∈Finset.Icc 0 P.l,
        if z.1=v.1.1+(j:ℤ) then mFourier v.1.2 ((P.τ^[j]) z.2)•
            (P.b j z.2 (channelBasis m v.2)) else 0:=by
  have H:∀ᵐz∂torusChartVolume d,∀j∈Finset.Icc 0 P.l,
    channelAtom d m v (maskShift P.τ j z)=
      torusChartAtomFun d v.1 (maskShift P.τ j z)•channelBasis m v.2:=
    (Filter.eventually_all_finset _).2 (fun j _=>
      (maskShift_preserving P.τ P.hτ j).quasiMeasurePreserving.ae_eq_comp
        (channelAtom_ae d m v))
  refine (fullMask_ae P (channelAtom d m v)).trans ?_
  filter_upwards [H] with z hz
  apply Finset.sum_congr rfl
  intro j hj
  change (P.b j z.2) (channelAtom d m v (maskShift P.τ j z)) = _
  rw [hz j hj,torusChartAtomFun,maskShift]
  have h:z.1-(j:ℤ)=v.1.1↔z.1=v.1.1+(j:ℤ):=by omega
  by_cases hS:z.1=v.1.1+(j:ℤ)
  · rw [if_pos (h.mpr hS),if_pos hS,map_smul]
  · rw [if_neg (fun hh=>hS (h.mp hh)),if_neg hS,zero_smul,map_zero]

lemma maskGeneratorChart_ae (P:TorusMaskData d m)(β:Fin m):
    maskGeneratorChart P β=ᵐ[torusChartVolume d] fun z=>
      if 0≤z.1∧z.1≤(P.l:ℤ) then P.b z.1.toNat z.2 (channelBasis m β) else 0:=by
  unfold maskGeneratorChart
  refine (mask_atom_ae P ((0,0),β)).trans ?_
  filter_upwards [] with z
  simp only [Prod.fst,Prod.snd,zero_add,mFourier_zero,ContinuousMap.one_apply,one_smul]
  by_cases hz:0≤z.1∧z.1≤(P.l:ℤ)
  · have hN:(z.1.toNat:ℤ)=z.1:=Int.toNat_of_nonneg hz.1
    have hj:z.1.toNat∈Finset.Icc 0 P.l:=Finset.mem_Icc.mpr ⟨Nat.zero_le _,by omega⟩
    rw [if_pos hz,Finset.sum_eq_single z.1.toNat]
    · rw [if_pos hN.symm]
    · intro j hj' hne
      rw [if_neg]
      intro h
      apply hne
      omega
    · exact fun h=>False.elim (h hj)
  · rw [if_neg hz,Finset.sum_eq_zero]
    intro j hj
    rw [if_neg]
    intro hh
    apply hz
    have H:=Finset.mem_Icc.mp hj
    omega

lemma integer_mask_atom_ae (P:TorusMaskData (d+1) m)
    (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)
    (hτ:P.τ=torusMatrix M.transpose)(v:MultiIndex (d+1) m):
    actualFullMaskOp P (channelAtom (d+1) m v)=ᵐ[torusChartVolume (d+1)]
      fun z=>∑j∈Finset.Icc 0 P.l,
        if z.1=v.1.1+(j:ℤ) then mFourier ((integerFreq M)^[j] v.1.2) z.2•
          (P.b j z.2 (channelBasis m v.2)) else 0:=by
  refine (mask_atom_ae P v).trans ?_
  have hIter:∀j:ℕ,∀k:ZVec (d+1),∀u:Torus (d+1),
      mFourier k ((P.τ^[j]) u)=mFourier ((integerFreq M)^[j] k) u:=by
    rw [hτ]
    intro j k u
    induction j generalizing k u with
    |zero=>rfl
    |succ j ih=>
      rw [Function.iterate_succ_apply',torusMatrix_character A M hA,ih,Function.iterate_succ_apply]
  filter_upwards [] with z
  apply Finset.sum_congr rfl
  intro j hj
  rw [hIter]
end
end R157
