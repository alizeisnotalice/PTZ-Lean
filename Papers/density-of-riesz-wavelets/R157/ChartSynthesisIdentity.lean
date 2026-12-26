import R157.ActualNilpotentData
import R157.ChartBasis
import R157.ActualFrequencyCuts
namespace R157
open Set Filter MeasureTheory Real UnitAddTorus Finset
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}{D:DilationData d}{T:TileData D}

lemma scaleAmp_add (D:DilationData d)(j k:ℤ):
    scaleAmp D (j+k)=scaleAmp D j*scaleAmp D k:=by
  unfold scaleAmp
  rw [zpow_add₀ (detAbs_pos _).ne',Real.sqrt_mul (zpow_nonneg (detAbs_pos _).le _)]

def affineFrequencyFun (D:DilationData d)(f:X (d+1)→ℂ)(v:WaveIndex (d+1))(ξ:X (d+1)):ℂ:=
  (scaleAmp D (-v.1):ℂ)*f ((D.B^(-v.1)) ξ)*mFourier v.2 (torusReduction ((D.B^(-v.1)) ξ))

lemma chart_affine_frequency_formula (D:DilationData d)(f:X (d+1)→ℂ)(v:WaveIndex (d+1)) (m:ℤ)(w:X (d+1)):
    (scaleAmp D m:ℂ)*affineFrequencyFun D f v ((D.B^m) w)=
    (scaleAmp D (m-v.1):ℂ)*f ((D.B^(m-v.1)) w)*mFourier v.2 (torusReduction ((D.B^(m-v.1)) w)):=by
  unfold affineFrequencyFun
  rw [←aut_mul_apply,←zpow_add,show -v.1+m=m-v.1 by ring]
  have hAmp:(scaleAmp D m:ℂ)*(scaleAmp D (-v.1):ℂ)=(scaleAmp D (m-v.1):ℂ):=by
    rw [←Complex.ofReal_mul,←scaleAmp_add]
    rw [sub_eq_add_neg]
  rw [←hAmp]
  ring

lemma waveletReference_chart_identity (T:TileData D)(v:WaveIndex (d+1))(z:TileChart T):
    (scaleAmp D z.1:ℂ)*affineFrequencyFun D (waveletReference T) v (physicalChart T z)=chartAtomFun T v z:=by
  rw [physicalChart,chart_affine_frequency_formula]
  by_cases h:z.1=v.1
  · rw [h,sub_self,zpow_zero,chartAtomFun,if_pos h]
    change (scaleAmp D 0:ℂ)*waveletReference T z.2.1*mFourier v.2 (torusReduction z.2.1)=_
    have hA:scaleAmp D 0=1:=by simp [scaleAmp]
    rw [hA,Complex.ofReal_one,one_mul,waveletReference,Set.indicator_of_mem z.2.2,one_mul]
    rfl
  · have hN:(D.B^(z.1-v.1)) z.2.1∉waveletTile T:=by
      intro hw
      have hGood:((D.B^(z.1-v.1)) z.2.1)∈goodFreq D.B:=goodFreq_zpow D.B (tile_freq_good T z.2.2) _
      obtain ⟨j,hj,hU⟩:=actual_waveletTile_unique_dilate T hGood
      have h0:j=0:=by
        have H:(D.B^(-0:ℤ)) ((D.B^(z.1-v.1)) z.2.1)∈waveletTile T:=by rw [neg_zero,zpow_zero];exact hw
        exact (hU 0 H).symm
      have hk:z.1-v.1=j:=hU _ (by
        change (D.B^(-(z.1-v.1))) ((D.B^(z.1-v.1)) z.2.1)∈waveletTile T
        rw [←aut_mul_apply,←zpow_add,neg_add_cancel,zpow_zero]
        exact z.2.2)
      omega
    rw [waveletReference,Set.indicator_of_notMem hN,mul_zero,zero_mul,chartAtomFun,if_neg h]

lemma edit_high_zero_all (P:CutWaveletData T)(l:ℕ){w:X (d+1)}(hw:w∈highTile T):
    P.h ((D.B^l) w)=0:=by
  apply P.hSupport
  intro hK
  exact Set.disjoint_left.mp (P.escape l) (Set.mem_image_of_mem _ hw) hK
lemma edit_above_zero (P:CutWaveletData T)(l:ℕ)(hl:P.N<l){w:X (d+1)}(hw:w∈waveletTile T):
    P.h ((D.B^l) w)=0:=by
  rcases hw with hw|hw
  · apply P.hSupport
    exact fun hK=>Set.disjoint_left.mp (P.finiteLevels l hl) (Set.mem_image_of_mem _ hw) hK
  · exact edit_high_zero_all P l hw
lemma receivingTile_torus (T:TileData D)(l:ℕ)(w:TileFreq T):
    tileTorus T (receivingTile T l w)=torusReduction ((D.B^l) w.1):=by
  unfold tileTorus
  rw [←torusReduction_residue (receivingTile T l w).1,receivingTile_residue,torusReduction_residue]
lemma shiftFun_chartAtom (P:CutWaveletData T)(v:WaveIndex (d+1))(z:TileChart T):
    shiftFun (actualWeightedShiftData P) (chartAtomFun T v) z=
      (scaleAmp D z.1:ℂ)*affineFrequencyFun D P.h v (physicalChart T z):=by
  rw [physicalChart,chart_affine_frequency_formula]
  let k:=z.1-v.1
  have he:k=z.1-v.1:=rfl
  change (∑l∈Finset.Icc 1 P.N,
    shiftCoeff P l z*chartAtomFun T v (shiftReceiver T l z))=_
  have hterm:∀l:ℕ,
      shiftCoeff P l z*chartAtomFun T v (shiftReceiver T l z)=
        if (l:ℤ)=k then (scaleAmp D (l:ℤ):ℂ)*P.h ((D.B^l) z.2.1)*
          mFourier v.2 (torusReduction ((D.B^l) z.2.1)) else 0:=by
    intro l
    have hEq:z.1-(l:ℤ)=v.1↔(l:ℤ)=k:=by unfold k;omega
    by_cases h:(l:ℤ)=k
    · rw [if_pos h,shiftCoeff,chartAtomFun,shiftReceiver,if_pos (hEq.mpr h),receivingTile_torus]
    · rw [if_neg h,chartAtomFun,shiftReceiver,if_neg (fun H=>h (hEq.mp H)),mul_zero]
  rw [Finset.sum_congr rfl (fun l _=>hterm l)]
  by_cases hk:0<k∧k≤(P.N:ℤ)
  · have hKcast:(k.toNat:ℤ)=k:=Int.toNat_of_nonneg hk.1.le
    have hMem:k.toNat∈Finset.Icc 1 P.N:=by
      rw [Finset.mem_Icc];omega
    rw [Finset.sum_eq_single_of_mem k.toNat hMem]
    · rw [if_pos hKcast]
      have hB:D.B^k=D.B^k.toNat:=by rw [←zpow_natCast,hKcast]
      rw [show z.1-v.1=k by rfl,←hKcast,zpow_natCast]
      simp only [Int.toNat_natCast]
    · intro l hl hne
      rw [if_neg (fun He=>hne (by omega))]
  · have hZero:P.h ((D.B^k) z.2.1)=0:=by
      by_cases hs:k≤0
      · by_cases h0:k=0
        · rw [h0,zpow_zero]
          change P.h z.2.1=0
          rcases z.2.2 with hL|hU
          · exact P.hLowZero _ hL
          · have H:=edit_high_zero_all P 0 hU
            rw [pow_zero] at H
            exact H
        · have hneg:k<0:=lt_of_le_of_ne hs h0
          let q:=(-k).toNat-1
          have hq:k=-(↑(q+1):ℤ):=by dsimp [q];omega
          rw [hq,zpow_neg,zpow_natCast,←inv_pow]
          exact P.hNegativeZero q z.2.1 z.2.2
      · have hpos:0<k:=lt_of_not_ge hs
        have hgt:(P.N:ℤ)<k:=lt_of_not_ge (fun H=>hk ⟨hpos,H⟩)
        have hKcast:(k.toNat:ℤ)=k:=Int.toNat_of_nonneg hpos.le
        rw [←hKcast,zpow_natCast]
        exact edit_above_zero P k.toNat (by omega) z.2.2
    change _=(scaleAmp D k:ℂ)*P.h ((D.B^k) z.2.1)*_
    rw [hZero,mul_zero,zero_mul]
    apply Finset.sum_eq_zero
    intro l hl
    rw [Finset.mem_Icc] at hl
    rw [if_neg (fun H=>hk (by omega))]
end
end R157
