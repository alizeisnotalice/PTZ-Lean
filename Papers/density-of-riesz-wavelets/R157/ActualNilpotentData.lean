import R157.FiniteWeightedShift
import R157.TileRowMeasure
import R157.ActualFrequencyCuts
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}{D:DilationData d}

structure CutWaveletData (T:TileData D) where
  h:X (d+1)→ℂ
  hMe:Measurable h
  K:Set (X (d+1))
  Kme:MeasurableSet K
  R:ℝ
  M:ℝ
  Rpos:0<R
  Mnonneg:0≤M
  Kbound:∀x∈K,‖x‖≤R
  hBound:∀x,‖h x‖≤M
  hSupport:∀x∉K,h x=0
  n:ℕ
  N:ℕ
  nLarge:R+1≤n
  finiteLevels:∀l:ℕ,N<l→Disjoint ((D.B^l) '' lowTile T) K
  escape:∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K
  hNegativeZero:∀q:ℕ,∀w∈waveletTile T,h ((D.B⁻¹^(q+1)) w)=0
  hLowZero:∀w∈lowTile T,h w=0
  hResidueZero:∀x,residue x∈residue '' lowTile T→h x=0

variable {T:TileData D}
def shiftCoeff (P:CutWaveletData T)(l:ℕ)(z:TileChart T):ℂ:=(scaleAmp D (l:ℤ):ℂ)*P.h ((D.B^l) z.2.1)
def shiftReceiver (T:TileData D)(l:ℕ)(z:TileChart T):TileChart T:=(z.1-(l:ℤ),receivingTile T l z.2)
def shiftGate (T:TileData D):Set (TileChart T):={z|z.2.1∈lowTile T}
lemma shiftCoeff_measurable (P:CutWaveletData T)(l:ℕ):Measurable (shiftCoeff P l):=
  measurable_const.mul (P.hMe.comp ((D.B^l).continuous.measurable.comp (measurable_subtype_coe.comp measurable_snd)))
lemma shiftReceiver_measurable (T:TileData D)(l:ℕ):Measurable (shiftReceiver T l):=
  (measurable_fst.sub_const _).prodMk ((receivingTile_measurable T l).comp measurable_snd)
lemma shiftGate_measurable (T:TileData D):MeasurableSet (shiftGate T):=
  (measurable_subtype_coe.comp measurable_snd) (lowTile_measurable T)
lemma shiftCoeff_gate (P:CutWaveletData T)(l:ℕ)(z:TileChart T)
    (hC:shiftCoeff P l z≠0):z∈shiftGate T∧shiftReceiver T l z∉shiftGate T:=by
  have hNZ:P.h ((D.B^l) z.2.1)≠0:=fun h=>hC (by simp [shiftCoeff,h])
  have hK:((D.B^l) z.2.1)∈P.K:=by by_contra h;exact hNZ (P.hSupport _ h)
  refine ⟨?_,?_⟩
  · rcases z.2.2 with hL|hU
    · exact hL
    · exact False.elim (Set.disjoint_left.mp (P.escape l) (Set.mem_image_of_mem _ hU) hK)
  · intro hLow
    have hR:residue ((D.B^l) z.2.1)∈residue '' lowTile T:=by
      rw [←receivingTile_residue T l z.2]
      exact Set.mem_image_of_mem _ hLow
    exact hNZ (P.hResidueZero _ hR)
lemma shiftCoeff_normsq (P:CutWaveletData T)(l:ℕ)(z:TileChart T):
    ‖shiftCoeff P l z‖^2=(detAbs D.B)^l*‖P.h ((D.B^l) z.2.1)‖^2:=by
  rw [shiftCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scaleAmp_pos D _),mul_pow,scaleAmp_sq,zpow_natCast]

lemma shiftRowEnergy (P:CutWaveletData T)(L:Finset ℕ)
    (f:TileChart T→ℂ)(hf:Measurable f):
    ∑l∈L,sqEnergy (tileChartVolume T) (fun z=>shiftCoeff P l z*f (shiftReceiver T l z))≤
      (ENNReal.ofReal (P.M^2)*(latticeBox (d+1) P.n).card)*sqEnergy (tileChartVolume T) f:=by
  let A:=fun (l:ℕ)(j:ℤ)(w:TileFreq T)=>
    ENNReal.ofReal ((detAbs D.B)^l)*ENNReal.ofReal (‖P.h ((D.B^l) w.1)‖^2)*
      ENNReal.ofReal (‖f (j,receivingTile T l w)‖^2)
  have hRow:∀l:ℕ,sqEnergy (tileChartVolume T) (fun z=>shiftCoeff P l z*f (shiftReceiver T l z))=
      ∑' j:ℤ,∫⁻ w,A l j w ∂tileFreqVolume T:=by
    intro l
    unfold sqEnergy tileChartVolume
    rw [lintegral_prod _]
    · rw [lintegral_count]
      have hEq:(fun j:ℤ=>∫⁻ w:TileFreq T,ENNReal.ofReal (‖shiftCoeff P l (j,w)*f (shiftReceiver T l (j,w))‖^2) ∂tileFreqVolume T)=
          fun j=>∫⁻ w:TileFreq T,A l (j-(l:ℤ)) w ∂tileFreqVolume T:=by
        funext j
        apply lintegral_congr
        intro w
        rw [norm_mul,mul_pow,shiftCoeff_normsq,ENNReal.ofReal_mul (mul_nonneg (pow_nonneg (detAbs_pos D.B).le _) (sq_nonneg _)),
          ENNReal.ofReal_mul (pow_nonneg (detAbs_pos D.B).le _)]
        rfl
      rw [hEq]
      simpa only [Equiv.coe_addRight,sub_eq_add_neg] using
        (Equiv.addRight (-(l:ℤ))).tsum_eq (fun j:ℤ=>∫⁻ w,A l j w ∂tileFreqVolume T)
    · exact (((shiftCoeff_measurable P l).mul (hf.comp (shiftReceiver_measurable T l))).norm.pow_const 2).ennreal_ofReal.aemeasurable
  rw [Finset.sum_congr rfl (fun l _=>hRow l)]
  have hM:∀l∈L,Measurable (fun j:ℤ=>∫⁻ w,A l j w ∂tileFreqVolume T):=fun l hl=>measurable_of_countable _
  rw [←Finset.sum_congr rfl (fun l hl=>lintegral_count (f:=fun j:ℤ=>∫⁻ w,A l j w ∂tileFreqVolume T)),
    ←lintegral_finsetSum _ hM]
  have H:∀j:ℤ,(∑l∈L,∫⁻ w,A l j w ∂tileFreqVolume T)≤
      ENNReal.ofReal (P.M^2)*(latticeBox (d+1) P.n).card*(∫⁻ w,ENNReal.ofReal (‖f (j,w)‖^2) ∂tileFreqVolume T):=by
    intro j
    let g:TileFreq T→ℝ≥0∞:=fun w=>ENNReal.ofReal (‖f (j,w)‖^2)
    have hg:Measurable g:=((hf.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).ennreal_ofReal
    exact finite_tile_row_energy T L P.h P.hMe P.Kme P.Kbound P.nLarge P.Mnonneg P.hBound P.hSupport g hg
  refine (lintegral_mono H).trans ?_
  rw [lintegral_const_mul _ (measurable_of_countable _),←lintegral_prod _ ((hf.norm.pow_const 2).ennreal_ofReal.aemeasurable)]
  rfl

def actualWeightedShiftData (P:CutWaveletData T):WeightedShiftData (I:=ℕ) (tileChartVolume T) where
  indices:=Finset.Icc 1 P.N
  coeff:=shiftCoeff P
  receiver:=shiftReceiver T
  hCoe:=shiftCoeff_measurable P
  hRec:=shiftReceiver_measurable T
  gate:=shiftGate T
  gateMeasurable:=shiftGate_measurable T
  support:=fun i hi x hx=>shiftCoeff_gate P i x hx
  activeCount:=P.N
  activeBound:=by
    intro x
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc];omega
  energyC:=ENNReal.ofReal (P.M^2)*(latticeBox (d+1) P.n).card
  energyFinite:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  rowEnergy:=shiftRowEnergy P _
/-- Actual bounded nilpotent chart synthesis for the proof of Prop3.1.
No assumed bounded operator or algebraic nilpotence. -/
def actualNilpotentChart (P:CutWaveletData T):ChartL2 T→L[ℂ]ChartL2 T:=shiftOperator (actualWeightedShiftData P)
lemma actualNilpotentChart_square_zero (P:CutWaveletData T)(f:ChartL2 T):actualNilpotentChart P (actualNilpotentChart P f)=0:=
  shiftOperator_square_zero (actualWeightedShiftData P) f
lemma actualNilpotentChart_bound (P:CutWaveletData T):
    ‖actualNilpotentChart P‖≤Real.sqrt ((((P.N:ℝ≥0∞)*ENNReal.ofReal (P.M^2)*(latticeBox (d+1) P.n).card)).toReal):=by
  simpa [actualNilpotentChart,actualWeightedShiftData,mul_assoc] using shiftOperator_bound (actualWeightedShiftData P)
/-- The manuscript's sharper annular active-level count bounds the
same physical operator rather than introducing a different model. -/
def annularShiftData (P:CutWaveletData T){a b:ℝ}(ha:0<a)(hab:a≤b)
    (hK:∀x∈P.K,a≤D.star x∧D.star x≤b):WeightedShiftData (I:=ℕ) (tileChartVolume T):=
  { actualWeightedShiftData P with
    activeCount:=1+Int.toNat ⌊Real.log (b/a)/Real.log (1/D.c)⌋
    activeBound:=by
      intro z
      apply active_scale_count D z.2.1 ha hab
      intro l hl
      have hNZ:shiftCoeff P l z≠0:=(Finset.mem_filter.mp hl).2
      apply hK
      by_contra h
      exact hNZ (by simp [shiftCoeff,P.hSupport _ h]) }

theorem actualNilpotentChart_annular_bound (P:CutWaveletData T){a b:ℝ}(ha:0<a)(hab:a≤b)
    (hK:∀x∈P.K,a≤D.star x∧D.star x≤b):
    ‖actualNilpotentChart P‖≤Real.sqrt (((((1+Int.toNat ⌊Real.log (b/a)/Real.log (1/D.c)⌋:ℕ):ℝ≥0∞)*
      ENNReal.ofReal (P.M^2)*(latticeBox (d+1) P.n).card)).toReal):=by
  let Q:=annularShiftData P ha hab hK
  have hEq:actualNilpotentChart P=shiftOperator Q:=by
    ext f : 1
    apply Lp.ext
    exact (shiftLinear_ae (actualWeightedShiftData P) f).trans (shiftLinear_ae Q f).symm
  rw [hEq]
  simpa [Q,annularShiftData,actualWeightedShiftData,mul_assoc] using shiftOperator_bound Q

end
end R157
