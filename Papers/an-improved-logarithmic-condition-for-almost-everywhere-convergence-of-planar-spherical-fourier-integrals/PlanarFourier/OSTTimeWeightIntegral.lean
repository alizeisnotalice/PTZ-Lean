import PlanarFourier.OSTTimeWeights
import PlanarFourier.OSTDensityPigeonhole
import PlanarFourier.OSTPacketGramDecay
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped ENNReal Classical BigOperators
noncomputable section

lemma packetWeight_as_normalized (I:Dyadic)(N:ℕ)(x:ℝ):
    packetWeight N I.len I.center x=I.len*timeWeightReal I N x:=by
  unfold packetWeight timeWeightReal
  rw [Real.rpow_neg (add_nonneg zero_le_one (div_nonneg (abs_nonneg _) I.len_pos.le)),Real.rpow_natCast]
  rw [mul_comm I.len,div_mul_cancel₀ _ I.len_ne_zero]

lemma dilate_volume (I:Dyadic)(c:ℝ):volume (I.dilate c)=ENNReal.ofReal (c*I.len):=by
  rw [Dyadic.dilate,Real.volume_Ico]
  congr 1;ring

/-- The already verified actual density majorant specializes to a
single constant cutoff inside the top band, so the real polynomial
weight integral is controlled by the actual spatial shell masses. -/
theorem normalized_weight4_from_mass (I:Dyadic)(F:Set ℝ)(A:ℝ)(hA:0≤A)
    (hm:∀ j:ℕ,volume (F∩I.dilate ((2:ℝ)^j))≤
      ENNReal.ofReal (A*(2:ℝ)^j*I.len)):
    (∫⁻ x in F,timeWeight I 4 x)≤ENNReal.ofReal (512*A):=by
  let T:TreeTop:=⟨I,0⟩
  let ξ:Fin (1+1)→ℝ→ℝ:=fun _ _=>0
  let a:Fin 1→ℝ→ℂ:=fun _ _=>1
  have hf(x:ℝ):lowerMarginal T ξ a 1 x=1:=by
    have h: (0:ℝ)∈T.band:=T.freq_mem_band
    unfold lowerMarginal ξ a
    simp [h,Fin.sum_univ_one]
  have hD:densityMass T F ξ a 1=∫⁻ x in F,densityWeight T x:=by
    unfold densityMass;simp_rw [hf,mul_one]
  have hd(j:ℕ):dilateMass T j F ξ a 1=volume (F∩I.dilate ((2:ℝ)^j)):=by
    unfold dilateMass;simp_rw [hf];exact setLIntegral_one _
  have h0:=densityMass_majorant T F ξ a 1 (fun _=>measurable_const) (fun _=>measurable_const)
  rw [hD] at h0
  simp_rw [hd] at h0
  have hW:(∫⁻ x in F,densityWeight T x)≤ENNReal.ofReal (512*A*I.len):=by
    refine h0.trans ((ENNReal.tsum_le_tsum (fun j=>mul_le_mul_left' (hm j) _)).trans ?_)
    have hterm(j:ℕ):(256:ℝ≥0∞)*(1/16:ℝ≥0∞)^j*ENNReal.ofReal (A*(2:ℝ)^j*I.len)=
        ENNReal.ofReal (256*A*I.len)*(1/8:ℝ≥0∞)^j:=by
      rw [ENNReal.ofReal_mul (by positivity :0≤A*(2:ℝ)^j),ENNReal.ofReal_mul hA,
        ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
      have hfrac:(1/8:ℝ≥0∞)=(1/16)*2:=by
        rw [one_div,one_div,show (16:ℝ≥0∞)=8*2 by norm_num,
          ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inr (by norm_num)),
          mul_assoc,ENNReal.inv_mul_cancel (by norm_num) (by simp),mul_one]
      rw [hfrac,mul_pow,ENNReal.ofReal_mul (by positivity:0≤256*A),ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat]
      simp only [mul_comm,mul_left_comm,mul_assoc,ENNReal.ofReal_ofNat]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left]
    have hfrac:(1/8:ℝ≥0∞)≤1/2:=by rw [one_div,one_div];exact ENNReal.inv_le_inv.mpr (by norm_num)
    have hgeom:(∑' j:ℕ,(1/8:ℝ≥0∞)^j)≤2:=by
      calc
        _≤∑' j:ℕ,(1/2:ℝ≥0∞)^j:=ENNReal.tsum_le_tsum (fun j:ℕ=>pow_le_pow_left' hfrac j)
        _=2:=by rw [ENNReal.tsum_geometric,one_div,ENNReal.one_sub_inv_two,inv_inv]
    refine (mul_le_mul_left' hgeom _).trans_eq ?_
    have he:(ENNReal.ofReal (256*A*I.len))*2=ENNReal.ofReal (512*A*I.len):=by
      rw [←(ENNReal.ofReal_ofNat (n:=2)),←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hA) I.len_pos.le)]
      congr 1
      ring
    exact he
  have he(x:ℝ):timeWeight I 4 x=densityWeight T x*(ENNReal.ofReal I.len)⁻¹:=by
    unfold timeWeight timeWeightReal densityWeight T TreeTop.len
    norm_num
    rw [ENNReal.ofReal_div_of_pos I.len_pos,div_eq_mul_inv]
  simp_rw [he]
  rw [lintegral_mul_const _ (densityWeight_measurable T)]
  refine (mul_le_mul_right' hW _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity),mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr I.len_pos).ne' ENNReal.ofReal_ne_top,mul_one]

theorem normalized_weight4_integral (I:Dyadic):
    (∫⁻ x,timeWeight I 4 x)≤512:=by
  have h:=normalized_weight4_from_mass I univ 1 zero_le_one (fun j=>by
    rw [univ_inter,dilate_volume,one_mul])
  simpa using h

lemma timeWeight_split (I:Dyadic)(x:ℝ):
    timeWeight I 8 x=ENNReal.ofReal ((1+|x-I.center|/I.len)^(-4:ℝ))*timeWeight I 4 x:=by
  unfold timeWeight timeWeightReal
  have hb:0<1+|x-I.center|/I.len:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) I.len_pos.le)
  rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
  congr 1
  norm_num only [Nat.cast_ofNat]
  rw [show (-8:ℝ)=(-4)+(-4) by norm_num,Real.rpow_add hb]
  ring

theorem timeWeight8_integral (I:Dyadic):(∫⁻ x,timeWeight I 8 x)≤512:=by
  apply le_trans (lintegral_mono _)
  · exact normalized_weight4_integral I
  · intro x
    rw [timeWeight_split]
    have h : ENNReal.ofReal ((1+|x-I.center|/I.len)^(-4:ℝ))≤1:=by
      have hb:1≤1+|x-I.center|/I.len:=le_add_of_nonneg_right (div_nonneg (abs_nonneg _) I.len_pos.le)
      simpa using ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos hb (by norm_num:-4≤(0:ℝ)))
    exact mul_le_of_le_one_left' h

theorem timeWeight8_tail (I:Dyadic)(D:ℝ)(hD:0≤D)(A:Set ℝ)
    (hA:∀ x∈A,D≤|x-I.center|/I.len)(hm:MeasurableSet A):
    (∫⁻ x in A,timeWeight I 8 x)≤512*ENNReal.ofReal ((1+D)^(-4:ℝ)):=by
  have hpoint : ∀ᵐ x ∂volume.restrict A,timeWeight I 8 x≤
      ENNReal.ofReal ((1+D)^(-4:ℝ))*timeWeight I 4 x:=by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [timeWeight_split]
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hA x hx]) (by norm_num))) _
  calc
    _≤∫⁻ x in A,ENNReal.ofReal ((1+D)^(-4:ℝ))*timeWeight I 4 x:=lintegral_mono_ae hpoint
    _≤_:=by
      rw [lintegral_const_mul _ (timeWeight_measurable _ _),mul_comm (512:ℝ≥0∞)]
      have hI:(∫⁻ x in A,timeWeight I 4 x)≤∫⁻ x,timeWeight I 4 x:=by
        simpa using (lintegral_mono_set (f:=timeWeight I 4) (subset_univ A))
      exact mul_le_mul_left' (hI.trans (normalized_weight4_integral I)) _

lemma time_left_distance {I T:Dyadic}(h:I.cell⊆T.cell):0≤(I.center-T.lo)/I.len:=by
  apply div_nonneg _ I.len_pos.le
  unfold Dyadic.center
  linarith [(Dyadic.subset_bounds h).1,I.len_pos]
lemma time_right_distance {I T:Dyadic}(h:I.cell⊆T.cell):0≤(T.hi-I.center)/I.len:=by
  apply div_nonneg _ I.len_pos.le
  unfold Dyadic.center
  have h' := (Dyadic.subset_bounds h).2
  rw [I.hi_eq_lo_add] at h'
  linarith [I.len_pos]

lemma timeWeight_outside_top {I T:Dyadic}(h:I.cell⊆T.cell):
    (∫⁻ x in T.cellᶜ,timeWeight I 8 x)≤512*
      (ENNReal.ofReal ((1+(I.center-T.lo)/I.len)^(-4:ℝ))+
       ENNReal.ofReal ((1+(T.hi-I.center)/I.len)^(-4:ℝ))):=by
  have hsub:T.cellᶜ⊆Iio T.lo ∪ Ici T.hi:=by
    intro x hx
    change ¬(T.lo≤x∧x<T.hi) at hx
    by_cases hh:x<T.lo
    · exact Or.inl hh
    · exact Or.inr (le_of_not_gt (fun h'=>hx ⟨le_of_not_gt hh,h'⟩))
  have hL:=time_left_distance h
  have hR:=time_right_distance h
  have hcL:T.lo≤I.center:=by
    unfold Dyadic.center
    linarith [(Dyadic.subset_bounds h).1,I.len_pos]
  have hcR:I.center≤T.hi:=by
    unfold Dyadic.center
    have h' := (Dyadic.subset_bounds h).2
    rw [I.hi_eq_lo_add] at h'
    linarith [I.len_pos]
  have hleft : ∀ x∈Iio T.lo,(I.center-T.lo)/I.len≤|x-I.center|/I.len:=by
    intro x hx
    change x<T.lo at hx
    apply (div_le_div_iff_of_pos_right I.len_pos).mpr
    rw [abs_of_nonpos (by linarith [hx,hcL])]
    linarith
  have hright : ∀ x∈Ici T.hi,(T.hi-I.center)/I.len≤|x-I.center|/I.len:=by
    intro x hx
    change T.hi≤x at hx
    apply (div_le_div_iff_of_pos_right I.len_pos).mpr
    rw [abs_of_nonneg (by linarith [hx,hcR])]
    linarith
  calc
    _≤(∫⁻ x in Iio T.lo∪Ici T.hi,timeWeight I 8 x):=lintegral_mono_set hsub
    _≤_:=lintegral_union_le _ _ _
    _≤_:=by
      rw [mul_add]
      exact add_le_add (timeWeight8_tail I _ hL _ hleft measurableSet_Iio)
        (timeWeight8_tail I _ hR _ hright measurableSet_Ici)

lemma Dyadic.ext {I J:Dyadic}(hs:I.scale=J.scale)(hi:I.index=J.index):I=J:=by
  cases I;cases J;simp only [Dyadic.mk.injEq] at *
  exact ⟨hs,hi⟩

/-- At one true time scale inside a top, distinct dyadic centers
have distinct integer indices. The boundary-weight sum is bounded
by an ordinary convergent p-series, independent of the top width. -/
theorem one_scale_boundary_sum (S:Finset Dyadic)(T:Dyadic)(k:ℤ)
    (hk:∀ I∈S,I.scale=k)(hsub:∀ I∈S,I.cell⊆T.cell):
    ∑ I∈S,((1+(I.center-T.lo)/I.len)^(-4:ℝ)+(1+(T.hi-I.center)/I.len)^(-4:ℝ))≤
      2*pSeriesConst 4:=by
  let L:ℝ:=(2:ℝ)^k
  have hL:0<L:=by unfold L;positivity
  let a:ℤ:=⌈T.lo/L⌉
  let b:ℤ:=⌊T.hi/L⌋
  let f (I:Dyadic):ℕ:=(I.index-a).toNat
  let g (I:Dyadic):ℕ:=(b-I.index-1).toNat
  have hlen (I:Dyadic)(hI:I∈S):I.len=L:=by unfold Dyadic.len L;rw [hk I hI]
  have hleft (I:Dyadic)(hI:I∈S):a≤I.index:=by
    apply Int.ceil_le.mpr
    apply (div_le_iff₀ hL).mpr
    rw [←hlen I hI,←Dyadic.lo]
    exact (Dyadic.subset_bounds (hsub I hI)).1
  have hright (I:Dyadic)(hI:I∈S):I.index+1≤b:=by
    apply Int.le_floor.mpr
    apply (le_div_iff₀ hL).mpr
    push_cast
    rw [←hlen I hI,←Dyadic.hi]
    exact (Dyadic.subset_bounds (hsub I hI)).2
  have hf:Set.InjOn f (S:Set Dyadic):=by
    intro I hI J hJ he
    have h₁:=hleft I hI
    have h₂:=hleft J hJ
    apply Dyadic.ext (by rw [hk I hI,hk J hJ])
    dsimp [f] at he;omega
  have hg:Set.InjOn g (S:Set Dyadic):=by
    intro I hI J hJ he
    have h₁:=hright I hI
    have h₂:=hright J hJ
    apply Dyadic.ext (by rw [hk I hI,hk J hJ])
    dsimp [g] at he;omega
  have hfbound (I:Dyadic)(hI:I∈S):(1+(I.center-T.lo)/I.len)^(-4:ℝ)≤pSeriesWeight 4 (f I):=by
    unfold pSeriesWeight
    norm_num
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    rw [Dyadic.center,Dyadic.lo,hlen I hI]
    have hc:(f I:ℝ)=(I.index:ℝ)-(a:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg (sub_nonneg.mpr (hleft I hI)))
    rw [hc]
    have ha:=Int.le_ceil (T.lo/L)
    have he: (I.index:ℝ)-a≤((I.index:ℝ)*L+L/2-T.lo)/L:=by
      apply (le_div_iff₀ hL).mpr
      have hha: T.lo≤(a:ℝ)*L:=(div_le_iff₀ hL).mp ha
      nlinarith
    linarith
  have hgbound (I:Dyadic)(hI:I∈S):(1+(T.hi-I.center)/I.len)^(-4:ℝ)≤pSeriesWeight 4 (g I):=by
    unfold pSeriesWeight
    norm_num
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    rw [Dyadic.center,Dyadic.lo,hlen I hI]
    have hc:(g I:ℝ)=(b:ℝ)-(I.index:ℝ)-1:=by exact_mod_cast (Int.toNat_of_nonneg (by have h:=hright I hI;omega : 0≤b-I.index-1))
    rw [hc]
    have hb:=Int.floor_le (T.hi/L)
    have he: (b:ℝ)-I.index-1≤(T.hi-((I.index:ℝ)*L+L/2))/L:=by
      apply (le_div_iff₀ hL).mpr
      have hhb:(b:ℝ)*L≤T.hi:=(le_div_iff₀ hL).mp hb
      nlinarith
    linarith
  calc
    _≤(∑ I∈S,pSeriesWeight 4 (f I))+(∑ I∈S,pSeriesWeight 4 (g I)):=by rw [sum_add_distrib];exact add_le_add (sum_le_sum hfbound) (sum_le_sum hgbound)
    _≤pSeriesConst 4+pSeriesConst 4:=by
      apply add_le_add
      · rw [←sum_image hf];exact (pSeries_summable (by decide:1<(4:ℕ))).sum_le_tsum _ (fun n _=>pSeriesWeight_nonneg 4 n)
      · rw [←sum_image hg];exact (pSeries_summable (by decide:1<(4:ℕ))).sum_le_tsum _ (fun n _=>pSeriesWeight_nonneg 4 n)
    _=_:=by ring

end
end PlanarFourier.OST
