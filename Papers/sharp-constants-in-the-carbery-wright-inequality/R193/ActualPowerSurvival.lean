import R193.ActualPositiveBBL
import R193.ActualPowerCentralBudget

namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
open Classical
set_option maxHeartbeats 4000000

theorem realDensityLaw_indicator_univ {q : ℝ→ℝ} (hq : Measurable q)
    {S : Set ℝ} (hS : MeasurableSet S) :
    realDensityLaw (S.indicator q) univ=realDensityLaw q S := by
  rw [realDensityLaw_apply (hq.indicator hS) MeasurableSet.univ,realDensityLaw_apply hq hS,
    Measure.restrict_univ,←lintegral_indicator hS]
  apply lintegral_congr
  intro x
  by_cases hx : x∈S <;> simp [hx]

def positiveMassClock (σ δ x : ℝ) : ℝ := 1-((1-δ)+δ*(1-x)^σ)^(1/σ)

theorem top_mass_positive_clock {σ : ℝ} (hσ : 0<σ) (hσ1 : σ<1)
    {w : ℝ→ℝ} {M : ℝ}
    (hw : Measurable w) (hn : ∀ x,0≤w x) (hM : 0≤M) (hbound : ∀ x,w x≤M)
    (hc : ∀ r>0,IsCompact (densityLevel w r)) (hpower : PowerConcaveDensity1D (σ/(1-σ)) w)
    (hprob : realDensityLaw w univ=1) {J : Set ℝ} (hJ : MeasurableSet J)
    (hJf : volume J≠⊤) (htop : IsTopDensitySet w J)
    {h δ : ℝ} (hh : 0<h) (hJdensity : ∀ x∈J,h≤w x) (hδ : 0<δ) (hδ1 : δ<1) :
    (realDensityLaw (decreasingRearrangement w)).real (Ioc 0 (δ*volume.real J))≤
      positiveMassClock σ δ ((realDensityLaw w).real J) := by
  classical
  let q := decreasingRearrangement w
  let L := volume.real J
  let μ := realDensityLaw w
  let ν := realDensityLaw q
  have hL : 0≤L := measureReal_nonneg
  have hq := decreasingRearrangement_measurable hM hbound hc
  have hnq := decreasingRearrangement_nonneg hM hbound
  have hqpow := decreasingRearrangement_powerConcave (div_pos hσ (sub_pos.mpr hσ1)) hn hM hbound hc hpower
  have hqbound := decreasingRearrangement_bound hM hbound
  have hpq : ν univ=1 := (decreasingRearrangement_total hw hn hM hbound hc).trans hprob
  letI : IsProbabilityMeasure μ := ⟨hprob⟩
  letI : IsProbabilityMeasure ν := ⟨hpq⟩
  have hqsupp : ∀ x≤0,q x=0 := by intro x hx; simp [q,decreasingRearrangement,not_lt_of_ge hx]
  have hmass := decreasingRearrangement_top_mass hw hn hM hbound hc hJ hJf htop
  have hmassR : μ.real J=ν.real (Ioc 0 L) := congrArg ENNReal.toReal hmass
  have hsum := realDensityLaw_prefix_complement hq hqsupp hpq hL
  have hsum' := realDensityLaw_prefix_complement hq hqsupp hpq (mul_nonneg hδ.le hL)
  rcases eq_or_lt_of_le hL with hLzero|hLp
  · have h0 : μ.real J=0 := by rw [hmassR,←hLzero]; simp
    change ν.real (Ioc 0 (δ*L))≤positiveMassClock σ δ (μ.real J)
    rw [h0,←hLzero,mul_zero,Ioc_self,measureReal_empty,positiveMassClock,sub_zero,
      Real.one_rpow,mul_one,show 1-δ+δ=1 by ring,Real.one_rpow,sub_self]
  have hlength : L≤levelLength w h := measureReal_mono hJdensity (hc h hh).measure_ne_top
  have hqL : h≤q L := by
    have H : L∈Ioc 0 (levelLength w h) := ⟨hLp,hlength⟩
    rw [←decreasingRearrangement_level hM hbound hc hh] at H
    exact H
  let f := (Ici L).indicator q
  let g := q
  let k := (Ioi (δ*L)).indicator q
  have hf : Measurable f := hq.indicator measurableSet_Ici
  have hk : Measurable k := hq.indicator measurableSet_Ioi
  have hfn : ∀ x,0≤f x := fun x=>indicator_nonneg (fun _ _=>hnq _) x
  have hkn : ∀ x,0≤k x := fun x=>indicator_nonneg (fun _ _=>hnq _) x
  have hfpos : ∃ x,0<f x := ⟨L,by simpa [f] using hh.trans_le hqL⟩
  have hfb : BddAbove (range f) := ⟨M,by
    rintro _ ⟨x,rfl⟩
    by_cases hx : x∈Ici L
    · dsimp only [f]; rw [indicator_of_mem hx]; exact hqbound x
    · dsimp only [f]; rw [indicator_of_notMem hx]; exact hM⟩
  have hgb : BddAbove (range g) := ⟨M,by rintro _ ⟨x,rfl⟩; exact hqbound x⟩
  have hfm := realDensityLaw_indicator_univ hq (S:=Ici L) measurableSet_Ici
  have hkm := realDensityLaw_indicator_univ hq (S:=Ioi (δ*L)) measurableSet_Ioi
  have hfa : realDensityLaw f univ≠⊤ := by rw [show realDensityLaw f univ=ν (Ici L) from hfm]; exact measure_ne_top ν _
  have hka : realDensityLaw k univ≠⊤ := by rw [show realDensityLaw k univ=ν (Ioi (δ*L)) from hkm]; exact measure_ne_top ν _
  have hg0 : 0<(realDensityLaw g).real univ := by change 0<ν.real univ; simp
  have H := actual_BBL_real hσ hσ1 hf hq hk hfn hnq hkn hfb hgb hfpos hfa hg0 hka
    hδ (sub_pos.mpr hδ1) (by ring) (fun x y hx hy=>by
      have hx' : x∈Ici L := by
        by_contra hbad
        change 0<f x at hx
        dsimp only [f] at hx
        rw [indicator_of_notMem hbad] at hx
        linarith
      have hy' : 0<y := by
        apply lt_of_not_ge
        intro hbad
        change 0<q y at hy
        rw [hqsupp y hbad] at hy
        linarith
      have hz : δ*x+(1-δ)*y∈Ioi (δ*L) :=
        (mul_le_mul_of_nonneg_left hx' hδ.le).trans_lt (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hδ1) hy'))
      have hxp : 0<q x := by simpa [f,hx'] using hx
      have hp := hqpow y x hy hxp δ hδ hδ1
      change δ*(f x)^(σ/(1-σ))+(1-δ)*(q y)^(σ/(1-σ))≤(k (δ*x+(1-δ)*y))^(σ/(1-σ))
      dsimp only [f,k]
      rw [indicator_of_mem hx',indicator_of_mem hz]
      simpa [add_comm] using hp)

  have hfe : (realDensityLaw f).real univ=ν.real (Ioi L) := by
    change (realDensityLaw f univ).toReal=(ν (Ioi L)).toReal
    rw [show realDensityLaw f univ=ν (Ici L) from hfm]
    have he : ν (Ici L)=ν (Ioi L) := by
      have H : Ioi L=Ici L\{L} := by ext x; simp
      rw [H,measure_diff_null (by simp : ν {L}=0)]
    rw [he]
  have hge : (realDensityLaw g).real univ=1 := by change ν.real univ=1; simp
  have hke : (realDensityLaw k).real univ=ν.real (Ioi (δ*L)) := congrArg ENNReal.toReal hkm
  rw [hfe,hge,hke,Real.one_rpow,mul_one] at H
  have hx : ν.real (Ioi L)=1-μ.real J := by linarith
  rw [hx] at H
  have hbase : 0≤(1-δ)+δ*(1-μ.real J)^σ := add_nonneg
    (sub_nonneg.mpr hδ1.le) (mul_nonneg hδ.le (Real.rpow_nonneg (sub_nonneg.mpr measureReal_le_one) _))
  have H' := Real.rpow_le_rpow hbase (show (1-δ)+δ*(1-μ.real J)^σ≤(ν.real (Ioi (δ*L)))^σ by linarith)
    (show 0≤1/σ by positivity)
  rw [←Real.rpow_mul measureReal_nonneg,show σ*(1/σ)=1 by field_simp,Real.rpow_one] at H'
  unfold positiveMassClock
  change ν.real (Ioc 0 (δ*L))≤_
  linarith

theorem positiveMassClock_slope {σ δ a b : ℝ} (hσ : 0<σ) (hσ1 : σ<1)
    (hδ : 0<δ) (hδ1 : δ<1) (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    δ*(b-a)≤positiveMassClock σ δ b-positiveMassClock σ δ a := by
  let ψ := fun y : ℝ=>((1-δ)+δ*y^σ)^(1/σ)-δ*y
  have hψ : MonotoneOn ψ (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact (((continuous_const.add (continuous_const.mul (Real.continuous_rpow_const hσ.le))).rpow_const
        (fun _=>Or.inr (by positivity : 0≤1/σ))).sub (continuous_const.mul continuous_id)).continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      have hc : 0<(1-δ)+δ*y^σ := add_pos_of_pos_of_nonneg (sub_pos.mpr hδ1)
        (mul_nonneg hδ.le (Real.rpow_nonneg hy.1.le _))
      exact (((Real.hasDerivAt_rpow_const (p:=1/σ) (Or.inl hc.ne')).comp y
        ((hasDerivAt_const y (1-δ)).add ((Real.hasDerivAt_rpow_const (p:=σ) (Or.inl hy.1.ne')).const_mul δ))).sub
          ((hasDerivAt_id y).const_mul δ)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hc : 0<(1-δ)+δ*y^σ := add_pos_of_pos_of_nonneg (sub_pos.mpr hδ1)
        (mul_nonneg hδ.le (Real.rpow_nonneg hy.1.le _))
      have hd := (((Real.hasDerivAt_rpow_const (p:=1/σ) (Or.inl hc.ne')).comp y
        ((hasDerivAt_const y (1-δ)).add ((Real.hasDerivAt_rpow_const (p:=σ) (Or.inl hy.1.ne')).const_mul δ))).sub
          ((hasDerivAt_id y).const_mul δ)).deriv
      change 0≤deriv ψ y
      rw [show deriv ψ y=_ from hd]
      simp only [zero_add, mul_one, Function.comp_def]
      have hyp : y^σ≤1 := by simpa using Real.rpow_le_rpow hy.1.le hy.2.le hσ.le
      have hbase : y^σ≤1-δ+δ*y^σ := by nlinarith [mul_nonneg (sub_nonneg.mpr hyp) (sub_nonneg.mpr hδ1.le)]
      have he : 0≤1/σ-1 := by have H : (1:ℝ)≤1/σ := (le_div_iff₀ hσ).2 (by simpa using hσ1.le); linarith
      have H := Real.rpow_le_rpow (Real.rpow_nonneg hy.1.le _) hbase he
      rw [←Real.rpow_mul hy.1.le,show σ*(1/σ-1)=1-σ by field_simp [hσ.ne'] <;> ring] at H
      have H' := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hy.1.le (σ-1))
      rw [←Real.rpow_add hy.1,show 1-σ+(σ-1)=0 by ring,Real.rpow_zero] at H'
      have hf : (1/σ)*σ=1 := by field_simp [hσ.ne']
      have heq : (1/σ)*(1-δ+δ*y^σ)^(1/σ-1)*(δ*(σ*y^(σ-1))) =
        δ*((1-δ+δ*y^σ)^(1/σ-1)*y^(σ-1)) := by
        calc
          _=(1/σ*σ)*δ*((1-δ+δ*y^σ)^(1/σ-1)*y^(σ-1)) := by ring
          _=_ := by rw [hf,one_mul]
      rw [heq]
      nlinarith [mul_le_mul_of_nonneg_left H' hδ.le]
  have h := hψ (show 1-b∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show 1-a∈Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) (by linarith : 1-b≤1-a)
  change _≤_ at h
  unfold positiveMassClock
  dsimp [ψ] at h
  linarith

end
end R193.Actual
