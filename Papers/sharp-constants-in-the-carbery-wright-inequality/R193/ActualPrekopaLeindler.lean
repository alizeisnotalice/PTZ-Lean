/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under the Apache License, Version 2.0:
https://www.apache.org/licenses/LICENSE-2.0

Proof method adapted/ported to pinned Lean 4.20 mathlib from
CSLib Frontier, commit 57deffba5aa1438aa6968467c097315681bf5033,
CslibFrontier/Foundations/Probability/Gaussian/LipschitzConcentration.lean,
section PrekopaLeindler (attributed there to anthropics/formal-math).
Only foundational real/Pi Prékopa–Leindler needed here; no Gaussian code,
toolchain change, logical axiom, or external executable is imported.
-/
import R193.ActualScalarAffineGeometry
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.MeanInequalities

namespace R193.Actual
open MeasureTheory Set Real Filter Topology
open scoped ENNReal NNReal Pointwise
noncomputable section

private theorem bm_real_compact {K L C : Set ℝ} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : K.Nonempty) (hL0 : L.Nonempty) (h : ∀ x∈K, ∀ y∈L, x+y∈C) :
    volume K+volume L≤volume C := by
  obtain ⟨k,hk,hkg⟩ := hK.exists_isGreatest hK0
  obtain ⟨l,hl,hll⟩ := hL.exists_isLeast hL0
  rw [←measure_preimage_add_right volume (-l) K,←measure_preimage_add_right volume (-k) L,
    ←measure_union₀ (hL.measurableSet.preimage (by fun_prop)).nullMeasurableSet]
  · exact measure_mono fun z hz=>hz.elim (fun hz=>by simpa using h _ hz _ hl)
      (fun hz=>by simpa [add_comm] using h _ hk _ hz)
  · apply measure_mono_null _ (measure_singleton (k+l))
    intro z hz
    apply mem_singleton_iff.mpr
    have h1 : z+ -l≤k := hkg hz.1
    have h2 : l≤z+ -k := hll hz.2
    linarith

private theorem bm_real_measurable {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hA0 : A.Nonempty) (hB0 : B.Nonempty) (h : ∀ x∈A, ∀ y∈B, x+y∈C) :
    volume A+volume B≤volume C := by
  obtain ⟨x,hx⟩ := hA0
  obtain ⟨y,hy⟩ := hB0
  rw [hA.measure_eq_iSup_isCompact volume,hB.measure_eq_iSup_isCompact volume]
  simp only [iSup_and',iSup_subtype']
  have : Nonempty {K : Set ℝ // K⊆A ∧ IsCompact K} := ⟨⟨∅,by simp⟩⟩
  have : Nonempty {K : Set ℝ // K⊆B ∧ IsCompact K} := ⟨⟨∅,by simp⟩⟩
  refine ENNReal.iSup_add_iSup_le fun ⟨K,hKA,hKc⟩ ⟨L,hLB,hLc⟩ =>
    (add_le_add (measure_mono (subset_insert x K)) (measure_mono (subset_insert y L))).trans ?_
  exact bm_real_compact (hKc.insert x) (hLc.insert y) (insert_nonempty _ _) (insert_nonempty _ _)
    (fun u hu v hv=>h u (insert_subset hx hKA hu) v (insert_subset hy hLB hv))

/-- Old Mathlib's layer cake is real-valued. Bounded ENNReal densities
have an exact finite toReal representation and equivalent superlevels. -/
private theorem layercake_finite {f : ℝ→ℝ≥0∞} (hf : Measurable f) (hfinite : ∀ x, f x≠⊤) :
    (∫⁻ x, f x) = ∫⁻ t in Ioi (0:ℝ), volume {x | ENNReal.ofReal t≤f x} := by
  have H := lintegral_eq_lintegral_meas_le (volume:Measure ℝ)
    (ae_of_all _ fun x=>(ENNReal.toReal_nonneg : 0≤(f x).toReal)) hf.ennreal_toReal.aemeasurable
  simp_rw [ENNReal.ofReal_toReal (hfinite _)] at H
  rw [H]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have heq : {x | t≤(f x).toReal}={x | ENNReal.ofReal t≤f x} := by
    ext x
    rw [mem_setOf_eq,mem_setOf_eq,←ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (hfinite x),
      ENNReal.toReal_ofReal ht.le]
  rw [heq]

private theorem pl_real_normalized {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {f g h : ℝ→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x = 1) (hg1 : ⨆ x, g x = 1)
    (H : ∀ x y, f x^a*g y^b≤h (a*x+b*y)) :
    (∫⁻ x, f x)^a*(∫⁻ x, g x)^b≤∫⁻ x, h x := by
  have hfLe : ∀ x, f x≤1 := fun x=>hf1 ▸ le_iSup f x
  have hgLe : ∀ x, g x≤1 := fun x=>hg1 ▸ le_iSup g x
  let h' : ℝ→ℝ≥0∞ := fun x=>min (h x) 1
  have hh' : Measurable h' := hh.min measurable_const
  have hhLe : ∀ x, h' x≤1 := fun x=>min_le_right _ _
  have H' : ∀ x y, f x^a*g y^b≤h' (a*x+b*y) := by
    intro x y
    exact le_min (H x y) (by
      have hp := mul_le_mul' (ENNReal.rpow_le_rpow (hfLe x) ha.le)
        (ENNReal.rpow_le_rpow (hgLe y) hb.le)
      simpa using hp)
  refine (le_trans ?_ (lintegral_mono (fun x=>(min_le_left (h x) 1 : h' x≤h x))))
  have hm {u : ℝ→ℝ≥0∞} : Measurable (fun t : ℝ=>volume {x | ENNReal.ofReal t≤u x}) :=
    Antitone.measurable fun _ _ hst=>measure_mono fun _ hx=>(ENNReal.ofReal_le_ofReal hst).trans hx
  refine (show (∫⁻ x, f x)^a*(∫⁻ x, g x)^b≤
      ENNReal.ofReal a*(∫⁻ x, f x)+ENNReal.ofReal b*(∫⁻ x, g x) by
    simpa [←ENNReal.rpow_mul,ha.ne',hb.ne',ENNReal.ofReal_inv_of_pos,ha,hb,div_eq_mul_inv,mul_comm]
      using ENNReal.young_inequality ((∫⁻ x, f x)^a) ((∫⁻ x, g x)^b)
        (Real.HolderConjugate.inv_inv ha hb hab)).trans ?_
  rw [layercake_finite hf (fun x=>ne_top_of_le_ne_top ENNReal.one_ne_top (hfLe x)),
     layercake_finite hg (fun x=>ne_top_of_le_ne_top ENNReal.one_ne_top (hgLe x)),
     layercake_finite hh' (fun x=>ne_top_of_le_ne_top ENNReal.one_ne_top (hhLe x)),
     ←lintegral_const_mul _ hm,←lintegral_const_mul _ hm,←lintegral_add_left (hm.const_mul _)]
  refine setLIntegral_mono_ae' measurableSet_Ioi ?_
  filter_upwards [measure_zero_iff_ae_notMem.1 (measure_singleton (1:ℝ))] with t ht1 ht
  rcases lt_or_gt_of_ne (mem_singleton_iff.not.1 ht1) with hlt|hgt
  · have h1 : ENNReal.ofReal t<1 := ENNReal.ofReal_lt_one.2 hlt
    have hpow : ENNReal.ofReal t = ENNReal.ofReal t^a*ENNReal.ofReal t^b := by
      rw [←ENNReal.rpow_add _ _ (by simpa using ht) ENNReal.ofReal_ne_top,hab,ENNReal.rpow_one]
    have hmeasA : MeasurableSet (a • {x | ENNReal.ofReal t≤f x}) :=
      (measurableSet_le measurable_const hf).const_smul₀ a
    have hmeasB : MeasurableSet (b • {x | ENNReal.ofReal t≤g x}) :=
      (measurableSet_le measurable_const hg).const_smul₀ b
    have hAne : (a • {x | ENNReal.ofReal t≤f x}).Nonempty :=
      Set.Nonempty.smul_set ((lt_iSup_iff.1 (hf1.symm ▸ h1)).imp fun _=>le_of_lt)
    have hBne : (b • {x | ENNReal.ofReal t≤g x}).Nonempty :=
      Set.Nonempty.smul_set ((lt_iSup_iff.1 (hg1.symm ▸ h1)).imp fun _=>le_of_lt)
    have hm := bm_real_measurable hmeasA hmeasB hAne hBne
      (C:={x | ENNReal.ofReal t≤h' x}) (fun _ ⟨x,hx,hxe⟩ _ ⟨y,hy,hye⟩=>by
        exact hxe ▸ hye ▸ hpow.trans_le ((mul_le_mul' (ENNReal.rpow_le_rpow hx ha.le)
          (ENNReal.rpow_le_rpow hy hb.le)).trans (H' x y)))
    simpa [Measure.addHaar_smul,abs_of_pos,ha,hb] using hm
  · have hle {u : ℝ→ℝ≥0∞} (hu : ∀ x, u x≤1) : {x | ENNReal.ofReal t≤u x}=∅ :=
      eq_empty_of_forall_notMem fun x hx=>not_le_of_gt (ENNReal.one_lt_ofReal.2 hgt) (hx.trans (hu x))
    simp [hle hfLe,hle hgLe]

private theorem pl_real_bounded {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    {f g h : ℝ→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ⨆ x, f x ≠ ⊤) (hg1 : ⨆ x, g x ≠ ⊤)
    (H : ∀ x y, f x^a*g y^b≤h (a*x+b*y)) :
    (∫⁻ x, f x)^a*(∫⁻ x, g x)^b≤∫⁻ x, h x := by
  by_cases hf0 : ⨆ x, f x = 0
  · simp [ENNReal.iSup_eq_zero.1 hf0,ha]
  by_cases hg0 : ⨆ x, g x = 0
  · simp [ENNReal.iSup_eq_zero.1 hg0,hb]
  let F := ⨆ x, f x
  let G := ⨆ x, g x
  have hmul0 : F⁻¹^a*G⁻¹^b≠0 := by
    simp [F,G,hf1,hg1,ha,hb,not_lt_of_ge ha.le,not_lt_of_ge hb.le]
  have hmulfin : F⁻¹^a*G⁻¹^b≠⊤ := by
    apply ENNReal.mul_ne_top
    · apply ENNReal.rpow_ne_top_of_nonneg ha.le
      simp [F,hf0]
    · apply ENNReal.rpow_ne_top_of_nonneg hb.le
      simp [G,hg0]
  refine (ENNReal.mul_le_mul_right hmul0 hmulfin).1 ?_
  rw [←mul_mul_mul_comm,←ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    ←ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_comm (∫⁻ x, f x) F⁻¹,
    mul_comm (∫⁻ x, g x) G⁻¹, mul_comm (∫⁻ x, h x) _,←lintegral_const_mul _ hf,
    ←lintegral_const_mul _ hg,←lintegral_const_mul _ hh]
  refine pl_real_normalized ha hb hab (by fun_prop) (by fun_prop) (by fun_prop)
    (by rw [←ENNReal.mul_iSup,ENNReal.inv_mul_cancel hf0 hf1])
    (by rw [←ENNReal.mul_iSup,ENNReal.inv_mul_cancel hg0 hg1]) (fun x y=>?_ )
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le,mul_mul_mul_comm]
  exact mul_le_mul_left' (H x y) _

def ActualPL {E : Type*} [Add E] [SMul ℝ E] [MeasurableSpace E] (μ : Measure E) (a b : ℝ) : Prop :=
  ∀ f g h : E→ℝ≥0∞, Measurable f → Measurable g → Measurable h →
    (∀ x y, f x^a*g y^b≤h (a • x+b • y)) →
    (∫⁻ x, f x ∂μ)^a*(∫⁻ x, g x ∂μ)^b≤∫⁻ x, h x ∂μ

private theorem lintegral_rpow_min {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) {a b : ℝ} (ha : 0<a) (hb : 0<b)
    {c : ℝ≥0∞} (h : ∀ N : ℕ, (∫⁻ x, min (f x) N ∂μ)^a*(∫⁻ x, min (g x) N ∂μ)^b≤c) :
    (∫⁻ x, f x ∂μ)^a*(∫⁻ x, g x ∂μ)^b≤c := by
  have hlim {v : X→ℝ≥0∞} (hv : Measurable v) :
      Tendsto (fun N : ℕ=>∫⁻ x, min (v x) N ∂μ) atTop (𝓝 (∫⁻ x, v x ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun N=>(hv.min measurable_const).aemeasurable)
      (.of_forall fun _ _ _ hmn=>min_le_min_left _ (Nat.cast_le.2 hmn))
      (.of_forall fun x=>by simpa using (tendsto_const_nhds (x:=v x)).min ENNReal.tendsto_nat_nhds_top)
  by_cases hf0 : ∫⁻ x, f x ∂μ=0
  · simp [hf0,ha]
  by_cases hg0 : ∫⁻ x, g x ∂μ=0
  · simp [hg0,hb]
  exact le_of_tendsto'
    (ENNReal.Tendsto.mul ((hlim hf).ennrpow_const a) (.inl (by simp [hf0,not_lt_of_ge ha.le]))
      ((hlim hg).ennrpow_const b) (.inl (by simp [hg0,not_lt_of_ge hb.le]))) h

theorem actual_PL_real {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    ActualPL (volume:Measure ℝ) a b := by
  intro f g h hf hg hh H
  have hbd (v : ℝ→ℝ≥0∞) (N : ℕ) : ⨆ x, min (v x) N ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (iSup_le fun _=>min_le_right _ _)
  refine lintegral_rpow_min hf hg ha hb (fun N=>pl_real_bounded ha hb hab
    (hf.min measurable_const) (hg.min measurable_const) hh (hbd f N) (hbd g N) fun x y=>?_ )
  exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha.le)
    (ENNReal.rpow_le_rpow (min_le_left _ _) hb.le)).trans (H x y)

theorem ActualPL.map {E F : Type*} [Add E] [SMul ℝ E] [MeasurableSpace E]
    [Add F] [SMul ℝ F] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {a b : ℝ}
    (h : ActualPL μ a b) {φ : E→F} (hφ : MeasurePreserving φ μ ν)
    (hl : ∀ x y, φ (a•x+b•y)=a•φ x+b•φ y) : ActualPL ν a b := by
  intro f g k hf hg hk H
  rw [←hφ.lintegral_comp hf,←hφ.lintegral_comp hg,←hφ.lintegral_comp hk]
  exact h _ _ _ (hf.comp hφ.measurable) (hg.comp hφ.measurable) (hk.comp hφ.measurable)
    (fun x y=>by simpa [hl] using H (φ x) (φ y))

theorem ActualPL.prod {E F : Type*} [Add E] [SMul ℝ E] [MeasurableSpace E]
    [Add F] [SMul ℝ F] [MeasurableSpace F] {μ : Measure E} {ν : Measure F} {a b : ℝ}
    [SigmaFinite ν] (h : ActualPL μ a b) (h' : ActualPL ν a b) : ActualPL (μ.prod ν) a b := by
  intro f g k hf hg hk H
  rw [lintegral_prod _ hf.aemeasurable,lintegral_prod _ hg.aemeasurable,lintegral_prod _ hk.aemeasurable]
  exact h _ _ _ hf.lintegral_prod_right' hg.lintegral_prod_right' hk.lintegral_prod_right'
    (fun x y=>h' _ _ _ (by fun_prop) (by fun_prop) (by fun_prop) (fun z w=>H (x,z) (y,w)))

/-- Full actual finite-dimensional Prékopa–Leindler inequality, ported
from the cited source and checked against this manuscript's old pin. -/
theorem actual_PL_pi {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    ∀ n : ℕ, ActualPL (volume:Measure (RealCoords n)) a b
  | 0=>fun f g h _ _ _ H=>by simpa [volume_pi,Measure.pi_of_empty _ 0] using H 0 0
  | n+1=>by
      have hcons : MeasurePreserving
          (fun x : ℝ×(Fin n→ℝ)=> (Fin.cons x.1 x.2 : Fin (n+1)→ℝ))
          (volume.prod (volume:Measure (RealCoords n))) volume := by
        simpa [RealCoords,volume_pi,MeasurableEquiv.piFinSuccAbove,Fin.insertNthEquiv] using
          MeasurePreserving.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>ℝ) 0)
            (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>(volume:Measure ℝ)) 0)
      exact ((actual_PL_real ha hb hab).prod (actual_PL_pi ha hb hab n)).map hcons
        (fun x y=>funext (Fin.cases (by simp) (by simp)))

/-- True multiplicative Brunn–Minkowski via indicator Prékopa–Leindler. -/
theorem actual_BM_mul {n : ℕ} {S T C : Set (RealCoords n)}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hC : MeasurableSet C)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (hST : a • S+b • T⊆C) :
    volume S^a*volume T^b≤volume C := by
  have H := actual_PL_pi ha hb hab n (S.indicator fun _=>1) (T.indicator fun _=>1)
    (C.indicator fun _=>1) (measurable_const.indicator hS) (measurable_const.indicator hT)
    (measurable_const.indicator hC) (fun x y=>by
      by_cases hx : x∈S <;> by_cases hy : y∈T
      · have hz := hST (add_mem_add (smul_mem_smul_set hx) (smul_mem_smul_set hy))
        simp [hx,hy,hz]
      · simp [hy,hb,hx]
      · simp [hx,ha,hy]
      · simp [hx,ha,hy])
  rw [lintegral_indicator hS,lintegral_indicator hT,lintegral_indicator hC] at H
  simpa [lintegral_const,Measure.restrict_apply MeasurableSet.univ] using H

theorem actual_BM_mul_real {n : ℕ} {S T C : Set (RealCoords n)}
    (hS : IsCompact S) (hT : IsCompact T) (hC : IsCompact C)
    {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (hST : a • S+b • T⊆C) :
    (volume.real S)^a*(volume.real T)^b≤volume.real C := by
  have H := actual_BM_mul hS.measurableSet hT.measurableSet hC.measurableSet ha hb hab hST
  have hf1 : ((volume:Measure (RealCoords n)) S)^a≠⊤ :=
    ENNReal.rpow_ne_top_of_nonneg ha.le hS.measure_ne_top
  have hf2 : ((volume:Measure (RealCoords n)) T)^b≠⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hb.le hT.measure_ne_top
  have h := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top hf1 hf2) hC.measure_ne_top).2 H
  rw [ENNReal.toReal_mul,←ENNReal.toReal_rpow,←ENNReal.toReal_rpow] at h
  exact h

theorem actual_volume_smul {n : ℕ} (S : Set (RealCoords n)) (t : ℝ) :
    volume.real (t • S)=|t|^n*volume.real S := by
  rw [measureReal_def,Measure.addHaar_smul,Module.finrank_fin_fun,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [←abs_pow]
  rfl

theorem actual_volume_add_mono_right {n : ℕ} {S T : Set (RealCoords n)} (hS : IsCompact S)
    (hT : IsCompact T) (hTne : T.Nonempty) : volume.real S≤volume.real (S+T) := by
  obtain ⟨y,hy⟩ := hTne
  have he : volume.real ((fun x : RealCoords n=>x+ -y) ⁻¹' S)=volume.real S :=
    (measurePreserving_add_right (volume:Measure (RealCoords n)) (-y)).measureReal_preimage
      hS.measurableSet.nullMeasurableSet
  rw [←he]
  exact measureReal_mono (fun z hz=> ⟨z+ -y,hz,y,hy,by simp⟩)
    (hS.add hT).measure_ne_top

/-- Actual dimension-root Brunn–Minkowski for all nonempty compact sets,
including zero-volume cases. The proof is a normalization of the genuine
Prékopa–Leindler theorem above. -/
theorem actual_BM_compact {n : ℕ} (hn : 1≤n) {S T : Set (RealCoords n)}
    (hS : IsCompact S) (hT : IsCompact T) (hS0 : S.Nonempty) (hT0 : T.Nonempty) :
    (volume.real S)^(1/(n:ℝ))+(volume.real T)^(1/(n:ℝ))≤(volume.real (S+T))^(1/(n:ℝ)) := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn1 : (n:ℝ)≠0 := hn0.ne'
  have hp : 0<1/(n:ℝ) := by positivity
  by_cases hSzero : volume.real S=0
  · rw [hSzero,Real.zero_rpow hp.ne',zero_add]
    exact Real.rpow_le_rpow measureReal_nonneg (actual_volume_add_mono_right hT hS hS0 |> fun h=>by simpa [add_comm] using h) hp.le
  by_cases hTzero : volume.real T=0
  · rw [hTzero,Real.zero_rpow hp.ne',add_zero]
    exact Real.rpow_le_rpow measureReal_nonneg (actual_volume_add_mono_right hS hT hT0) hp.le
  let u := (volume.real S)^(1/(n:ℝ))
  let v := (volume.real T)^(1/(n:ℝ))
  have hu : 0<u := Real.rpow_pos_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hSzero)) _
  have hv : 0<v := Real.rpow_pos_of_pos (lt_of_le_of_ne measureReal_nonneg (Ne.symm hTzero)) _
  have huv : 0<u+v := add_pos hu hv
  have hu_pow : u^n=volume.real S := by
    dsimp [u]
    rw [←Real.rpow_natCast,←Real.rpow_mul measureReal_nonneg,
      show 1/(n:ℝ)*n=1 by field_simp,Real.rpow_one]
  have hv_pow : v^n=volume.real T := by
    dsimp [v]
    rw [←Real.rpow_natCast,←Real.rpow_mul measureReal_nonneg,
      show 1/(n:ℝ)*n=1 by field_simp,Real.rpow_one]
  have hSu : volume.real (u⁻¹ • S)=1 := by
    rw [actual_volume_smul,abs_of_pos (inv_pos.mpr hu),inv_pow,hu_pow,inv_mul_cancel₀ hSzero]
  have hTv : volume.real (v⁻¹ • T)=1 := by
    rw [actual_volume_smul,abs_of_pos (inv_pos.mpr hv),inv_pow,hv_pow,inv_mul_cancel₀ hTzero]
  have hab : u/(u+v)+v/(u+v)=1 := by rw [←add_div,div_self huv.ne']
  have he : (u/(u+v)) • (u⁻¹ • S)+(v/(u+v)) • (v⁻¹ • T)=(u+v)⁻¹ • (S+T) := by
    rw [smul_smul,smul_smul,show u/(u+v)*u⁻¹=(u+v)⁻¹ by field_simp <;> ring,
      show v/(u+v)*v⁻¹=(u+v)⁻¹ by field_simp <;> ring,smul_add]
  have H := actual_BM_mul_real (hS.smul u⁻¹) (hT.smul v⁻¹)
    ((hS.add hT).smul (u+v)⁻¹) (div_pos hu huv) (div_pos hv huv) hab (le_of_eq he)
  rw [hSu,hTv,Real.one_rpow,Real.one_rpow,one_mul,actual_volume_smul,
    abs_of_pos (inv_pos.mpr huv),inv_pow] at H
  have hpow : (u+v)^n≤volume.real (S+T) := by
    exact (le_div_iff₀ (pow_pos huv n)).1 (by simpa [div_eq_inv_mul] using H) |> fun h=>by simpa using h
  have H' := Real.rpow_le_rpow (pow_nonneg huv.le n) hpow hp.le
  rw [←Real.rpow_natCast,←Real.rpow_mul huv.le,
    show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one] at H'
  exact H'

/-- Genuine affine-combination form, used for convex-body probabilities. -/
theorem actual_BM_compact_mix {n : ℕ} (hn : 1≤n) {S T : Set (RealCoords n)}
    (hS : IsCompact S) (hT : IsCompact T) (hS0 : S.Nonempty) (hT0 : T.Nonempty)
    {s : ℝ} (hs : 0≤s) (hs1 : s≤1) :
    (1-s)*(volume.real S)^(1/(n:ℝ))+s*(volume.real T)^(1/(n:ℝ))≤
      (volume.real ((1-s) • S+s • T))^(1/(n:ℝ)) := by
  have H := actual_BM_compact hn (hS.smul (1-s)) (hT.smul s) (hS0.smul_set) (hT0.smul_set)
  have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  have hs' : 0≤1-s := by linarith
  rw [actual_volume_smul,actual_volume_smul,abs_of_nonneg hs,abs_of_nonneg hs',
      Real.mul_rpow (pow_nonneg hs' _) measureReal_nonneg,Real.mul_rpow (pow_nonneg hs _) measureReal_nonneg,
      ←Real.rpow_natCast,←Real.rpow_mul hs',←Real.rpow_natCast,←Real.rpow_mul hs,
      show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one,Real.rpow_one] at H
  exact H
theorem actual_normalizedVolume_real {n : ℕ} {K S : Set (RealCoords n)} (hS : MeasurableSet S) :
    (normalizedVolume K).real S=volume.real (S∩K)/volume.real K := by
  rw [normalizedVolume,measureReal_def,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hS,
    ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

theorem actual_body_volume_pos {n : ℕ} {K : Set (RealCoords n)} (hK : IsConvexBody K) :
    0<volume.real K := ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hK.2.2).trans_le (measure_mono interior_subset)).ne'
      hK.1.measure_ne_top

/-- Exact 1/n-concavity, compact sources, in the manuscript's genuine
normalized convex-body probability (no Brunn–Minkowski assumption). -/
theorem actual_body_compact_power_mix {n : ℕ} (hn : 1≤n) {K : Set (RealCoords n)} (hK : IsConvexBody K)
    {A B C : Set (RealCoords n)} (hA : IsCompact A) (hB : IsCompact B)
    (hAn : (A∩K).Nonempty) (hBn : (B∩K).Nonempty) (hC : MeasurableSet C)
    {s : ℝ} (hs : 0≤s) (hs1 : s≤1) (hTarget : (1-s) • A+s • B⊆C) :
    (1-s)*((normalizedVolume K).real A)^(1/(n:ℝ)) +
      s*((normalizedVolume K).real B)^(1/(n:ℝ)) ≤
      ((normalizedVolume K).real C)^(1/(n:ℝ)) := by
  have hKp := actual_body_volume_pos hK
  have hp : 0<1/(n:ℝ) := by positivity
  have H := actual_BM_compact_mix hn (hA.inter_right hK.1.isClosed)
    (hB.inter_right hK.1.isClosed) hAn hBn hs hs1
  have hsub : (1-s) • (A∩K)+s • (B∩K)⊆C∩K := by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp hb
    exact ⟨hTarget (add_mem_add (smul_mem_smul_set hx.1) (smul_mem_smul_set hy.1)),
      hK.2.1 hx.2 hy.2 (by linarith) hs (by ring)⟩
  have H' := H.trans (Real.rpow_le_rpow measureReal_nonneg
    (measureReal_mono (μ:=volume) hsub (measure_ne_top_of_subset inter_subset_right hK.1.measure_ne_top)) hp.le)
  rw [actual_normalizedVolume_real hA.measurableSet,actual_normalizedVolume_real hB.measurableSet,
    actual_normalizedVolume_real hC,Real.div_rpow measureReal_nonneg hKp.le,
    Real.div_rpow measureReal_nonneg hKp.le,Real.div_rpow measureReal_nonneg hKp.le]
  have hd := div_le_div_of_nonneg_right H' (Real.rpow_nonneg hKp.le (1/(n:ℝ)))
  convert hd using 1 <;> ring

/-- Exact 1/n-concavity extended to all positive-measure measurable source
pairs by actual compact approximants. This is the appropriate geometric
body hypothesis; no arbitrary inputs or target bounds are assumed. -/
theorem actual_body_measurable_power_mix {n : ℕ} (hn : 1≤n) {K : Set (RealCoords n)} (hK : IsConvexBody K)
    {A B C : Set (RealCoords n)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAn : 0<(normalizedVolume K).real A) (hBn : 0<(normalizedVolume K).real B)
    (hC : MeasurableSet C) {s : ℝ} (hs : 0≤s) (hs1 : s≤1)
    (hTarget : (1-s) • A+s • B⊆C) :
    (1-s)*((normalizedVolume K).real A)^(1/(n:ℝ)) +
      s*((normalizedVolume K).real B)^(1/(n:ℝ)) ≤
      ((normalizedVolume K).real C)^(1/(n:ℝ)) := by
  let μ := normalizedVolume K
  letI : IsProbabilityMeasure μ := normalizedVolume_probability hK
  have hex : ∀ (S : Set (RealCoords n)), MeasurableSet S → 0<μ.real S → ∀ N : ℕ,
      ∃ L⊆S, IsCompact L ∧ (L∩K).Nonempty ∧ μ.real S-1/((N:ℝ)+1)<μ.real L := by
    intro S hS hSp N
    have hne : (S∩K).Nonempty := by
      have he : μ.real S=volume.real (S∩K)/volume.real K := actual_normalizedVolume_real hS
      rw [he] at hSp
      by_contra! h
      rw [h] at hSp
      simp at hSp
    obtain ⟨x,hx⟩ := hne
    obtain ⟨L,hLS,hL,hLt⟩ := hS.exists_isCompact_lt_add (μ:=μ) (measure_ne_top μ S)
      (ε:=ENNReal.ofReal (1/((N:ℝ)+1))) (by positivity)
    have hR := (ENNReal.toReal_lt_toReal (measure_ne_top μ S)
      (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ L,ENNReal.ofReal_ne_top⟩)).2 hLt
    rw [ENNReal.toReal_add (measure_ne_top μ L) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (by positivity)] at hR
    refine ⟨insert x L,insert_subset hx.1 hLS,hL.insert x,⟨x,mem_insert x L,hx.2⟩,?_⟩
    change μ.real S<μ.real L+1/((N:ℝ)+1) at hR
    exact (show μ.real S-1/((N:ℝ)+1)<μ.real L by linarith).trans_le
      (measureReal_mono (subset_insert x L))
  choose A' hA's hA'c hA'n hA'l using hex A hA hAn
  choose B' hB's hB'c hB'n hB'l using hex B hB hBn
  have hlim : ∀ (S : Set (RealCoords n)) (L : ℕ→Set (RealCoords n)),
      (∀ N, L N⊆S) → (∀ N : ℕ, μ.real S-1/((N:ℝ)+1)<μ.real (L N)) →
        Tendsto (fun N=>μ.real (L N)) atTop (𝓝 (μ.real S)) := by
    intro S L hLS hLl
    have hlo : Tendsto (fun N : ℕ=>μ.real S-1/((N:ℝ)+1)) atTop (𝓝 (μ.real S)) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x:=μ.real S)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun N=>(hLl N).le) (fun N=>measureReal_mono (hLS N))
  have hAl := hlim A A' hA's hA'l
  have hBl := hlim B B' hB's hB'l
  have hpow : Continuous (fun z : ℝ=>z^(1/(n:ℝ))) := Real.continuous_rpow_const (by positivity)
  have hsum := (tendsto_const_nhds (x:=1-s) |>.mul (hpow.continuousAt.tendsto.comp hAl)).add
    ((tendsto_const_nhds (x:=s)).mul (hpow.continuousAt.tendsto.comp hBl))
  apply le_of_tendsto hsum
  apply Eventually.of_forall
  intro N
  exact actual_body_compact_power_mix hn hK (hA'c N) (hB'c N) (hA'n N) (hB'n N) hC hs hs1
    ((add_subset_add (smul_set_mono (hA's N)) (smul_set_mono (hB's N))).trans hTarget)

end
end R193.Actual
