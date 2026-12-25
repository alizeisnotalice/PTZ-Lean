import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.ContinuousMap.CompactlySupported
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap CompactlySupported CompactlySupportedContinuousMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {X:Type*} [TopologicalSpace X]

def CcSupBound (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) (C:ℝ):Prop:=
  ∀ f:C_c(X,ℝ),∀ B:ℝ,0≤B→(∀ x,|f x|≤B)→|L f|≤C*B

def CcPositiveAux (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) (f:C_c(X,ℝ)):ℝ:=
  sSup (L '' Icc 0 f)

lemma CcPositiveAux_nonempty (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {f:C_c(X,ℝ)} (hf:0≤f):
    (L '' Icc 0 f).Nonempty:=⟨L 0,Set.mem_image_of_mem L ⟨le_rfl,hf⟩⟩

lemma CcPositiveAux_bdd (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)):BddAbove (L '' Icc 0 f):=by
  obtain ⟨B,hB⟩:=f.hasCompactSupport.exists_bound_of_continuous f.continuous
  refine ⟨C*max B 0,?_⟩
  rintro y ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (hL g _ (le_max_right _ _) (fun x=>by
    have h0:0 ≤ g x:=hg.1 x
    have hgf:g x≤f x:=hg.2 x
    rw [abs_of_nonneg h0]
    exact hgf.trans ((le_abs_self _).trans ((hB x).trans (le_max_left _ _)))))

lemma CcPositiveAux_ge (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hg:0≤g) (hgf:g≤f):L g≤CcPositiveAux L f:=
  le_csSup (CcPositiveAux_bdd L hL f) ⟨g,⟨hg,hgf⟩,rfl⟩

lemma CcPositiveAux_nonneg (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤f):0≤CcPositiveAux L f:=by
  simpa only [map_zero] using CcPositiveAux_ge L hL (g:=0) le_rfl hf

lemma CcPositiveAux_bound (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤f) {B:ℝ} (hB:0≤B) (hb:∀ x,f x≤B):
    CcPositiveAux L f≤C*B:=by
  apply csSup_le (CcPositiveAux_nonempty L hf)
  rintro y ⟨g,hg,rfl⟩
  exact (le_abs_self _).trans (hL g B hB (fun x=>by rw [abs_of_nonneg (hg.1 x)];exact (hg.2 x).trans (hb x)))

lemma CcPositiveAux_mono (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hf:0≤f) (hfg:f≤g):CcPositiveAux L f≤CcPositiveAux L g:=by
  apply csSup_le (CcPositiveAux_nonempty L hf)
  rintro y ⟨h,hh,rfl⟩
  exact CcPositiveAux_ge L hL hh.1 (hh.2.trans hfg)

lemma CcPositiveAux_zero (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C):
    CcPositiveAux L 0=0:=by
  have H:=CcPositiveAux_bound L hL (f:=0) le_rfl (B:=0) le_rfl (fun x=>le_rfl)
  rw [mul_zero] at H
  exact le_antisymm H (CcPositiveAux_nonneg L hL le_rfl)

lemma CcPositiveAux_add (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f g:C_c(X,ℝ)} (hf:0≤f) (hg:0≤g):
    CcPositiveAux L (f+g)=CcPositiveAux L f+CcPositiveAux L g:=by
  have hfg:0≤f+g:=fun x=>add_nonneg (hf x) (hg x)
  apply le_antisymm
  · apply csSup_le (CcPositiveAux_nonempty L hfg)
    rintro y ⟨h,hh,rfl⟩
    let h1:=h⊓f
    let h2:=h-h1
    have h10:0≤h1:=le_inf hh.1 hf
    have h1f:h1≤f:=inf_le_right
    have h20:0≤h2:=by
      intro x
      change 0≤h x-min (h x) (f x)
      exact sub_nonneg.mpr (min_le_left _ _)
    have h2g:h2≤g:=by
      intro x
      change h x-min (h x) (f x)≤g x
      rcases le_total (h x) (f x) with hx|hx
      · rw [min_eq_left hx,_root_.sub_self];exact hg x
      · rw [min_eq_right hx]
        have H:=hh.2 x
        change h x≤f x+g x at H
        linarith
    have hEq:h=h1+h2:=by unfold h2;abel
    rw [hEq,map_add]
    exact add_le_add (CcPositiveAux_ge L hL h10 h1f) (CcPositiveAux_ge L hL h20 h2g)
  · have Hf:∀ a∈L '' Icc 0 f,a+CcPositiveAux L g≤CcPositiveAux L (f+g):=by
      rintro a ⟨h,hh,rfl⟩
      have Hg:CcPositiveAux L g≤CcPositiveAux L (f+g)-L h:=by
        apply csSup_le (CcPositiveAux_nonempty L hg)
        rintro b ⟨k,hk,rfl⟩
        have hk0:0≤h+k:=fun x=>add_nonneg (hh.1 x) (hk.1 x)
        have hkfg:h+k≤f+g:=fun x=>add_le_add (hh.2 x) (hk.2 x)
        have H:=CcPositiveAux_ge L hL hk0 hkfg
        rw [map_add] at H
        linarith
      linarith
    have HH:CcPositiveAux L f≤CcPositiveAux L (f+g)-CcPositiveAux L g:=by
      apply csSup_le (CcPositiveAux_nonempty L hf)
      intro a ha
      have H:=Hf a ha
      linarith
    linarith

lemma CcPositiveAux_smul (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤f) {c:ℝ} (hc:0≤c):CcPositiveAux L (c • f)=c*CcPositiveAux L f:=by
  rcases hc.eq_or_lt with h|h
  · rw [←h,zero_smul,zero_mul,CcPositiveAux_zero L hL]
  have hcf:0≤c•f:=fun x=>mul_nonneg hc (hf x)
  apply le_antisymm
  · apply csSup_le (CcPositiveAux_nonempty L hcf)
    rintro y ⟨g,hg,rfl⟩
    have hg0:0≤c⁻¹•g:=fun x=>mul_nonneg (inv_nonneg.mpr hc) (hg.1 x)
    have hgf:c⁻¹•g≤f:=by
      intro x
      change c⁻¹*g x≤f x
      rw [inv_mul_le_iff₀ h]
      simpa only [mul_comm] using hg.2 x
    have H:=CcPositiveAux_ge L hL hg0 hgf
    rw [map_smul,smul_eq_mul] at H
    exact (inv_mul_le_iff₀ h).mp H
  · have H:CcPositiveAux L f ≤ (CcPositiveAux L (c•f))/c:=by
      apply csSup_le (CcPositiveAux_nonempty L hf)
      rintro y ⟨g,hg,rfl⟩
      apply (le_div_iff₀ h).mpr
      have h1:0≤c•g:=fun x=>mul_nonneg hc (hg.1 x)
      have h2:c•g≤c•f:=fun x=>mul_le_mul_of_nonneg_left (hg.2 x) hc
      have HH:=CcPositiveAux_ge L hL h1 h2
      rwa [map_smul,smul_eq_mul,mul_comm c] at HH
    simpa only [mul_comm c] using (le_div_iff₀ h).mp H

def CcPosPart (f:C_c(X,ℝ)):C_c(X,ℝ):=f⊔0
def CcNegPart (f:C_c(X,ℝ)):C_c(X,ℝ):=(-f)⊔0
lemma CcPosPart_nonneg (f:C_c(X,ℝ)):0≤CcPosPart f:=le_sup_right
lemma CcNegPart_nonneg (f:C_c(X,ℝ)):0≤CcNegPart f:=le_sup_right
lemma CcPart_sub (f:C_c(X,ℝ)):CcPosPart f-CcNegPart f=f:=by
  ext x
  change max (f x) 0-max (-f x) 0=f x
  rcases le_total (f x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (by linarith:0≤ -f x)];ring
  · rw [max_eq_left h,max_eq_right (by linarith: -f x ≤ 0)];ring

/-- The genuine Jordan positive functional, constructed by pointwise
Riesz decomposition on compactly supported continuous real functions. -/
def CcPositivePart (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C):C_c(X,ℝ)→ₗ[ℝ] ℝ where
  toFun f:=CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f)
  map_add' f g:=by
    have H:(CcPosPart (f+g)+CcNegPart f)+CcNegPart g=
        (CcNegPart (f+g)+CcPosPart f)+CcPosPart g:=by
      -- compare pointwise, avoiding any Archimedean constraint on functions
      ext x
      have E1:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub f)
      have E2:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub g)
      have E3:=congrArg (fun h:C_c(X,ℝ)=>h x) (CcPart_sub (f+g))
      dsimp at E1 E2 E3
      change CcPosPart (f+g) x+CcNegPart f x+CcNegPart g x=
        CcNegPart (f+g) x+CcPosPart f x+CcPosPart g x
      linarith
    have H1:=congrArg (CcPositiveAux L) H
    simp_rw [CcPositiveAux_add L hL (show 0≤CcPosPart (f+g)+CcNegPart f from fun x=>add_nonneg (CcPosPart_nonneg _ x) (CcNegPart_nonneg _ x)) (CcNegPart_nonneg _),
      CcPositiveAux_add L hL (show 0≤CcNegPart (f+g)+CcPosPart f from fun x=>add_nonneg (CcNegPart_nonneg _ x) (CcPosPart_nonneg _ x)) (CcPosPart_nonneg _),
      CcPositiveAux_add L hL (CcPosPart_nonneg _) (CcNegPart_nonneg _),CcPositiveAux_add L hL (CcNegPart_nonneg _) (CcPosPart_nonneg _)] at H1
    change CcPositiveAux L (CcPosPart (f+g))-CcPositiveAux L (CcNegPart (f+g))=
      (CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))+(CcPositiveAux L (CcPosPart g)-CcPositiveAux L (CcNegPart g))
    linarith
  map_smul' c f:=by
    rcases le_total 0 c with hc|hc
    · have hp:CcPosPart (c•f)=c•CcPosPart f:=by
        ext x
        change max (c*f x) 0=c*max (f x) 0
        rw [mul_max_of_nonneg _ _ hc,mul_zero]
      have hn:CcNegPart (c•f)=c•CcNegPart f:=by
        ext x
        change max (-(c*f x)) 0=c*max (-f x) 0
        rw [mul_max_of_nonneg _ _ hc,mul_zero,mul_neg]
      change CcPositiveAux L (CcPosPart (c•f))-CcPositiveAux L (CcNegPart (c•f))=c*(CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))
      rw [hp,hn,CcPositiveAux_smul L hL (CcPosPart_nonneg _) hc,CcPositiveAux_smul L hL (CcNegPart_nonneg _) hc]
      ring
    · have hc':0≤ -c:=neg_nonneg.mpr hc
      have hp:CcPosPart (c•f)=(-c)•CcNegPart f:=by
        ext x
        change max (c*f x) 0=(-c)*max (-f x) 0
        rw [mul_max_of_nonneg _ _ hc',mul_zero,neg_mul_neg]
      have hn:CcNegPart (c•f)=(-c)•CcPosPart f:=by
        ext x
        change max (-(c*f x)) 0=(-c)*max (f x) 0
        rw [mul_max_of_nonneg _ _ hc',mul_zero,neg_mul]
      change CcPositiveAux L (CcPosPart (c•f))-CcPositiveAux L (CcNegPart (c•f))=c*(CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f))
      rw [hp,hn,CcPositiveAux_smul L hL (CcNegPart_nonneg _) hc',CcPositiveAux_smul L hL (CcPosPart_nonneg _) hc']
      ring

lemma CcPositivePart_eq_aux (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    {f:C_c(X,ℝ)} (hf:0≤f):CcPositivePart L hL f=CcPositiveAux L f:=by
  have hp:CcPosPart f=f:=sup_eq_left.mpr hf
  have hn:CcNegPart f=0:=by
    apply sup_eq_right.mpr
    intro x
    exact neg_nonpos.mpr (hf x)
  change CcPositiveAux L (CcPosPart f)-CcPositiveAux L (CcNegPart f)=_
  rw [hp,hn,CcPositiveAux_zero L hL,sub_zero]

lemma CcPositivePart_pos (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)) (hf:0≤f):0≤CcPositivePart L hL f:=by
  rw [CcPositivePart_eq_aux L hL hf]
  exact CcPositiveAux_nonneg L hL hf

lemma CcNegativePart_pos (L:C_c(X,ℝ)→ₗ[ℝ] ℝ) {C:ℝ} (hL:CcSupBound L C)
    (f:C_c(X,ℝ)) (hf:0≤f):0≤(CcPositivePart L hL-L) f:=by
  change 0≤CcPositivePart L hL f-L f
  rw [CcPositivePart_eq_aux L hL hf]
  exact sub_nonneg.mpr (CcPositiveAux_ge L hL hf le_rfl)

end
end R136
