import R339.CSWZFurstLocalBranchGain
import R339.CSWZBranchLinear
import R339.CSWZBranchScheduleBudget
import R339.CSWZUniformZoomProfile
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal
noncomputable section
set_option maxHeartbeats 5000000

/-- A universal pair of actual local estimates, one from the
critical KT exponent and one from the completely proved regular
sticky argument. Neither estimate is defined through a branching
surrogate for the affine-cell family. -/
def ActualLocalBranchGains (B k m:ℕ)(s η r a ξ:ℝ)(J:ℕ):Prop:=
  ∀h ≥ J,∀U:Finset (Param (k+m)),GridPoints (baseScale B h) U→CubeUniform B h U→
    (∀p∈U,∀i,0 ≤ p i∧p i < 1)→∀C:ℝ,0 < C→C ≤ (baseScale B h)^(-a)→
    ((∀i ≤ h,cubeBranchLog B U h-cubeBranchLog B U i ≤ (k:ℝ)*((h:ℝ)-(i:ℝ))+ξ*(h:ℝ))→
      DenseFurstGain B k m h U s C (cubeBranchLog B U h-(a+η+r)*(h:ℝ))) ∧
    (∀t∈Icc (0:ℝ) ((k+m:ℕ):ℝ),
      (∀i ≤ h,|cubeBranchLog B U i-t*(i:ℝ)| ≤ ξ*(h:ℝ))→
      DenseFurstGain B k m h U s C ((min t (k:ℝ)-r)*(h:ℝ)))

theorem actual_uniform_local_branch_gains {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m)
    {s η r:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hr:0 < r)
    (hKT:PositiveKTFurst B k m s η):
    ∃a ξ:ℝ,0 < a∧a ≤ r∧0 < ξ∧ξ*((k+m:ℕ):ℝ)+ξ*(k:ℝ)+ξ ≤ r∧
      ∃J:ℕ,ActualLocalBranchGains B k m s η r a ξ J:=by
  let D:ℝ:=((k+m:ℕ):ℝ)
  obtain ⟨εK,JK,hεK,hKS⟩:=hKT r hr
  obtain ⟨εR,hεR,JR,hRS⟩:=actual_regular_furst_uniform_exponent hk hm D s r (by positivity) hs hs1 hr
  let ε:=min εK εR
  have hε:0 < ε:=lt_min hεK hεR
  let a:=min r (ε/4)
  let ξ:=min (r/(D+k+1)) (ε/8)
  have ha:0 < a:=lt_min hr (by positivity)
  have har:a ≤ r:=min_le_left _ _
  have hξ:0 < ξ:=lt_min (by positivity) (by positivity)
  have hξr:ξ*(D+k+1) ≤ r:=(le_div_iff₀ (by positivity:D+k+1>0)).mp (min_le_left _ _)
  have hA:a ≤ ε/4:=min_le_right _ _
  have hX:ξ ≤ ε/8:=min_le_right _ _
  obtain ⟨JC,hCS⟩:=actual_branch_local_constants (d:=k+m) (k:=k) hB (D:=D)
    (by positivity) ha.le hξ.le (ε:=ε) (by linarith only [hA,hX,hε]) (by linarith only [hX,hε])
  refine ⟨a,ξ,ha,har,hξ,by change ξ*D+ξ*k+ξ ≤ r;nlinarith only [hξr],max JC (max JK JR),?_⟩
  intro h hh U hUg hU hHalf C hC hCA
  have hBox:∀p∈U,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  have hJc:JC ≤ h:=(le_max_left _ _).trans hh
  have hJk:JK ≤ h:=((le_max_left _ _).trans (le_max_right _ _)).trans hh
  have hJr:JR ≤ B*h:=((le_max_right _ _).trans (le_max_right _ _)).trans (hh.trans (by simpa using Nat.mul_le_mul_right h (show 1 ≤ B by omega)))
  have Hkpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εK):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εK from min_le_left _ _])
  have HRpow:(baseScale B h)^(-ε) ≤ (baseScale B h)^(-εR):=
    Real.rpow_le_rpow_of_exponent_ge (baseScale_pos B h) (dyScale_le_one _) (by linarith only [show ε ≤ εR from min_le_right _ _])
  constructor
  · intro hTail
    have H:=hCS h hJc 0 ⟨le_rfl,by positivity⟩ C hCA
    have hDen:C ≤ Real.exp (macroLog B*(a*(h:ℝ))):=by
      rw [←show (baseScale B h)^(-a)=Real.exp (macroLog B*(a*(h:ℝ))) by rw [baseScale_macroExp];congr 1;ring]
      exact hCA
    have HG:=actual_dense_branch_KT_gain hB hUg hU hHalf s C εK ξ (η+r) (a*(h:ℝ))
      hC (H.1.trans Hkpow) hDen (H.2.1.trans Hkpow) hTail (hKS h hJk)
    convert HG using 1 <;> ring
  · intro t ht hNear
    have H:=hCS h hJc t ht C hCA
    exact actual_dense_branch_regular_gain hB hUg hU hBox s C εR ξ t r ht.1 hξ.le hC.le
      (H.1.trans HRpow) (H.2.2.trans HRpow) hNear (hRS t ht (B*h) hJr)

lemma branchSlope_mem_range {f:ℝ→ℝ}{D:ℝ≥0}(hm:Monotone f)(hL:LipschitzWith D f){a b:ℝ}(hab:a < b):
    branchSlope f a b∈Icc (0:ℝ) (D:ℝ):=by
  unfold branchSlope
  refine ⟨div_nonneg (sub_nonneg.mpr (hm hab.le)) (sub_nonneg.mpr hab.le),?_⟩
  apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
  have H:=hL.dist_le_mul b a
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hm hab.le)),abs_of_pos (sub_pos.mpr hab)] at H
  exact H

/-- Exact reference-tree zoom transfers each selected interval's
continuous branch estimates to the genuine normalized point set.
No assumption that the daughter subconfiguration fills its cell. -/
theorem actual_zoom_local_branch_gains {B k m j a b:ℕ}(hB:0 < B)(hab:a < b)(hb:b ≤ j)
    {U:Finset (Param (k+m))}(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (f:ℝ→ℝ)(hf:∀i ≤ j,f (i:ℝ)=cubeBranchLog B U i)
    {s η r A ξ C:ℝ}{J:ℕ}(hLoc:ActualLocalBranchGains B k m s η r A ξ J)
    (hJ:J ≤ b-a)(hC:0 < C)(hCa:C ≤ (baseScale B (b-a))^(-A))
    {q:Param (k+m)}(hq:q∈cubeParent B a U):
    ((∀x∈Icc (a:ℝ) (b:ℝ),f b-f x ≤ (k:ℝ)*((b:ℝ)-x)+ξ*((b:ℝ)-(a:ℝ)))→
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s C
        (f b-f a-(A+η+r)*((b:ℝ)-(a:ℝ)))) ∧
    (∀t∈Icc (0:ℝ) ((k+m:ℕ):ℝ),
      (∀x∈Icc (a:ℝ) (b:ℝ),|f x-f a-t*(x-a)| ≤ ξ*((b:ℝ)-(a:ℝ)))→
      DenseFurstGain B k m (b-a) (uniformZoomLevel B a (b-a) U q) s C
        ((min t (k:ℝ)-r)*((b:ℝ)-(a:ℝ)))):=by
  let l:=b-a
  let V:=uniformZoomLevel B a l U q
  have hAb:a+l=b:=by unfold l;omega
  have hal:a+l ≤ j:=by rw [hAb];exact hb
  have hAc:a ≤ j:=by omega
  have hG:=uniformZoom_grid_half (B:=B) (n:=j) (U:=U) hal q
  have hVu:CubeUniform B l V:=(uniformZoom_actual hUg hU hAc hq l (by omega)).1
  have H:=hLoc l hJ V hG.1 hVu hG.2 C hC hCa
  have hLog:=uniformZoom_branchLog hB hUg hU hal hq
  have hTerm:cubeBranchLog B V l=f b-f a:=by rw [hLog l le_rfl,hAb,←hf b hb,←hf a hAc]
  have hWidth:(l:ℝ)=(b:ℝ)-(a:ℝ):=by unfold l;exact Nat.cast_sub hab.le
  constructor
  · intro hTail
    have HH:∀i ≤ l,cubeBranchLog B V l-cubeBranchLog B V i ≤ (k:ℝ)*((l:ℝ)-(i:ℝ))+ξ*(l:ℝ):=by
      intro i hi
      have hAi:a+i ≤ b:=by omega
      have hx:(a:ℝ)+(i:ℝ)∈Icc (a:ℝ) (b:ℝ):=⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by exact_mod_cast hAi⟩
      have H0:=hTail _ hx
      rw [hTerm,hLog i hi,←hf (a+i) (hAi.trans hb),←hf a hAc,Nat.cast_add,hWidth]
      linarith only [H0]
    simpa only [hTerm,hWidth,V,l] using H.1 HH
  · intro t ht hNear
    have HH:∀i ≤ l,|cubeBranchLog B V i-t*(i:ℝ)| ≤ ξ*(l:ℝ):=by
      intro i hi
      have hAi:a+i ≤ b:=by omega
      have hx:(a:ℝ)+(i:ℝ)∈Icc (a:ℝ) (b:ℝ):=⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by exact_mod_cast hAi⟩
      have H0:=hNear _ hx
      rw [hLog i hi,←hf (a+i) (hAi.trans hb),←hf a hAc,Nat.cast_add,hWidth]
      convert H0 using 1 <;> congr 2 <;> ring
    simpa only [hWidth,V,l] using H.2 t ht HH
end
end R339.CSWZ
