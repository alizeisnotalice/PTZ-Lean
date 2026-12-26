import Directional.AnnularTransport
namespace Directional
open Set Filter
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1800000

def reciprocalMap (p x:ℝ):ℝ:=1/(x-p)
def poleDomain (p:ℝ):Set ℝ:={x|x≠p}

lemma reciprocal_abs (p x:ℝ):|reciprocalMap p x|=1/|x-p|:=by
  unfold reciprocalMap;rw [abs_div,abs_one]

lemma reciprocal_diff_abs {p x a:ℝ} (hx:x≠p) (ha:a≠p):
    |reciprocalMap p x-reciprocalMap p a|=|x-a| /(|x-p| *|a-p|):=by
  unfold reciprocalMap
  rw [show 1/(x-p)-1/(a-p)=(a-x)/((x-p)*(a-p)) by field_simp [sub_ne_zero.mpr hx,sub_ne_zero.mpr ha] <;> ring,
    abs_div,abs_mul,abs_sub_comm a x]

lemma radius_near (p a x:ℝ) (hx:|x-a| ≤ |a-p| /2):
    |a-p| /2 ≤ |x-p| ∧ |x-p| ≤ 3*|a-p| /2:=by
  have h1:=abs_sub_abs_le_abs_sub (a-p) (a-x)
  rw [show a-p-(a-x)=x-p by ring,abs_sub_comm a x] at h1
  have h2:=abs_add (x-a) (a-p)
  rw [show x-a+(a-p)=x-p by ring] at h2
  constructor <;> linarith

lemma radius_far (p a x:ℝ) (hx:2*|a-p| ≤ |x-a|):
    |x-a| /2 ≤ |x-p| ∧ |x-p| ≤ 3*|x-a| /2:=by
  have h1:=abs_sub_abs_le_abs_sub (x-a) (p-a)
  rw [show x-a-(p-a)=x-p by ring,abs_sub_comm p a] at h1
  have h2:=abs_add (x-a) (a-p)
  rw [show x-a+(a-p)=x-p by ring] at h2
  constructor <;> linarith

lemma near_radius_pull {p a x s:ℝ} (hs:0<s) (hx:x≠p) (ha:a≠p)
    (hnear:|x-a| ≤ |a-p| /2)
    (hlo:s ≤ |reciprocalMap p x-reciprocalMap p a|)
    (hhi:|reciprocalMap p x-reciprocalMap p a|<2*s):
    let r:=s*(|a-p|^2/2)
    r ≤ |x-a| ∧ |x-a| ≤ 16*r:=by
  dsimp
  have hb:0 < |a-p|:=abs_pos.mpr (sub_ne_zero.mpr ha)
  have hd:0 < |x-p|:=abs_pos.mpr (sub_ne_zero.mpr hx)
  have hdp:0 < |x-p| *|a-p|:=mul_pos hd hb
  have H:=radius_near p a x hnear
  rw [reciprocal_diff_abs hx ha] at hlo hhi
  have h1: s*(|x-p| *|a-p|) ≤ |x-a|:=(le_div_iff₀ hdp).mp hlo
  have h2: |x-a|<(2*s)*(|x-p| *|a-p|):=(div_lt_iff₀ hdp).mp hhi
  have h3:=mul_le_mul_of_nonneg_right H.1 hb.le
  have h4:=mul_le_mul_of_nonneg_right H.2 hb.le
  constructor
  · have HH:=mul_le_mul_of_nonneg_left h3 hs.le
    nlinarith
  · have HH:=mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2*s by positivity)
    nlinarith [mul_nonneg hs.le (sq_nonneg |a-p|)]

lemma far_radius_pull {p a x s:ℝ} (hs:0<s) (hx:x≠p)
    (hfar:2*|a-p| ≤ |x-a|)
    (hlo:s ≤ |reciprocalMap p x-0|)
    (hhi:|reciprocalMap p x-0|<2*s):
    let r:=1/(3*s)
    r ≤ |x-a| ∧ |x-a| ≤ 16*r:=by
  dsimp
  have hd:0 < |x-p|:=abs_pos.mpr (sub_ne_zero.mpr hx)
  have H:=radius_far p a x hfar
  rw [sub_zero,reciprocal_abs] at hlo hhi
  have h1:s*|x-p| ≤ 1:=(le_div_iff₀ hd).mp hlo
  have h2:1<(2*s)*|x-p|:=(div_lt_iff₀ hd).mp hhi
  constructor
  · apply (div_le_iff₀ (by positivity:0<3*s)).mpr
    have hh:=mul_le_mul_of_nonneg_left H.2 (show 0 ≤ 2*s by positivity)
    nlinarith
  · rw [←mul_div_assoc]
    apply (le_div_iff₀ (by positivity:0<3*s)).mpr
    have hh:=mul_le_mul_of_nonneg_left H.1 hs.le
    nlinarith

/-- Reciprocal map with pole removed, actual near/far/intermediate
pieces. This is the source inversion proof with uniform six-annulus
budget, even as the old center approaches the pole. -/
theorem reciprocal_annular_transport (p:ℝ):
    AnnularTransport (reciprocalMap p) (poleDomain p):=by
  intro a
  by_cases ha:a=p
  · refine ⟨fun _=>univ,fun _=>0,fun x _=>mem_iUnion.mpr ⟨0,mem_univ x⟩,?_⟩
    intro i j
    let s:ℝ:=(2:ℝ)^j
    have hs:0<s:=zpow_pos (by norm_num) _
    obtain ⟨k,hk⟩:=annulus_band_six a (1/(3*s)) (by positivity)
    refine ⟨k,fun x hx=>hk ?_⟩
    have hfar:2*|a-p| ≤ |x-a|:=by rw [ha,sub_self,abs_zero,mul_zero];exact abs_nonneg _
    exact far_radius_pull hs hx.1 hfar hx.2.2.1 (annulus_upper hx.2.2)
  · let near:Set ℝ:={x| |x-a| ≤ |a-p| /2}
    let far:Set ℝ:={x|2*|a-p| ≤ |x-a|}
    let mid:Set ℝ:=(near∪far)ᶜ
    let P:Fin 3→Set ℝ:=![near,far,mid]
    let b:Fin 3→ℝ:=![reciprocalMap p a,0,0]
    refine ⟨P,b,?_,?_⟩
    · intro x hx
      by_cases hn:x∈near
      · exact mem_iUnion.mpr ⟨0,hn⟩
      · by_cases hf:x∈far
        · exact mem_iUnion.mpr ⟨1,hf⟩
        · exact mem_iUnion.mpr ⟨2,fun H=>H.elim hn hf⟩
    · intro i j
      let s:ℝ:=(2:ℝ)^j
      have hs:0<s:=zpow_pos (by norm_num) _
      have hb:0 < |a-p|:=abs_pos.mpr (sub_ne_zero.mpr ha)
      fin_cases i
      · let r:=s*(|a-p|^2/2)
        have hr:0<r:=by dsimp [r];positivity
        obtain ⟨k,hk⟩:=annulus_band_six a r hr
        refine ⟨k,fun x hx=>hk ?_⟩
        exact near_radius_pull hs hx.1 ha hx.2.1 hx.2.2.1 (annulus_upper hx.2.2)
      · obtain ⟨k,hk⟩:=annulus_band_six a (1/(3*s)) (by positivity)
        refine ⟨k,fun x hx=>hk ?_⟩
        exact far_radius_pull hs hx.1 hx.2.1 hx.2.2.1 (annulus_upper hx.2.2)
      · obtain ⟨k,hk⟩:=annulus_band_six a (|a-p| /2) (by positivity)
        refine ⟨k,fun x hx=>hk ?_⟩
        have h1:|a-p| /2 ≤ |x-a|:=le_of_lt (lt_of_not_ge (fun H=>hx.2.1 (Or.inl H)))
        have h2:|x-a|<2*|a-p|:=lt_of_not_ge (fun H=>hx.2.1 (Or.inr H))
        exact ⟨h1,by linarith⟩

end
end Directional
