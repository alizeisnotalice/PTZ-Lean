import Directional.TreeChartData
namespace Directional
open Set MeasureTheory Filter Bornology
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 1600000
attribute [local instance] Real.fact_zero_lt_one

lemma pathSpeed_perturb {n:ℕ} {e θ:ℝ} {f g:NodeIndex n→ℝ} {s:LeafIndex n}
    (hf:pathSpeed n e f s) (hg:∀ v,|g v-f v|≤θ):
    pathSpeed n (e+θ) g s:=by
  induction n with
  | zero=>trivial
  | succ n ih=>
    obtain ⟨b,s⟩:=s
    refine ⟨?_,ih hf.2 (fun i=>hg _)⟩
    change |g none-bitValue b|≤e+θ
    rw [show g none-bitValue b=(g none-f none)+(f none-bitValue b) by ring]
    exact (abs_add_le _ _).trans (by linarith [hg none,hf.1])

lemma pathSpeed_mono {n:ℕ} {e θ:ℝ} {f:NodeIndex n→ℝ} {s:LeafIndex n}
    (hf:pathSpeed n e f s) (h: e≤θ):pathSpeed n θ f s:=by
  induction n with
  | zero=>trivial
  | succ n ih=>exact ⟨hf.1.trans h,ih hf.2⟩

def velocityBound {d n:ℕ} (w:LeafIndex n→Fin d→ℝ):ℝ :=
  1+∑ s,∑ j,|w s j|

lemma velocityBound_pos {d n:ℕ} (w:LeafIndex n→Fin d→ℝ):0<velocityBound w:=by
  unfold velocityBound;positivity

lemma velocity_sum_lt_bound {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (s:LeafIndex n):
    ∑ j,|w s j|<velocityBound w:=by
  unfold velocityBound
  have H:∑ j,|w s j|≤∑ t,∑ j,|w t j|:=
    Finset.single_le_sum (f:=fun t:LeafIndex n=>∑ j:Fin d,|w t j|) (fun t _=>Finset.sum_nonneg fun j _=>abs_nonneg _) (Finset.mem_univ s)
  linarith

lemma velocity_coord_lt_bound {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (s:LeafIndex n) (j:Fin d):
    |w s j|<velocityBound w:=
  (Finset.single_le_sum (fun _ _=>abs_nonneg _) (Finset.mem_univ j)).trans_lt (velocity_sum_lt_bound w s)

theorem actual_perturb_tree_speeds {d n:ℕ} (hd:0<d) {e:ℝ} (he:0<e)
    (a:NodeIndex n→ℝ) (ξ0:NodeIndex n→Fin d→ℝ) (w:LeafIndex n→Fin d→ℝ)
    (hs:∀ s,pathSpeed n e (phaseSpeed a ξ0 (w s)) s):
    ∃ ξ:NodeIndex n→Fin d→ℝ,Nonresonant ξ ∧
      ∀ s,pathSpeed n (2*e) (phaseSpeed a ξ (w s)) s:=by
  let C:=velocityBound w
  let δ:=e/C
  have hCp:0<C:=velocityBound_pos w
  have hδ:0<δ:=div_pos he hCp
  obtain ⟨ξ,hξ,hres⟩:=actual_nonresonance_perturbation hd ξ0 hδ
  refine ⟨ξ,hres,fun s=>?_⟩
  have hcoord (v:NodeIndex n) (j:Fin d):|ξ v j-ξ0 v j|≤δ:=by
    have h:= (norm_le_pi_norm (ξ v-ξ0 v) j).trans (norm_le_pi_norm (ξ-ξ0) v)
    change ‖ξ v j-ξ0 v j‖≤‖ξ-ξ0‖ at h
    rw [Real.norm_eq_abs,←dist_eq_norm] at h
    exact h.trans hξ.le
  have hspeed (v:NodeIndex n):|phaseSpeed a ξ (w s) v-phaseSpeed a ξ0 (w s) v|≤e:=by
    rw [show phaseSpeed a ξ (w s) v-phaseSpeed a ξ0 (w s) v=∑ j,(ξ v j-ξ0 v j)*w s j by
      unfold phaseSpeed; simp_rw [sub_mul,Finset.sum_sub_distrib];ring]
    calc
      _≤∑ j,|(ξ v j-ξ0 v j)*w s j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑ j,δ*|w s j|:=Finset.sum_le_sum (fun j _=>by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hcoord v j) (abs_nonneg _))
      _=δ*∑ j,|w s j|:=by rw [Finset.mul_sum]
      _≤δ*C:=mul_le_mul_of_nonneg_left (velocity_sum_lt_bound w s).le hδ.le
      _=e:=by dsimp [δ];field_simp [hCp.ne']
  simpa only [two_mul] using pathSpeed_perturb (hs s) hspeed

section Segments
variable {X:Type*} [AddCommGroup X] [Module ℝ X]

/-- The entire closed segment with midpoint c and displacement v. -/
def centeredSegment (c v:X):Set X :=
  (fun t:ℝ=>c+t•v) '' Icc (-1/2) (1/2)

end Segments

def chartDisplacement {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (s:LeafIndex n):ℝ×(Fin d→ℝ) :=
    (1/16,(1/16:ℝ)•w s)

def chartMidpoint {d n:ℕ} (w:LeafIndex n→Fin d→ℝ) (z:ℝ×(Fin d→ℝ)) (s:LeafIndex n):
    ℝ×(Fin d→ℝ) :=
    (10/32,z.2+(10/32-z.1)•w s)

theorem actual_segment_preservation {d n:ℕ} {R:ℝ} (hR:0<R)
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (w:LeafIndex n→Fin d→ℝ)
    (hs:∀ s,pathSpeed n (arcMargin n) (phaseSpeed a ξ (w s)) s)
    {z:ℝ×(Fin d→ℝ)} (hz:z∈earlyWindow a ξ R):
    ∃ s:LeafIndex n,
      centeredSegment (chartMidpoint w z s) (chartDisplacement w s)⊆
        lateWindow a ξ R (velocityBound w) ∧
      ∃ t:ℝ,|t|<6 ∧ z=chartMidpoint w z s+t•chartDisplacement w s:=by
  have hx:z.1∈Ioo (0:ℝ) (1/16):=hz.1.1
  have hy:z.2∈actualBox d R:=hz.1.2
  have hp:phaseLinearMap a ξ z.1 z.2∈indexedAccessible n (arcMargin n) z.1:=hz.2
  obtain ⟨s,hp⟩:=(actual_path_exists _ _ _ _).mp hp
  refine ⟨s,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    let x':ℝ:=10/32+t/16
    have hxt:x'∈Icc (9/32:ℝ) (11/32):=⟨by dsimp [x'];linarith [ht.1],by dsimp [x'];linarith [ht.2]⟩
    have hxl : (9/32:ℝ)≤x' := hxt.1
    have hxu : x'≤(11/32:ℝ) := hxt.2
    have hz0 : 0<z.1 := hx.1
    have hz1 : z.1<(1/16:ℝ) := hx.2
    have hdif:|x'-z.1|≤1:=abs_le.mpr ⟨(show (-1:ℝ)≤9/32-1/16 by norm_num).trans (sub_le_sub hxl hz1.le),
      (sub_le_sub hxu hz0.le).trans (by norm_num)⟩
    have heq:chartMidpoint w z s+t•chartDisplacement w s=(x',z.2+(x'-z.1)•w s):=by
      apply Prod.ext
      · dsimp [chartMidpoint,chartDisplacement,x'];ring
      · ext j
        dsimp [chartMidpoint,chartDisplacement,x']
        ring
    change chartMidpoint w z s+t•chartDisplacement w s∈lateWindow a ξ R (velocityBound w)
    rw [heq]
    refine ⟨⟨⟨(show (1/4:ℝ)<9/32 by norm_num).trans_le hxl,hxu.trans_lt (by norm_num)⟩,?_⟩,?_⟩
    · intro j hj
      have hY:z.2 j∈cube1D R:=hy j (mem_univ j)
      have hya:|z.2 j|<R:=abs_lt.mpr hY
      have hwa:|(x'-z.1)*w s j|<velocityBound w:=by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hdif (abs_nonneg _)).trans_lt
          (by simpa using velocity_coord_lt_bound w s j)
      change z.2 j+(x'-z.1)*w s j∈cube1D (R+velocityBound w)
      exact abs_lt.mp ((abs_add_le _ _).trans_lt (add_lt_add hya hwa))
    · exact (actual_path_exists _ _ _ _).mpr ⟨s,
        actual_path_motion n a ξ (w s) z.2 s (arcMargin_nonneg n) hdif (hs s) hp⟩
  · refine ⟨16*(z.1-10/32),abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    apply Prod.ext
    · dsimp [chartMidpoint,chartDisplacement];ring
    · ext j
      dsimp [chartMidpoint,chartDisplacement]
      ring

end
end Directional
