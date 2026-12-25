import R493.LSNodes
import R493.LSSobolev
namespace R493.LS
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1400000

theorem good_nodes {a b γ M : ℝ} (hab:a<b) (hγ:0<γ) (Mpos:0<M)
    (W:Set ℝ) (hW:MeasurableSet W) (hth:γ*(b-a)≤volume.real (W∩Icc a b))
    (f:ℝ→ℂ) (hf:Continuous f) (hm:energy (W∩Icc a b) f < M) (n:ℕ) (hn:0<n) :
    ∃ u : Fin n→ℝ, StrictMono u ∧ (∀ i,u i∈W∩Icc a b) ∧
      (∀ i,‖f (u i)‖≤Real.sqrt (2*M/(γ*(b-a)))) ∧
      (∀ i j : Fin n,(γ*(b-a)/(8*n))*|(j.val:ℝ)-(i.val:ℝ)|≤|u j-u i|) := by
  let S := W∩Icc a b
  let c := 2*M/(γ*(b-a))
  let L := {x:ℝ| ‖f x‖^2 ≤ c}
  let G := S∩L
  have hba:0<b-a := sub_pos.mpr hab
  have hc:0<c := by dsimp[c]; positivity
  have hS : MeasurableSet S := hW.inter measurableSet_Icc
  have hL : MeasurableSet L := measurableSet_le (hf.norm.pow 2).measurable measurable_const
  have hfin : volume S ≠ ⊤ := ne_of_lt ((measure_mono inter_subset_right).trans_lt measure_Icc_lt_top)
  have hbad : volume.real (S\L) ≤ γ*(b-a)/2 := by
    have hG : c*volume.real (S\L) ≤ energy S f := by
      apply (setIntegral_ge_of_const_le (hS.diff hL)
        (ne_of_lt ((measure_mono diff_subset).trans_lt hfin.lt_top))
        (fun x hx=> le_of_lt (lt_of_not_ge hx.2))
        (energy_integrableOn hf (diff_subset.trans inter_subset_right))).trans
      apply setIntegral_mono_set (energy_integrableOn hf inter_subset_right) (Eventually.of_forall fun _=>sq_nonneg _)
      exact ae_of_all _ (fun x hx=>hx.1)
    have hlt := hG.trans hm.le
    have ht : c*(γ*(b-a)/2)=M := by dsimp[c]; field_simp
    exact le_of_mul_le_mul_left (by rwa [ht]) hc
  have hG : γ*(b-a)/2≤volume.real G := by
    have hs : S⊆G∪(S\L) := by intro x hx; by_cases h : x∈L <;> simp [G,hx,h]
    have hfinite : volume (G∪(S\L)) ≠ ⊤ := ne_of_lt ((measure_mono (show G∪(S\L)⊆S from
      union_subset inter_subset_left diff_subset)).trans_lt hfin.lt_top)
    have H := (measureReal_mono hs hfinite).trans (measureReal_union_le G (S\L))
    linarith
  let h := γ*(b-a)/(8*n)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hh : 0<h := by dsimp[h]; positivity
  have hp : (2*h)*(n:ℝ) = γ*(b-a)/4 := by dsimp[h]; field_simp; ring
  obtain ⟨u,hmono,hu,hsep⟩ := separated_nodes G h hh n (by rw [hp]; linarith [mul_pos hγ hba])
  refine ⟨u,hmono,fun i=>(hu i).1,?_,hsep⟩
  intro i
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hc.le]; exact (hu i).2)

end
end R493.LS
