import R339.CSWZBranchDecomposition
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma finite_interval_min_width (L:Finset (ℝ×ℝ))(hL:∀p∈L,p.1 < p.2):
    ∃τ:ℝ,0 < τ∧∀p∈L,τ ≤ p.2-p.1:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert p L hp ih=>
    obtain ⟨τ,hτ,hτL⟩:=ih (fun q hq=>hL q (Finset.mem_insert_of_mem hq))
    have hP:0 < p.2-p.1:=sub_pos.mpr (hL p (Finset.mem_insert_self _ _))
    refine ⟨min τ (p.2-p.1),lt_min hτ hP,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hτL q hq)

lemma branchSlope_perturb {f g:ℝ→ℝ}{eps a b:ℝ}(he:0 ≤ eps)(hab:a < b)
    (hNear:∀y∈Icc a b,|g y-f y| ≤ eps/8*(b-a)):
    |branchSlope g a b-branchSlope f a b| ≤ eps/4:=by
  have hw:0 < b-a:=sub_pos.mpr hab
  unfold branchSlope
  rw [←sub_div,show g b-g a-(f b-f a)=(g b-f b)-(g a-f a) by ring,abs_div,abs_of_pos hw]
  apply (div_le_iff₀ hw).mpr
  exact (abs_sub _ _).trans (by linarith only [hNear a ⟨le_rfl,hab.le⟩,hNear b ⟨hab.le,le_rfl⟩])

lemma branchLinear_perturb {f g:ℝ→ℝ}{s eps a b:ℝ}(he:0 ≤ eps)(hab:a < b)
    (h:branchAlmostLinear f s (eps/4) a b)
    (hNear:∀y∈Icc a b,|g y-f y| ≤ eps/8*(b-a)):
    branchAlmostLinear g s eps a b:=by
  have hS:=branchSlope_perturb he hab hNear
  refine ⟨by linarith only [h.1,(abs_le.mp hS).1,he],?_⟩
  intro y hy
  have hS2:|(branchSlope g a b-branchSlope f a b)*(y-a)| ≤ eps/4*(b-a):=by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hy.1)]
    exact mul_le_mul hS (sub_le_sub_right hy.2 _) (sub_nonneg.mpr hy.1) (by positivity)
  have hNear2:|(g y-f y)-(g a-f a)| ≤ eps/4*(b-a):=
    (abs_sub _ _).trans (by linarith only [hNear y hy,hNear a ⟨le_rfl,hab.le⟩])
  rw [show g y-g a-branchSlope g a b*(y-a)=(f y-f a-branchSlope f a b*(y-a))+((g y-f y)-(g a-f a))-(branchSlope g a b-branchSlope f a b)*(y-a) by ring]
  exact ((abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans (by nlinarith only [h.2 y hy,hS2,hNear2,mul_nonneg he (sub_nonneg.mpr hab.le)])

lemma branchSuperlinear_perturb {f g:ℝ→ℝ}{s eps a b:ℝ}(he:0 ≤ eps)(hab:a < b)
    (h:branchAlmostSuperlinear f s (eps/4) a b)
    (hNear:∀y∈Icc a b,|g y-f y| ≤ eps/8*(b-a)):
    branchAlmostSuperlinear g s eps a b:=by
  have hS:=branchSlope_perturb he hab hNear
  refine ⟨?_,?_⟩
  · rw [show branchSlope g a b-s=(branchSlope g a b-branchSlope f a b)+(branchSlope f a b-s) by ring]
    exact (abs_add_le _ _).trans (by linarith only [hS,h.1,he])
  · intro y hy
    have hY:=(abs_le.mp (hNear y hy)).1
    have hA:=(abs_le.mp (hNear a ⟨le_rfl,hab.le⟩)).2
    nlinarith only [h.2 y hy,hY,hA,mul_nonneg he (sub_nonneg.mpr hab.le)]

lemma branchDecomposition_perturb {f g:ℝ→ℝ}{s eps τ:ℝ}(he:0 ≤ eps)(hτ:0 < τ)
    (L:Finset (ℝ×ℝ))(hL:branchDecomposition f s (eps/4) L)
    (hW:∀p∈L,τ ≤ p.2-p.1)
    (hNear:∀y∈Icc (0:ℝ) 1,|g y-f y| ≤ eps/8*τ):
    branchDecomposition g s eps L:=by
  refine ⟨hL.1,hL.2.1,?_⟩
  intro p hp
  obtain ⟨h0,hP,h1⟩:=hL.1 p hp
  have hN:∀y∈Icc p.1 p.2,|g y-f y| ≤ eps/8*(p.2-p.1):=fun y hy=>
    (hNear y ⟨h0.trans hy.1,hy.2.trans h1⟩).trans (mul_le_mul_of_nonneg_left (hW p hp) (by positivity))
  exact (hL.2.2 p hp).imp (fun H=>branchLinear_perturb he hP H hN) (fun H=>branchSuperlinear_perturb he hP H hN)

end
end R339.CSWZ
