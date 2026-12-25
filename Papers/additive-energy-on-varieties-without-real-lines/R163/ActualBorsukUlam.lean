import R163.ActualTuckerSphere

/-! Actual finite-dimensional Borsuk--Ulam odd-zero theorem, independently
from a proved mod-two barycentric-subdivision obstruction. The proof uses
only compactness, uniform continuity, and the geometric mesh bound. -/
namespace R163.Actual.Tucker
open Set
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000

def goodIndices {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (x:Space d) : Finset (Fin m) :=
  Finset.univ.filter (fun i=>δ ≤ |F x i|)

def chosenIndex {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m) (x:Space d) : Fin m :=
  if h:(goodIndices F δ x).Nonempty then (goodIndices F δ x).min' h else ⟨0,hm⟩

def actualLabel {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m) (x:Space d) : Label m :=
  (chosenIndex F δ hm x,decide (0 ≤ F x (chosenIndex F δ hm x)))

theorem goodIndices_nonempty {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m)
    (x:Space d) (hδ:δ ≤ ‖F x‖) : (goodIndices F δ x).Nonempty := by
  have hn : (Finset.univ:Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image Finset.univ (fun i:Fin m=>|F x i|) hn
  have he : ‖F x‖ ≤ |F x i| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
    intro j
    rw [Real.norm_eq_abs]
    exact hmax j (Finset.mem_univ _)
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hδ.trans he⟩⟩

theorem chosenIndex_good {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hm:0 < m)
    (x:Space d) (hx:δ ≤ ‖F x‖) : δ ≤ |F x (chosenIndex F δ hm x)| := by
  have he:=goodIndices_nonempty F δ hm x hx
  unfold chosenIndex
  rw [dif_pos he]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ he)).2

theorem goodIndices_neg {d m:ℕ} (F:Space d→Space m) (hF:∀ x,F (-x)= -(F x))
    (δ:ℝ) (x:Space d) : goodIndices F δ (-x)=goodIndices F δ x := by
  unfold goodIndices
  simp only [hF,Pi.neg_apply,abs_neg]

theorem chosenIndex_neg {d m:ℕ} (F:Space d→Space m) (hF:∀ x,F (-x)= -(F x))
    (δ:ℝ) (hm:0 < m) (x:Space d) : chosenIndex F δ hm (-x)=chosenIndex F δ hm x := by
  unfold chosenIndex
  rw [goodIndices_neg F hF]

theorem actualLabel_flip {d m:ℕ} (F:Space d→Space m) (hF:∀ x,F (-x)= -(F x))
    (δ:ℝ) (hδ:0 < δ) (hm:0 < m) (x:Space d) (hx:δ ≤ ‖F x‖) :
    actualLabel F δ hm (-x)=flipLabel (actualLabel F δ hm x) := by
  unfold actualLabel flipLabel
  rw [chosenIndex_neg F hF,hF]
  simp only [Pi.neg_apply]
  let a:=F x (chosenIndex F δ hm x)
  have ha:δ ≤ |a|:=chosenIndex_good F δ hm x hx
  change (chosenIndex F δ hm x,decide (0≤ -a))=(chosenIndex F δ hm x,!(decide (0≤a)))
  by_cases hp:0≤a
  · have hpos:0<a:=lt_of_lt_of_le hδ (abs_of_nonneg hp ▸ ha)
    simp [hp,not_le.mpr (neg_neg_of_pos hpos)]
  · have hn:a<0:=lt_of_not_ge hp
    simp [hp,neg_nonneg.mpr hn.le]

theorem label_pair_compatible {d m:ℕ} (F:Space d→Space m) (δ:ℝ) (hδ:0 < δ) (hm:0 < m)
    (x y:Space d) (hx:δ ≤ ‖F x‖) (hy:δ ≤ ‖F y‖) (hclose:‖F x-F y‖<δ)
    (hr:(actualLabel F δ hm x).1=(actualLabel F δ hm y).1) :
    actualLabel F δ hm x=actualLabel F δ hm y := by
  let i:=chosenIndex F δ hm x
  have hir:i=chosenIndex F δ hm y:=hr
  have hxa:δ ≤ |F x i|:=chosenIndex_good F δ hm x hx
  have hya:δ ≤ |F y i|:=hir.symm ▸ chosenIndex_good F δ hm y hy
  have hd:|F x i-F y i|<δ:=by
    exact (norm_le_pi_norm (F x-F y) i).trans_lt hclose
  unfold actualLabel
  change (i,decide (0 ≤ F x i))=(chosenIndex F δ hm y,decide (0 ≤ F y (chosenIndex F δ hm y)))
  rw [←hir]
  by_cases hxp:0 ≤ F x i <;> by_cases hyp:0 ≤ F y i
  · simp [hxp,hyp]
  · rw [abs_of_nonneg hxp] at hxa
    rw [abs_of_neg (lt_of_not_ge hyp)] at hya
    have hlt : 0<F x i-F y i := by linarith
    rw [abs_of_pos hlt] at hd
    exfalso; linarith
  · rw [abs_of_neg (lt_of_not_ge hxp)] at hxa
    rw [abs_of_nonneg hyp] at hya
    have hlt:F x i-F y i < 0 := by linarith
    rw [abs_of_neg hlt] at hd
    exfalso; linarith
  · simp [hxp,hyp]

theorem actual_odd_zero_fin {d m:ℕ} (hd:m < d) (F:Space d→Space m)
    (hF:Continuous F) (hodd:∀ x,F (-x)= -(F x)) :
    ∃ x≠0,F x=0 := by
  by_cases hm:m=0
  · subst m
    have hn:0 < d:=hd
    obtain ⟨x,hx⟩:=sphere_nonempty hn
    exact ⟨x,sphere_ne_zero hx,funext (fun i=>Fin.elim0 i)⟩
  · have hm':0 < m:=Nat.pos_of_ne_zero hm
    by_contra h
    push_neg at h
    have hd':0 < d:=by omega
    obtain ⟨x₀,hx₀,hmin⟩:=(sphere_compact d).exists_isMinOn (sphere_nonempty hd') hF.norm.continuousOn
    let δ:=‖F x₀‖
    have hδ : 0 < δ := norm_pos_iff.mpr (h x₀ (sphere_ne_zero hx₀))
    have hlow : ∀ x∈L1Sphere d,δ ≤ ‖F x‖ := fun x hx=>hmin hx
    have hu:UniformContinuousOn F (L1Sphere d):=(sphere_compact d).uniformContinuousOn_of_continuous hF.continuousOn
    obtain ⟨η,hη,hclose⟩:=Metric.uniformContinuousOn_iff.mp hu δ hδ
    have hdpos:0<(d:ℝ):=by exact_mod_cast hd'
    have hq : ((d:ℝ)-1)/(d:ℝ)<1 := (div_lt_iff₀ hdpos).mpr (by ring_nf; norm_num)
    obtain ⟨N,hN⟩:=exists_pow_lt_of_lt_one (show 0<η/2 by positivity) hq
    let lab:=actualLabel F δ hm'
    apply no_antipodal_rank_label Neg.neg neg_neg (axisPoint d) bary bary_neg (bary_singleton _) N lab
    · intro k hk s hs x hx
      have hxS:=refined_hemisphere_sphere (show k < d by omega) N hs x hx
      exact actualLabel_flip F hodd δ hδ hm' x (hlow x hxS)
    · intro k hk s hs
      intro a ha b hb hr
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hb
      have hS:=refined_hemisphere_sphere (show k < d by omega) N hs
      have hxy:‖x-y‖<η:=(refined_hemisphere_mesh (show k < d by omega) N hs x hx y hy).trans_lt (by linarith)
      have hfclose:=hclose x (hS x hx) y (hS y hy) (by simpa only [dist_eq_norm] using hxy)
      exact label_pair_compatible F δ hδ hm' x y (hlow x (hS x hx)) (hlow y (hS y hy))
        (by simpa only [dist_eq_norm] using hfclose) hr

end
end R163.Actual.Tucker

namespace R163.Actual
noncomputable section

/-- Genuine finite continuous odd zero; former topological premise of
R163 is now a theorem, with no new mathematical or logical assumptions. -/
theorem finiteOddZero_proved : FiniteOddZero := by
  intro α β hα hβ hcard F hF hodd
  let eα:=Fintype.equivFin α
  let eβ:=Fintype.equivFin β
  let emb:Tucker.Space (Fintype.card α)→(α→ℝ):=fun x a=>x (eα a)
  let proj:(β→ℝ)→Tucker.Space (Fintype.card β):=fun y i=>y (eβ.symm i)
  let G:=fun x=>proj (F (emb x))
  have hGc:Continuous G := (continuous_pi (fun i=>continuous_apply (eβ.symm i))).comp
    (hF.comp (continuous_pi (fun a=>continuous_apply (eα a))))
  have hGodd : ∀ x,G (-x)= -(G x) := by
    intro x
    change proj (F (-(emb x)))= -(proj (F (emb x)))
    rw [hodd]
    rfl
  obtain ⟨x,hx,hG⟩:=Tucker.actual_odd_zero_fin hcard G hGc hGodd
  refine ⟨emb x,?_,?_⟩
  · intro h0
    apply hx
    funext i
    have h:=congrFun h0 (eα.symm i)
    simpa [emb] using h
  · funext b
    have h:=congrFun hG (eβ b)
    simpa [G,proj] using h

end
end R163.Actual
