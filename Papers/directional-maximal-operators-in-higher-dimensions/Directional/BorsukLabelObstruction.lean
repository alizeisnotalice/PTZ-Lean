import Directional.BorsukRealization
import Directional.BorsukSimplicialMap
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {A:Type*}[DecidableEq A][Fintype A] {k:ℕ}

/-- Push the hemisphere tower into a k-colour noncomplementary signed
label complex. The top degree cannot occur there. -/
theorem no_small_odd_labels (e:A≃A)(he:∀ a,e (e a)=a)
    (H:ℕ→Chain A)(hT:Tower e H k)(f:A→Label k)
    (hAnti:∀ j≤k,∀s∈(H j).support,∀a∈s,f (e a)=flip k (f a))
    (hAdm:∀j≤k,∀s∈(H j).support,Admissible (flip k) (s.image f)):False:=by
  classical
  let G:ℕ→Chain (Label k):=fun j=>labelChain f (H j)
  have hG:Tower (flip k) G k:=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      change Supported _ (extendChain (simplexImage f) (H j))
      refine supported_extend _
        (show Supported (fun s=>s.card=j+1 ∧ Admissible (flip k) (s.image f)) (H j) from
          fun s hs=>⟨(hT.1 j hj s hs).1,hAdm j hj s hs⟩) ?_
      intro s hs
      unfold simplexImage
      split_ifs with hh
      · exact supported_simplex ⟨(Finset.card_image_of_injOn hh).trans hs.1,hs.2⟩
      · exact supported_zero _
    · dsimp [G]
      rw [label_boundary,hT.2.1,labelChain_simplex]
      simp [simplexImage,Set.InjOn]
    · intro j hj
      dsimp [G]
      rw [label_boundary,hT.2.2 j hj,map_add,label_relabel f e (flip k) (hAnti j (by omega))]
  have hTop:G k=0:=supported_eq_zero (hG.1 k le_rfl) (fun s hs=>by
    have Hc:=admissible_label_card hs.2
    omega)
  apply tower_top_not_invariant (flip k) (flip_twice k) hG
  rw [hTop,map_zero]

/-- Select the least coordinate for which the absolute score is at least c.
The choice is invariant under negating all scores. -/
def eligible (c:ℝ)(v:Fin k→ℝ):Finset (Fin k):=Finset.univ.filter (fun i=>c≤|v i|)
def scoreIndex (hk:0<k)(c:ℝ)(v:Fin k→ℝ):Fin k:=
  if h:(eligible c v).Nonempty then (eligible c v).min' h else ⟨0,hk⟩
def scoreLabel (hk:0<k)(c:ℝ)(v:Fin k→ℝ):Label k:=
  (scoreIndex hk c v,decide (0<v (scoreIndex hk c v)))
lemma eligible_neg (c:ℝ)(v:Fin k→ℝ):eligible c (-v)=eligible c v:=by
  ext i
  simp [eligible]
lemma scoreIndex_neg (hk:0<k)(c:ℝ)(v:Fin k→ℝ):
    scoreIndex hk c (-v)=scoreIndex hk c v:=by
  unfold scoreIndex
  by_cases h:(eligible c v).Nonempty
  · have H:(eligible c (-v)).Nonempty:=by rwa [eligible_neg]
    rw [dif_pos H,dif_pos h]
    apply le_antisymm
    · apply Finset.min'_le
      rw [eligible_neg]
      exact Finset.min'_mem _ _
    · apply Finset.min'_le
      rw [←eligible_neg c v]
      exact Finset.min'_mem _ _
  · have H:¬(eligible c (-v)).Nonempty:=by rwa [eligible_neg]
    rw [dif_neg H,dif_neg h]
lemma scoreIndex_good (hk:0<k){c:ℝ}(v:Fin k→ℝ)(h:(eligible c v).Nonempty):
    c≤|v (scoreIndex hk c v)|:=by
  rw [scoreIndex,dif_pos h]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
lemma eligible_nonempty (hk:0<k){c:ℝ}(hc:0<c)(v:Fin k→ℝ)(h: c<‖v‖):
    (eligible c v).Nonempty:=by
  by_contra hn
  have he:‖v‖≤c:=(pi_norm_le_iff_of_nonneg hc.le).mpr (fun i=>by
    rw [Real.norm_eq_abs]
    by_contra HH
    exact hn ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(lt_of_not_ge HH).le⟩⟩)
  exact (not_lt_of_ge he) h
lemma scoreLabel_anti (hk:0<k){c:ℝ}(hc:0<c)(v:Fin k→ℝ)(h:(eligible c v).Nonempty):
    scoreLabel hk c (-v)=flip k (scoreLabel hk c v):=by
  have hgood:=scoreIndex_good hk v h
  have h0:v (scoreIndex hk c v)≠0:=by intro hz;rw [hz,abs_zero] at hgood;linarith
  unfold scoreLabel
  rw [scoreIndex_neg]
  congr 1
  change decide (0< -v (scoreIndex hk c v))= !(decide (0<v (scoreIndex hk c v)))
  rcases lt_or_gt_of_ne h0 with hneg|hpos
  · simp [hneg,not_lt_of_ge hneg.le]
  · simp [hpos,not_lt_of_ge hpos.le]
lemma scoreLabel_no_opposite (hk:0<k){c:ℝ}(hc:0<c)(v w:Fin k→ℝ)
    (hv:(eligible c v).Nonempty)(hw:(eligible c w).Nonempty)(hD:‖v-w‖<c):
    flip k (scoreLabel hk c v)≠scoreLabel hk c w:=by
  intro h
  have hI:scoreIndex hk c v=scoreIndex hk c w:=congrArg Prod.fst h
  have hV:=scoreIndex_good hk v hv
  have hW:=scoreIndex_good hk w hw
  rw [←hI] at hW
  have hDist:|v (scoreIndex hk c v)-w (scoreIndex hk c v)|<c:=by
    have H:=((pi_norm_le_iff_of_nonneg (norm_nonneg (v-w))).mp le_rfl) (scoreIndex hk c v)
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs,Pi.sub_apply] using H) hD
  have hSign:=congrArg Prod.snd h
  change (!(decide (0<v (scoreIndex hk c v)))) = decide (0<w (scoreIndex hk c w)) at hSign
  rw [←hI] at hSign
  by_cases hVp:0<v (scoreIndex hk c v)
  · have hWn:¬0<w (scoreIndex hk c v):=by simpa [hVp] using hSign.symm
    rw [abs_of_nonneg hVp.le] at hV
    rw [abs_of_nonpos (le_of_not_gt hWn)] at hW
    exact (not_lt_of_ge (by rw [abs_of_nonneg (by linarith)];linarith : c≤|v (scoreIndex hk c v)-w (scoreIndex hk c v)|)) hDist
  · have hWp:0<w (scoreIndex hk c v):=by simpa [hVp] using hSign.symm
    rw [abs_of_nonpos (le_of_not_gt hVp)] at hV
    rw [abs_of_nonneg hWp.le] at hW
    exact (not_lt_of_ge (by rw [abs_of_nonpos (by linarith)];linarith : c≤|v (scoreIndex hk c v)-w (scoreIndex hk c v)|)) hDist
end
end Directional.Borsuk
