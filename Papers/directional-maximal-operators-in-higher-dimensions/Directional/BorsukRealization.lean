import Directional.BorsukBarycenter
import Directional.BorsukCrossPolytope
namespace Directional.Borsuk
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {A:Type*}[DecidableEq A] {d:ℕ}

def labelVector (a:Label d):EVec d:=EuclideanSpace.single a.1 (if a.2 then 1 else -1)
lemma labelVector_norm (a:Label d):‖labelVector a‖=1:=by
  rcases a with ⟨i,b⟩
  cases b <;> simp [labelVector,EuclideanSpace.norm_single]
lemma labelVector_anti (a:Label d):labelVector (flip d a)= -labelVector a:=by
  rcases a with ⟨i,b⟩
  apply PiLp.ext
  intro j
  cases b <;> by_cases hj:j=i <;> simp [labelVector,flip,EuclideanSpace.single_apply,hj]
lemma labelVector_inner_of_diff {a b:Label d}(h:a.1≠b.1):⟪labelVector a,labelVector b⟫_ℝ=0:=by
  rw [labelVector,labelVector,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply,if_neg h]
  simp

lemma initial_faceGeom {s:Finset (Label d)}(hs:Admissible (flip d) s):
    FaceGeom labelVector 2 s:=by
  refine ⟨admissible_label_card hs,⟨∑ a∈s,labelVector a,?_,?_⟩,?_⟩
  · calc
      _≤∑ a∈s,‖labelVector a‖:=norm_sum_le _ _
      _=(s.card:ℝ):=by simp [labelVector_norm]
      _≤d:=by exact_mod_cast admissible_label_card hs
  · intro a ha
    refine ⟨(labelVector_norm a).le,?_⟩
    rw [sum_inner,Finset.sum_eq_single a]
    · rw [real_inner_self_eq_norm_sq,labelVector_norm];norm_num
    · intro b hb hba
      apply labelVector_inner_of_diff
      intro he
      rcases a with ⟨i,ab⟩
      rcases b with ⟨j,bb⟩
      change j=i at he
      subst j
      have hflip:flip d (i,ab)=(i,bb):=by cases ab <;> cases bb <;> simp_all [flip]
      exact hs (i,ab) ha (hflip.symm ▸ hb)
    · exact fun hn=>False.elim (hn ha)
  · intro a ha b hb
    exact (norm_sub_le _ _).trans_eq (by rw [labelVector_norm,labelVector_norm];norm_num)

/-- A genuine finite centrally symmetric triangulation chain tower with
a Euclidean realization and explicit mesh. -/
structure RealizedTower (d k:ℕ)(δ:ℝ) where
  A:Type
  [decEq:DecidableEq A]
  [finite:Fintype A]
  e:A≃A
  invol:∀ a,e (e a)=a
  x:A→EVec d
  anti:∀ a,x (e a)= -x a
  H:ℕ→Chain A
  tower:Tower e H k
  geom:∀ j≤k,Supported (FaceGeom x δ) (H j)
attribute [instance] RealizedTower.decEq RealizedTower.finite

def initialRealized {d k:ℕ}(hk:k<d):RealizedTower d k 2 where
  A:=Label d
  e:=flip d
  invol:=flip_twice d
  x:=labelVector
  anti:=labelVector_anti
  H:=initialChain d
  tower:=initial_tower hk
  geom:=fun j hj=>supported_mono ((initial_tower hk).1 j hj) (fun _ H=>initial_faceGeom H.2)

/-- An admissible simplex gives admissible nonempty nested faces: a
face and its antipodal copy have equal cardinalities, and hence nested
copies would be equal, contradicting the original admissibility. -/
lemma flag_admissible (e:A≃A){s:Finset A}{T:Finset (Finset A)}
    (hs:Admissible e s)(hT:FlagIn s T):
    Admissible (faceEquiv e) T:=by
  intro a ha hna
  have h0:Admissible e a:=admissible_mono _ hs (hT.2.1 a ha).2
  have hCard:(a.map e.toEmbedding).card=a.card:=Finset.card_map _
  have he:a.map e.toEmbedding=a:=by
    rcases hT.2.2 a ha (faceEquiv e a) hna with H|H
    · exact (Finset.eq_of_subset_of_card_le H (by simpa using hCard.le)).symm
    · exact Finset.eq_of_subset_of_card_le H (by simpa using hCard.ge)
  exact admissible_not_fixed e h0 (hT.2.1 a ha).1 he

def subdivRealized {d k:ℕ}{δ:ℝ}(hd:0<d)(hδ:0≤δ)(M:RealizedTower d k δ):
    RealizedTower d k ((1-(d:ℝ)⁻¹)*δ) where
  A:=Finset M.A
  e:=faceEquiv M.e
  invol:=faceEquiv_involution M.e M.invol
  x:=barycenter M.x
  anti:=barycenter_anti M.x M.e M.anti
  H:=fun j=>subdivide (M.H j)
  tower:=by
    refine ⟨?_,?_,?_⟩
    · intro j hj
      refine supported_extend subdivSimplex (M.tower.1 j hj) ?_
      intro s hs
      exact supported_mono (subdivSimplex_support s) (fun T hT=>⟨hT.1.trans hs.1,flag_admissible M.e hs.2 hT⟩)
    · rw [subdivide_boundary,M.tower.2.1,subdivide_simplex,subdivSimplex_empty]
    · intro j hj
      rw [subdivide_boundary,M.tower.2.2 j hj,map_add,←subdiv_relabel]
  geom:=fun j hj=>supported_extend subdivSimplex (M.geom j hj) (fun s hs=>
    supported_mono (subdivSimplex_support s) (fun _ hT=>faceGeom_subdiv M.x hd hδ hs hT))

theorem arbitrarily_fine_realized {d k:ℕ}(hk:k<d){ε:ℝ}(hε:0<ε):
    ∃ δ:ℝ,δ<ε ∧ Nonempty (RealizedTower d k δ):=by
  let q:ℝ:=1-(d:ℝ)⁻¹
  have hd:0<d:=by omega
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hd1:1≤(d:ℝ):=by exact_mod_cast hd
  have hq:0≤q:=sub_nonneg.mpr (inv_le_one_of_one_le₀ hd1)
  have hq1:q<1:=sub_lt_self _ (inv_pos.mpr hdR)
  have H:∀ n:ℕ,Nonempty (RealizedTower d k (q^n*2)):=by
    intro n
    induction n with
    |zero=>simpa using (show Nonempty (RealizedTower d k 2) from ⟨initialRealized hk⟩)
    |succ n ih=>
      obtain ⟨M⟩:=ih
      have hD:0≤q^n*2:=by positivity
      have M':RealizedTower d k (q*(q^n*2)):=subdivRealized hd hD M
      rw [show q^(n+1)*2=q*(q^n*2) by rw [pow_succ];ring]
      exact ⟨M'⟩
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (by linarith:0<ε/2) hq1
  exact ⟨q^n*2,by linarith,H n⟩
end
end Directional.Borsuk
