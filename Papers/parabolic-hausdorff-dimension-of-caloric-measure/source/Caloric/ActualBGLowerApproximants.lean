import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Actual ambient bounded continuous minorants of a lower
semicontinuous extended-real function on a compact boundary.
The infimum includes the finite cap j, so the construction
works for an arbitrary metric subset (even empty or noncompact).
No extension theorem or compactness of the minimizing set is
assumed. The approximation is pointwise increasing, including
at +∞, and can be passed through actual harmonic/caloric exit
integration by monotone convergence. Source-only draft. -/

noncomputable section
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric Real

variable {X:Type*} [MetricSpace X]

def bgLowerApproxCandidates (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):Set ℝ:=
  insert (j:ℝ) (range fun y:K=>(min (w y) (j:ℝ≥0∞)).toReal+(j:ℝ)*dist x y)

def bgLowerApprox (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):ℝ:=
  sInf (bgLowerApproxCandidates K w j x)

theorem bgLowerApproxCandidates_nonempty (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):
    (bgLowerApproxCandidates K w j x).Nonempty:=
  ⟨j,mem_insert _ _⟩

theorem bgLowerApproxCandidates_nonneg (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X)
    {a:ℝ}(ha:a∈bgLowerApproxCandidates K w j x):0≤a:=by
  rcases (mem_insert_iff.mp ha) with (rfl|⟨y,rfl⟩)
  · positivity
  · positivity

theorem bgLowerApproxCandidates_bddBelow (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):
    BddBelow (bgLowerApproxCandidates K w j x):=
  ⟨0,fun _=>bgLowerApproxCandidates_nonneg K w j x⟩

theorem bgLowerApprox_nonneg (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):0≤bgLowerApprox K w j x:=
  le_csInf (bgLowerApproxCandidates_nonempty K w j x)
    (fun _=>bgLowerApproxCandidates_nonneg K w j x)

theorem bgLowerApprox_le_cap (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):
    bgLowerApprox K w j x≤(j:ℝ):=
  csInf_le (bgLowerApproxCandidates_bddBelow K w j x) (mem_insert _ _)

theorem bgLowerApprox_le_candidate (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X)(y:K):
    bgLowerApprox K w j x≤(min (w y) (j:ℝ≥0∞)).toReal+(j:ℝ)*dist x y:=
  csInf_le (bgLowerApproxCandidates_bddBelow K w j x) (mem_insert_of_mem _ ⟨y,rfl⟩)

theorem bgLowerApprox_trunc_finite (w:X→ℝ≥0∞)(j:ℕ)(y:X):
    min (w y) (j:ℝ≥0∞)≠⊤:=
  ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (min_le_right _ _)

theorem bgLowerApprox_le (K:Set X)(w:X→ℝ≥0∞)(j:ℕ){x:X}(hx:x∈K):
    ENNReal.ofReal (bgLowerApprox K w j x)≤w x:=by
  have h:=bgLowerApprox_le_candidate K w j x ⟨x,hx⟩
  change bgLowerApprox K w j x≤(min (w x) (j:ℝ≥0∞)).toReal+(j:ℝ)*dist x x at h
  rw [dist_self,mul_zero,add_zero] at h
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [ENNReal.ofReal_toReal (bgLowerApprox_trunc_finite w j x)]
  exact min_le_left _ _

theorem bgLowerApprox_monotone (K:Set X)(w:X→ℝ≥0∞):
    Monotone (fun j=>bgLowerApprox K w j):=by
  intro j k hjk x
  apply le_csInf (bgLowerApproxCandidates_nonempty K w k x)
  intro a ha
  rcases (mem_insert_iff.mp ha) with (rfl|⟨y,rfl⟩)
  · exact (bgLowerApprox_le_cap K w j x).trans (by exact_mod_cast hjk)
  · have h1:min (w y) (j:ℝ≥0∞)≤min (w y) (k:ℝ≥0∞):=
      min_le_min_left _ (by exact_mod_cast hjk)
    have hReal:=ENNReal.toReal_mono (bgLowerApprox_trunc_finite w k y) h1
    have h2: (j:ℝ)*dist x (y:X)≤(k:ℝ)*dist x (y:X):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjk) dist_nonneg
    exact (bgLowerApprox_le_candidate K w j x y).trans (add_le_add hReal h2)

theorem bgLowerApprox_one_sided (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x z:X):
    bgLowerApprox K w j x≤bgLowerApprox K w j z+(j:ℝ)*dist x z:=by
  apply sub_le_iff_le_add.mp
  apply le_csInf (bgLowerApproxCandidates_nonempty K w j z)
  intro a ha
  rcases (mem_insert_iff.mp ha) with (rfl|⟨y,rfl⟩)
  · have h1:=bgLowerApprox_le_cap K w j x
    have h2:0≤(j:ℝ)*dist x z:=by positivity
    linarith
  · have h1:=bgLowerApprox_le_candidate K w j x y
    have hd:=mul_le_mul_of_nonneg_left
      (dist_triangle x z (y:X)) (show 0≤(j:ℝ) by positivity)
    rw [mul_add] at hd
    linarith

theorem bgLowerApprox_lipschitz (K:Set X)(w:X→ℝ≥0∞)(j:ℕ):
    LipschitzWith (j:ℝ≥0) (bgLowerApprox K w j):=by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  rw [Real.dist_eq,abs_le]
  have h1:=bgLowerApprox_one_sided K w j x z
  have h2:=bgLowerApprox_one_sided K w j z x
  rw [dist_comm z x] at h2
  constructor <;> push_cast <;> linarith

def bgLowerApproxBCF (K:Set X)(w:X→ℝ≥0∞)(j:ℕ):X→ᵇℝ:=
  BoundedContinuousFunction.mkOfBound
    ⟨bgLowerApprox K w j,(bgLowerApprox_lipschitz K w j).continuous⟩ j
    (by
      intro x y
      change |bgLowerApprox K w j x-bgLowerApprox K w j y|≤(j:ℝ)
      rw [abs_le]
      exact ⟨by linarith [bgLowerApprox_nonneg K w j x,bgLowerApprox_le_cap K w j y],
        by linarith [bgLowerApprox_le_cap K w j x,bgLowerApprox_nonneg K w j y]⟩)

@[simp] theorem bgLowerApproxBCF_apply (K:Set X)(w:X→ℝ≥0∞)(j:ℕ)(x:X):
    bgLowerApproxBCF K w j x=bgLowerApprox K w j x:=rfl

/-- The increasing pointwise supremum on K equals the original
lsc function, even when the latter takes value +∞. -/
theorem bgLowerApprox_iSup {K:Set X}{w:X→ℝ≥0∞}(hw:LowerSemicontinuousOn w K)
    {x:X}(hx:x∈K):
    (⨆j:ℕ,ENNReal.ofReal (bgLowerApprox K w j x))=w x:=by
  apply le_antisymm
  · exact iSup_le fun j=>bgLowerApprox_le K w j hx
  · apply le_of_forall_lt
    intro t ht
    obtain ⟨q,htq,hqw⟩:=exists_between ht
    have hqT:q≠⊤:=ne_top_of_lt hqw
    have hEvent:{y:X|q<w y}∈𝓝[K] x:=hw x hx q hqw
    obtain ⟨δ,hδ,hIn⟩:=Metric.mem_nhdsWithin_iff.mp hEvent
    have hq0:0≤q.toReal:=ENNReal.toReal_nonneg
    obtain ⟨j,hj⟩:=exists_nat_ge (max q.toReal (q.toReal/δ))
    have hj1:q.toReal≤(j:ℝ):=(le_max_left _ _).trans hj
    have hj2:q.toReal≤(j:ℝ)*δ:=
      (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hj)
    have hjCast:q≤(j:ℝ≥0∞):=by
      rw [←ENNReal.ofReal_toReal hqT,←ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hj1
    have hInf:q.toReal≤bgLowerApprox K w j x:=by
      apply le_csInf (bgLowerApproxCandidates_nonempty K w j x)
      intro a ha
      rcases (mem_insert_iff.mp ha) with (rfl|⟨y,rfl⟩)
      · exact hj1
      · by_cases hNear:dist (y:X) x<δ
        · have hQ:q≤w y:=(hIn ⟨hNear,y.property⟩).le
          have hCap:q≤min (w y) (j:ℝ≥0∞):=le_min hQ hjCast
          have hReal:=ENNReal.toReal_mono (bgLowerApprox_trunc_finite w j y) hCap
          exact hReal.trans (le_add_of_nonneg_right (by positivity))
        · have hd:δ≤dist x (y:X):=by rw [dist_comm];exact le_of_not_gt hNear
          have hd' := mul_le_mul_of_nonneg_left hd (show 0≤(j:ℝ) by positivity)
          exact (hj2.trans hd').trans (le_add_of_nonneg_left ENNReal.toReal_nonneg)
    have hQ:q≤ENNReal.ofReal (bgLowerApprox K w j x):=by
      rw [←ENNReal.ofReal_toReal hqT]
      exact ENNReal.ofReal_le_ofReal hInf
    exact htq.trans_le (hQ.trans (le_iSup (fun j=>ENNReal.ofReal (bgLowerApprox K w j x)) j))

theorem bg_lower_semicontinuous_bcf_approx {K:Set X}{w:X→ℝ≥0∞}
    (hw:LowerSemicontinuousOn w K):
    ∃ f:ℕ→X→ᵇℝ,
      (∀ j x,0≤f j x) ∧
      Monotone (fun j x=>f j x) ∧
      (∀ j,∀ x∈K,ENNReal.ofReal (f j x)≤w x) ∧
      (∀ x∈K,(⨆j:ℕ,ENNReal.ofReal (f j x))=w x):=by
  refine ⟨bgLowerApproxBCF K w,?_,?_,?_,?_⟩
  · exact fun j x=>bgLowerApprox_nonneg K w j x
  · exact bgLowerApprox_monotone K w
  · exact fun j x hx=>bgLowerApprox_le K w j hx
  · exact fun x hx=>bgLowerApprox_iSup hw hx

/-- On the actual lower-bounded boundary values, the shifted
ENNReal function is still lower semicontinuous. Values outside
K need no constraint or choice of representatives. -/
theorem bgShiftedLowerSemicontinuous {K:Set X}{v:X→EReal}
    (hv:LowerSemicontinuousOn v K){L:ℝ}(hL:∀x∈K,(L:EReal)≤v x):
    LowerSemicontinuousOn (fun x=>(v x-(L:EReal)).toENNReal) K:=by
  intro x hx q hq
  have hqx:(q:EReal)<v x-(L:EReal):=by
    have H:=EReal.coe_ennreal_lt_coe_ennreal_iff.mpr hq
    rwa [EReal.coe_toENNReal ((EReal.sub_nonneg (Or.inr (EReal.coe_ne_top L)) (Or.inr (EReal.coe_ne_bot L))).mpr (hL x hx))] at H
  have hqv:(q:EReal)+(L:EReal)<v x:=
    (EReal.lt_sub_iff_add_lt (Or.inl (EReal.coe_ne_bot L)) (Or.inl (EReal.coe_ne_top L))).mp hqx
  filter_upwards [hv x hx _ hqv,self_mem_nhdsWithin] with y hy hyK
  have hyq:(q:EReal)<v y-(L:EReal):=
    (EReal.lt_sub_iff_add_lt (Or.inl (EReal.coe_ne_bot L)) (Or.inl (EReal.coe_ne_top L))).mpr hy
  change q < (v y-(L:EReal)).toENNReal
  apply EReal.coe_ennreal_lt_coe_ennreal_iff.mp
  rwa [EReal.coe_toENNReal ((EReal.sub_nonneg (Or.inr (EReal.coe_ne_top L)) (Or.inr (EReal.coe_ne_bot L))).mpr (hL y hyK))]

/-- The exact EReal lower-bound version for Perron comparison.
The ambient real approximants share the lower bound L, lie
below v on the boundary, and increase with full shifted ENNReal
supremum. The endpoint integration may therefore use true MCT
with no finite-upper-bound hypothesis. -/
theorem bg_ereal_bcf_lower_approx {K:Set X}{v:X→EReal}
    (hv:LowerSemicontinuousOn v K){L:ℝ}(hL:∀x∈K,(L:EReal)≤v x):
    ∃ f:ℕ→X→ᵇℝ,
      (∀j x,L≤f j x) ∧ Monotone (fun j x=>f j x) ∧
      (∀j,∀ x∈K,(f j x:EReal)≤v x) ∧
      (∀x∈K,(⨆j:ℕ,ENNReal.ofReal (f j x-L))=(v x-(L:EReal)).toENNReal):=by
  let w:X→ℝ≥0∞:=fun x=>(v x-(L:EReal)).toENNReal
  obtain ⟨g,hg0,hgMono,hgLe,hgSup⟩:=
    bg_lower_semicontinuous_bcf_approx (bgShiftedLowerSemicontinuous hv hL)
  let f:ℕ→X→ᵇℝ:=fun j=>BoundedContinuousFunction.const X L+g j
  have hF (j:ℕ)(x:X):f j x=L+g j x:=rfl
  refine ⟨f,?_,?_,?_,?_⟩
  · intro j x
    rw [hF]
    linarith [hg0 j x]
  · intro j k hjk x
    simp only [hF]
    exact add_le_add le_rfl (hgMono hjk x)
  · intro j x hx
    have h1:((ENNReal.ofReal (g j x)):EReal)≤((w x):EReal):=
      EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hgLe j x hx)
    rw [EReal.coe_ennreal_ofReal,max_eq_left (by exact_mod_cast hg0 j x)] at h1
    change (g j x:EReal)≤(((v x-(L:EReal)).toENNReal):EReal) at h1
    rw [EReal.coe_toENNReal ((EReal.sub_nonneg (Or.inr (EReal.coe_ne_top L)) (Or.inr (EReal.coe_ne_bot L))).mpr (hL x hx))] at h1
    have hh:=EReal.add_le_of_le_sub h1
    rw [hF,add_comm,EReal.coe_add]
    exact hh
  · intro x hx
    simp only [hF,add_sub_cancel_left]
    exact hgSup x hx

end Caloric.Actual
