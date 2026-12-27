import Caloric.ActualJWStoppedEnvelope
import Caloric.ActualJWStoppingToContent
import Caloric.ActualJWOriginalCellContent

/-! Exact original mass support and geometric cover after the actual
finite stopping algorithm. Zero-capacity original pieces are removed
only with the independently proved genuine measure-null property.
Heavy expanded closed squares and retained original compact pieces
cover every other original piece, including its boundary.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Caloric.JWFrostman
open JWGridSquare
set_option maxHeartbeats 1500000

theorem jw_grid_side_le_one {N:ℕ}(Q:JWGridSquare N):Q.side≤1:=by
  have hQ:(Q.unitSide:ℝ)≤(2:ℝ)^N:=by
    unfold unitSide
    push_cast
    exact pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega)
  unfold side
  exact (mul_le_mul_of_nonneg_right hQ (physicalMesh_pos N).le).trans_eq (by
    rw [mul_comm,physicalMesh_mul_top])

theorem jw_physical_closedSquare_ediam {N:ℕ}(Q:JWGridSquare N)(k:ℕ):
    ediam (physicalPoint N '' Q.closedSquare k)≤
      ENNReal.ofReal ((2*((2:ℝ)*k+1))*Q.side):=by
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have hb(i:Fin 2):|x i-y i|≤((2:ℝ)*k+1)*(Q.unitSide:ℝ):=by
    have hX:=(mem_closedSquare_iff Q k x).mp hx i
    have hY:=(mem_closedSquare_iff Q k y).mp hy i
    unfold lower upper at hX hY
    push_cast at hX hY
    apply abs_le.mpr
    exact ⟨by nlinarith [hX.1,hY.2],by nlinarith [hX.2,hY.1]⟩
  have hh:physicalPoint N x-physicalPoint N y=
      physicalMesh N • WithLp.toLp 2 (x-y):=by
    unfold physicalPoint
    ext i
    change physicalMesh N*x i-physicalMesh N*y i=physicalMesh N*(x i-y i)
    ring
  let B:ℝ:=((2:ℝ)*k+1)*(Q.unitSide:ℝ)
  have hB:0≤B:=mul_nonneg (by positivity) (by exact_mod_cast Q.unitSide_pos.le)
  have hS(i:Fin 2):(x i-y i)^2≤B^2:=by
    rw [←sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) hB).2 (hb i)
  have hNorm:‖WithLp.toLp 2 (x-y)‖≤2*B:=by
    have hSq:‖WithLp.toLp 2 (x-y)‖^2=(x 0-y 0)^2+(x 1-y 1)^2:=by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      rfl
    by_contra! hN
    have hContra:0<(‖WithLp.toLp 2 (x-y)‖-2*B)*(‖WithLp.toLp 2 (x-y)‖+2*B):=
      mul_pos (sub_pos.mpr hN) (by linarith : 0<‖WithLp.toLp 2 (x-y)‖+2*B)
    nlinarith [hS 0,hS 1,sq_nonneg B]
  rw [dist_eq_norm,hh,norm_smul,Real.norm_eq_abs,abs_of_pos (physicalMesh_pos N)]
  calc
    _≤physicalMesh N*(2*B):=mul_le_mul_of_nonneg_left hNorm (physicalMesh_pos N).le
    _=_:=by unfold B side;ring

theorem jw_positive_piece_mass_full {N:ℕ}
    (O S:Finset (JWGridSquare N))(K:JWGridSquare N→Set (Fin 2→ℝ))
    (hSO:S⊆O)(hK:∀P∈O,IsCompact (K P))
    (μ:Measure (Fin 2→ℝ))(hFull:μ (⋃P∈O,K P)ᶜ=0)
    (hZero:∀P∈O,P∉S→μ (K P)=0):μ (⋃P∈S,K P)ᶜ=0:=by
  have hSub:(⋃P∈S,K P)ᶜ⊆(⋃P∈O,K P)ᶜ∪⋃P∈O\S,K P:=by
    intro x hx
    by_cases h:x∈⋃P∈O,K P
    · obtain ⟨P,hP,hXP⟩:=mem_iUnion₂.mp h
      have hn:P∉S:=fun hPS=>hx (mem_iUnion₂.mpr ⟨P,hPS,hXP⟩)
      exact Or.inr (mem_iUnion₂.mpr ⟨P,Finset.mem_sdiff.mpr ⟨hP,hn⟩,hXP⟩)
    · exact Or.inl h
  have hU:μ (⋃P∈O\S,K P)=0:=by
    apply le_antisymm _ bot_le
    refine (measure_biUnion_finset_le _ _).trans ?_
    exact le_of_eq (Finset.sum_eq_zero (fun P hp=>
      hZero P (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2))
  exact measure_mono_null hSub (measure_union_null hFull hU)

theorem jw_stopped_original_cover {N k:ℕ}{S A:Finset (JWGridSquare N)}
    (D:JWStoppingState N k S A)
    (K:JWGridSquare N→Set (Fin 2→ℝ))(hK:∀P∈S,K P⊆P.closedSquare 0):
    (⋃P∈S,K P)⊆
      (⋃P∈D.retainedHeavy,P.closedSquare (2*k))∪(⋃P∈D.retainedOriginal,K P):=by
  intro x hx
  obtain ⟨P,hP,hXP⟩:=mem_iUnion₂.mp hx
  obtain ⟨R,hR,hEither,hSub⟩:=D.cover P hP
  by_cases hh:R∈D.history
  · exact Or.inl (mem_iUnion₂.mpr ⟨R,Finset.mem_filter.mpr ⟨hR,hh⟩,
      hSub (hK P hP hXP)⟩)
  · have he:P=R:=hEither.resolve_right hh
    subst R
    exact Or.inr (mem_iUnion₂.mpr ⟨P,Finset.mem_filter.mpr ⟨hR,hP,hh⟩,hXP⟩)

theorem jw_content_compact_finite' {X:Type*}[MetricSpace X]{K:Set X}
    (hK:IsCompact K){s:ℝ}(hs:0≤s):jwHausdorffContent s K≠∞:=by
  have hC:=jwHausdorffContent_le_countable_cover s K (fun _:Unit=>K)
    (fun x hx=>mem_iUnion.mpr ⟨(),hx⟩)
  rw [tsum_fintype] at hC
  have hB:ediam K≠∞:=hK.isBounded.ediam_ne_top
  exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hs hB)
    (by simpa using hC)

end Caloric.Actual
