import Caloric.ActualBlockTranslation
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.Order.Floor.Ring

/-! Original locally finite periodic extension of the actual
closed block D⊂C×[0,7], with its reflected block D* at
15−t and translations by (j,16m−15/2). Every copy is
literal, spatial and temporal shifts both certified.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1700000

abbrev ActualPeriodicIndex:=ℤ×ℤ×Bool

def actualPeriodicBase (D:Set (SpaceTime 1))(b:Bool):Set (SpaceTime 1):=
  if b then actualBlockReflect 15 '' D else D

def actualPeriodicTranslation (j m:ℤ)(z:SpaceTime 1):SpaceTime 1:=
  actualBlockTranslate (renewalScalarPoint (j:ℝ)) (16*(m:ℝ)-15/2) z

def actualPeriodicCopy (D:Set (SpaceTime 1))(i:ActualPeriodicIndex):Set (SpaceTime 1):=
  actualPeriodicTranslation i.1 i.2.1 '' actualPeriodicBase D i.2.2

def actualPeriodicObstacle (D:Set (SpaceTime 1)):Set (SpaceTime 1):=
  ⋃i:ActualPeriodicIndex,actualPeriodicCopy D i

theorem actualPeriodicObstacle_eq (D:Set (SpaceTime 1)):
    actualPeriodicObstacle D=⋃(j:ℤ)(m:ℤ),actualPeriodicTranslation j m '' (D∪actualBlockReflect 15 '' D):=by
  ext x
  unfold actualPeriodicObstacle actualPeriodicCopy
  constructor
  · intro h
    obtain ⟨⟨j,m,b⟩,hb⟩:=mem_iUnion.mp h
    refine mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨m,?_⟩⟩
    obtain ⟨y,hy,hxy⟩:=hb
    refine ⟨y,?_,hxy⟩
    cases b
    · exact Or.inl (by simpa [actualPeriodicBase] using hy)
    · exact Or.inr (by simpa [actualPeriodicBase] using hy)
  · intro h
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    obtain ⟨m,hm⟩:=mem_iUnion.mp hj
    obtain ⟨y,hy,hxy⟩:=hm
    rcases hy with hy|hy
    · exact mem_iUnion.mpr ⟨(j,m,false),y,by simpa [actualPeriodicBase] using hy,hxy⟩
    · exact mem_iUnion.mpr ⟨(j,m,true),y,by simpa [actualPeriodicBase] using hy,hxy⟩

theorem actualPeriodicBase_compact {D:Set (SpaceTime 1)}(hD:IsCompact D)(b:Bool):
    IsCompact (actualPeriodicBase D b):=by
  cases b
  · simpa [actualPeriodicBase] using hD
  · simpa [actualPeriodicBase] using hD.image (actualBlockReflect_continuous 15)

theorem actualPeriodicCopy_compact {D:Set (SpaceTime 1)}(hD:IsCompact D)(i:ActualPeriodicIndex):
    IsCompact (actualPeriodicCopy D i):=
  (actualPeriodicBase_compact hD i.2.2).image (actualBlockTranslate_continuous _ _)

theorem actualPeriodicBase_bounds {D:Set (SpaceTime 1)}
    (hX:∀z∈D,|z.1 0|≤1)
    (hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)(b:Bool):
    ∀z∈actualPeriodicBase D b,|z.1 0|≤1∧0≤timeValue z.2∧timeValue z.2≤15:=by
  intro z hz
  cases b
  · have hy:z∈D:=by simpa [actualPeriodicBase] using hz
    exact ⟨hX _ hy,(hT _ hy).1,(hT _ hy).2.trans (by norm_num)⟩
  · obtain ⟨y,hy,rfl⟩:z∈actualBlockReflect 15 '' D:=by simpa [actualPeriodicBase] using hz
    refine ⟨hX y hy,?_,?_⟩
    · change 0≤15-timeValue y.2
      linarith [(hT _ hy).2]
    · change 15-timeValue y.2≤15
      linarith [(hT _ hy).1]

/-- Actual closedness is proved from locally finite copies,
not postulated for the periodic union. -/
theorem actualPeriodicCopy_locallyFinite {D:Set (SpaceTime 1)}
    (hX:∀z∈D,|z.1 0|≤1)
    (hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7):
    LocallyFinite (actualPeriodicCopy D):=by
  intro z
  let N:ℤ:=⌈|z.1 0|+|timeValue z.2|+25⌉
  let B:Set ActualPeriodicIndex:=Icc (-N) N×ˢ(Icc (-N) N×ˢ univ)
  refine ⟨ball z 1,ball_mem_nhds z one_pos,?_⟩
  have hB:B.Finite:=(finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_univ:Set.Finite (univ:Set Bool)))
  apply hB.subset
  rintro ⟨j,m,b⟩ ⟨x,hCopy,hBall⟩
  obtain ⟨y,hy,rfl⟩:=hCopy
  have hBounds:=actualPeriodicBase_bounds hX hT b y hy
  change dist (actualPeriodicTranslation j m y) z<1 at hBall
  rw [parabolic_dist,max_lt_iff] at hBall
  have hXgap:|(actualPeriodicTranslation j m y).1 0-z.1 0|<1:=by
    have hn:=hBall.1
    rw [←dist_eq_norm,scalar_space_one_dist] at hn
    exact hn
  have hTgap:|timeValue (actualPeriodicTranslation j m y).2-timeValue z.2|<1:=by
    have hh:√|timeValue (actualPeriodicTranslation j m y).2-timeValue z.2|<1:=hBall.2
    simpa using (sqrt_abs_lt_iff (by norm_num:0<(1:ℝ))).1 hh
  change |y.1 0+(j:ℝ)-z.1 0|<1 at hXgap
  change |timeValue y.2+(16*(m:ℝ)-15/2)-timeValue z.2|<1 at hTgap
  have hj:|(j:ℝ)|≤|z.1 0|+2:=by
    have h1:=abs_add_le (y.1 0+(j:ℝ)-z.1 0) (z.1 0-y.1 0)
    rw [show y.1 0+(j:ℝ)-z.1 0+(z.1 0-y.1 0)=(j:ℝ) by ring] at h1
    have h3:|z.1 0-y.1 0|≤|z.1 0|+|y.1 0|:=by
      simpa [sub_eq_add_neg,abs_neg] using abs_add_le (z.1 0) (-y.1 0)
    linarith [hBounds.1]
  have hm:|(m:ℝ)|≤|timeValue z.2|+24:=by
    have hs1:=abs_le.mp hTgap.le
    have htz:=abs_le.mp (le_refl |timeValue z.2|)
    apply abs_le.mpr
    constructor <;> linarith [hBounds.2.1,hBounds.2.2,abs_nonneg (timeValue z.2)]
  have hN:|z.1 0|+|timeValue z.2|+25≤(N:ℝ):=Int.le_ceil _
  have hj':|(j:ℝ)|≤(N:ℝ):=hj.trans (by linarith [abs_nonneg (timeValue z.2)])
  have hm':|(m:ℝ)|≤(N:ℝ):=hm.trans (by linarith [abs_nonneg (z.1 0)])
  obtain ⟨hjL,hjR⟩:=abs_le.mp hj'
  obtain ⟨hmL,hmR⟩:=abs_le.mp hm'
  change j∈Icc (-N) N∧m∈Icc (-N) N∧b∈(univ:Set Bool)
  exact ⟨⟨by exact_mod_cast hjL,by exact_mod_cast hjR⟩,
    ⟨by exact_mod_cast hmL,by exact_mod_cast hmR⟩,mem_univ _⟩

theorem actualPeriodicObstacle_closed {D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hX:∀z∈D,|z.1 0|≤1)
    (hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7):
    IsClosed (actualPeriodicObstacle D):=
  (actualPeriodicCopy_locallyFinite hX hT).isClosed_iUnion (fun i=>(actualPeriodicCopy_compact hD i).isClosed)

/-- The actual periodic obstacle is time-symmetric about zero;
the involution of copy labels is (j,m,b)↦(j,−m,!b). -/
theorem actualPeriodicObstacle_timeReflect (D:Set (SpaceTime 1)):
    timeReflect '' actualPeriodicObstacle D=actualPeriodicObstacle D:=by
  have hs:∀x∈actualPeriodicObstacle D,timeReflect x∈actualPeriodicObstacle D:=by
    intro x hx
    obtain ⟨⟨j,m,b⟩,hb⟩:=mem_iUnion.mp hx
    obtain ⟨y,hy,rfl⟩:=hb
    refine mem_iUnion.mpr ⟨(j,-m,!b),actualBlockReflect 15 y,?_,?_⟩
    · cases b
      · exact mem_image_of_mem _ (by simpa [actualPeriodicBase] using hy)
      · obtain ⟨w,hw,rfl⟩:y∈actualBlockReflect 15 '' D:=by simpa [actualPeriodicBase] using hy
        change actualBlockReflect 15 (actualBlockReflect 15 w)∈D
        rwa [actualBlockReflect_involutive 15 w]
    · apply Prod.ext
      · rfl
      · simp [actualPeriodicTranslation,actualBlockTranslate,actualBlockReflect,timeReflect]
        ring
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hs y hy
  · intro hx
    exact ⟨timeReflect x,hs _ hx,timeReflect_involutive x⟩

end Caloric.Actual
