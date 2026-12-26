import Directional.CompleteGapTransfer
namespace Directional
open Set Finset Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 2300000

def divisionSet (a:ℝ)(v:ℕ→ℝ):Set ℝ:=insert a (range v)
/-- The component of the complement of the closed division set which
contains x: no division point is met anywhere on the connecting interval. -/
def gapComponent (D:Set ℝ)(x:ℝ):Set ℝ:={y|Disjoint (Icc (min x y) (max x y)) D}

/-- Literal complete-gap convention, including arbitrary lacunarity
parameter, arbitrary signs, retained division points, and the limit point.
Every complementary interval is tested, not only intervals between
successive terms of a sequence. -/
def LiteralGapClass (lam:ℝ):ℕ→Set ℝ→Prop
  | 0,S=>S.Subsingleton
  | q+1,S=>∃ (a:ℝ)(v:ℕ→ℝ)(l r:ℝ),
    Tendsto v atTop (𝓝 a) ∧
    (∀ n,|v (n+1)-a|≤lam*|v n-a|) ∧
    l∈divisionSet a v ∧ r∈divisionSet a v ∧
    (∀z∈divisionSet a v,l ≤ z∧z ≤ r) ∧ S⊆Ioo l r ∧
    ∀ x∈S,x∉divisionSet a v→LiteralGapClass lam q (S∩gapComponent (divisionSet a v) x)

def LiteralGapCover (lam:ℝ)(q K:ℕ)(S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,LiteralGapClass lam q (P i)) ∧ S⊆⋃ i,P i

lemma literalGap_mono {lam:ℝ}{q:ℕ}{S T:Set ℝ}(h:LiteralGapClass lam q T)(hST:S⊆T):
    LiteralGapClass lam q S:=by
  induction q generalizing S T with
  |zero=>exact fun _ hx _ hy => h (hST hx) (hST hy)
  |succ q ih=>
    obtain ⟨a,v,l,r,hv,hdec,hl,hr,hB,hT,hG⟩:=h
    exact ⟨a,v,l,r,hv,hdec,hl,hr,hB,hST.trans hT,
      fun x hx hn=>ih (hG x (hST hx) hn) (fun y hy=>⟨hST hy.1,hy.2⟩)⟩

lemma geoPoint_extreme (a b:ℝ)(side:Bool)(hb:0 < b):
    ∀ z∈divisionSet a (geoPoint a b side),min a (geoPoint a b side 0) ≤ z ∧ z ≤ max a (geoPoint a b side 0):=by
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl|hz
  · exact ⟨min_le_left ..,le_max_left ..⟩
  · obtain ⟨n,rfl⟩:=hz
    have hn:geoRadius b n ≤ b:=by
      have H:=radius_antitone hb.le (Nat.zero_le n)
      simpa only [geoRadius,pow_zero,mul_one] using H
    have hp:0 < geoRadius b n:=radius_pos hb n
    cases side <;> simp [geoPoint,sideSign,geoRadius,hb.le] at *
    all_goals linarith

lemma geom_strictSide_between {a b:ℝ}{side:Bool}(hb:0 < b){x:ℝ}(hx:x∈strictSide a b side):
    x∈Ioo (min a (geoPoint a b side 0)) (max a (geoPoint a b side 0)):=by
  have h1:=hx.1
  have h2:=abs_lt.mp hx.2
  cases side <;> simp [oneSide,sideSign,geoPoint,geoRadius,hb.le] at *
  all_goals constructor <;> linarith

/-- The stronger monotone geometric-gap witnesses lie in the literal
complete-gap class. -/
theorem gapClass_literal (q:ℕ){S:Set ℝ}(hS:GapClass q S):LiteralGapClass (1/2) q S:=by
  induction q generalizing S with
  |zero=>exact hS
  |succ q ih=>
    obtain ⟨a,b,side,hb,hS,hAvoid,hGap⟩:=hS
    let v:=geoPoint a b side
    let l:=min a (v 0)
    let r:=max a (v 0)
    have ha:a∈divisionSet a v:=Set.mem_insert _ _
    have hv0:v 0∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨0,rfl⟩
    have hl:l∈divisionSet a v:=by rcases le_total a (v 0) with H|H <;> simp [l,min_eq_left,min_eq_right,H,ha,hv0]
    have hr:r∈divisionSet a v:=by rcases le_total a (v 0) with H|H <;> simp [r,max_eq_left,max_eq_right,H,ha,hv0]
    refine ⟨a,v,l,r,geoPoint_tendsto a b side,?_ ,hl,hr,geoPoint_extreme a b side hb,?_ ,?_⟩
    · intro n
      exact (geoPoint_lacunary hb a side n).le
    · intro x hx
      exact geom_strictSide_between hb (hS hx)
    · intro x hx hn
      obtain ⟨j,hj⟩:=geoGap_exists hb (hS hx) (hAvoid x hx)
      apply literalGap_mono (ih (hGap j))
      intro y hy
      refine ⟨hy.1,?_⟩
      have hX:=hj
      have hI:=geoGap_Ioo hb a side j
      -- Explicitly exclude either endpoint between x and y.
      cases side
      · simp only [Bool.false_eq_true,if_false] at hI
        rw [hI] at hX ⊢
        have hA:v j∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j,rfl⟩
        have hB:v (j+1)∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j+1,rfl⟩
        constructor
        · by_contra hc
          have H : y ≤ v j := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v j∈Icc (min x y) (max x y) from
            ⟨(min_le_right ..).trans H, hX.1.le.trans (le_max_left ..)⟩)) hA
        · by_contra hc
          have H : v (j+1) ≤ y := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v (j+1)∈Icc (min x y) (max x y) from
            ⟨(min_le_left ..).trans hX.2.le,H.trans (le_max_right ..)⟩)) hB
      · simp only [if_true] at hI
        rw [hI] at hX ⊢
        have hA:v (j+1)∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j+1,rfl⟩
        have hB:v j∈divisionSet a v:=Set.mem_insert_of_mem _ ⟨j,rfl⟩
        constructor
        · by_contra hc
          have H : y ≤ v (j+1) := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v (j+1)∈Icc (min x y) (max x y) from
            ⟨(min_le_right ..).trans H,hX.1.le.trans (le_max_left ..)⟩)) hA
        · by_contra hc
          have H : v j ≤ y := le_of_not_gt hc
          exact (Set.disjoint_left.mp hy.2 (show v j∈Icc (min x y) (max x y) from
            ⟨(min_le_left ..).trans hX.2.le,H.trans (le_max_right ..)⟩)) hB

theorem gapCover_literal {q K:ℕ}{S:Set ℝ}(h:GapCover q K S):LiteralGapCover (1/2) q K S:=by
  obtain ⟨P,hP,hS⟩:=h
  exact ⟨P,fun i=>gapClass_literal q (hP i),hS⟩
end
end Directional
