import Caloric.PackingHit
import Caloric.ActualBlockTranslation
import Mathlib.Algebra.Order.Round
import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Fintype.Pi

/-! Actual unscaled periodic lattice of compact boxes from the
original packing proof. Exact coordinatewise nearest lattice origin
and locally finite closedness; no stochastic surrogate.
Source-only pending sole compiler handoff. -/
noncomputable section
open scoped ENNReal NNReal Topology ProbabilityTheory MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1500000

abbrev PackLatticeIndex (n:ℕ):=Fin n→ℤ

def packLatticeShift {n:ℕ}(b:PackLatticeIndex n):Spatial n :=
  WithLp.toLp 2 (fun i=>3*(b i:ℝ))

def packLatticeCopy {n:ℕ}(b:PackLatticeIndex n):Set (SpaceTime n):=
  actualBlockTranslate (packLatticeShift b) 0 '' packSet n

def packLatticeSet (n:ℕ):Set (SpaceTime n):=⋃b:PackLatticeIndex n,packLatticeCopy b

theorem packLatticeCopy_compact {n:ℕ}(b:PackLatticeIndex n):
    IsCompact (packLatticeCopy b):=
  (packSet_compact n).image (actualBlockTranslate_continuous _ _)

theorem packLatticeCopy_time {n:ℕ}{b:PackLatticeIndex n}{z:SpaceTime n}
    (hz:z∈packLatticeCopy b):timeValue z.2∈Icc (1:ℝ) 2:=by
  obtain ⟨w,hw,rfl⟩:=hz
  simpa [actualBlockTranslate] using (packSet_bounds hw).2

theorem packLatticeSet_time {n:ℕ}{z:SpaceTime n}(hz:z∈packLatticeSet n):
    timeValue z.2∈Icc (1:ℝ) 2:=by
  obtain ⟨b,hb⟩:=mem_iUnion.mp hz
  exact packLatticeCopy_time hb

theorem packLattice_locallyFinite (n:ℕ):LocallyFinite (@packLatticeCopy n):=by
  intro z
  let N(i:Fin n):ℤ:=⌈|z.1 i|+2⌉
  let B:Set (PackLatticeIndex n):=Set.pi univ (fun i=>Icc (-N i) (N i))
  refine ⟨ball z 1,ball_mem_nhds z one_pos,?_⟩
  have hB:B.Finite:=Set.Finite.pi (fun i=>finite_Icc _ _)
  apply hB.subset
  rintro b ⟨w,hw,hD⟩
  obtain ⟨y,hy,rfl⟩:=hw
  change dist (actualBlockTranslate (packLatticeShift b) 0 y) z<1 at hD
  rw [parabolic_dist,max_lt_iff] at hD
  intro i hi
  have hNorm:=PiLp.norm_apply_le
    ((actualBlockTranslate (packLatticeShift b) 0 y).1-z.1) i
  have hCoord:|y.1 i+3*(b i:ℝ)-z.1 i|<1:=by
    apply lt_of_le_of_lt _ hD.1
    simpa [actualBlockTranslate,packLatticeShift,PiLp.add_apply,PiLp.sub_apply,Real.norm_eq_abs] using hNorm
  have hY:0≤y.1 i∧y.1 i≤1:=(packSet_bounds hy).1 i
  have hAbs:|(b i:ℝ)|≤|z.1 i|+2:=by
    apply abs_le.mpr
    constructor <;> linarith [(abs_lt.mp hCoord).1,(abs_lt.mp hCoord).2,
      le_abs_self (z.1 i),neg_abs_le (z.1 i),abs_nonneg (z.1 i)]
  have hN:|z.1 i|+2≤(N i:ℝ):=Int.le_ceil _
  obtain ⟨hl,hu⟩:=abs_le.mp (hAbs.trans hN)
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem packLatticeSet_closed (n:ℕ):IsClosed (packLatticeSet n):=
  (packLattice_locallyFinite n).isClosed_iUnion fun b=>(packLatticeCopy_compact b).isClosed

theorem packLattice_near {n:ℕ}(x:Spatial n):
    ∃b:PackLatticeIndex n,∀i:Fin n,|(x-packLatticeShift b) i|≤3/2:=by
  let b:PackLatticeIndex n:=fun i=>round (x i/3)
  refine ⟨b,?_⟩
  intro i
  have h1:=sub_half_lt_round (x i/3)
  have h2:=round_le_add_half (x i/3)
  change |x i-3*(b i:ℝ)|≤3/2
  apply abs_le.mpr
  unfold b
  constructor <;> linarith

theorem packLattice_uniform_hit {n:ℕ}(hn:0<n):
    ∃ p:ℝ≥0∞,0<p ∧ p≤1 ∧ ∀ x:Spatial n,
      p≤wienerMeasure n {ω|exitTime .forward (packLatticeSet n)ᶜ (paraMake (x,0)) ω≤2}:=by
  obtain ⟨p,hp,hp1,hHit⟩:=pack_uniform_hit hn
  refine ⟨p,hp,hp1,?_⟩
  intro x
  obtain ⟨b,hb⟩:=packLattice_near x
  let y:=x-packLatticeShift b
  apply (hHit y hb).trans
  apply measure_mono
  rintro ω ⟨u,hu,hMem⟩
  have hT:(u:ℝ)≤2:=by
    have ht:timeValue (trajectory .forward (paraMake (y,0)) ω u).2≤2:=(packSet_bounds hMem).2.2
    simpa [trajectory,clockTime,paraMake] using ht
  have he:actualBlockTranslate (packLatticeShift b) 0 (paraMake (y,0))=paraMake (x,0):=by
    apply Prod.ext
    · change x-packLatticeShift b+packLatticeShift b=x
      abel
    · simp [actualBlockTranslate,paraMake]
  have hIn:trajectory .forward (paraMake (x,0)) ω u∈packLatticeCopy b:=by
    refine ⟨_,hMem,?_⟩
    rw [actualBlockTranslate_trajectory,he]
  have hOut:trajectory .forward (paraMake (x,0)) ω u∉(packLatticeSet n)ᶜ:=by
    exact not_not.mpr (mem_iUnion.mpr ⟨b,hIn⟩)
  have hExit:=exitTime_le_of_outside_at (packLatticeSet_closed n).isOpen_compl
    (paraMake (x,0)) ω u hOut
  exact hExit.trans (by exact_mod_cast hT)

end Caloric.Actual
