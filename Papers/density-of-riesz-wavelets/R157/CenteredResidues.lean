import R157.DilationShell
import Mathlib.MeasureTheory.Function.Floor
namespace R157
open Set Filter Real Finset MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}
abbrev ZVec (d:ℕ):=Fin d→ℤ
def latticeVec (k:ZVec d):X d:=WithLp.toLp 2 (fun i=>(k i:ℝ))
lemma latticeVec_apply (k:ZVec d)(i:Fin d):latticeVec k i=k i:=rfl
lemma latticeVec_add (k l:ZVec d):latticeVec (k+l)=latticeVec k+latticeVec l:=by
  ext i; simp [latticeVec,Int.cast_add,Pi.add_apply]
lemma latticeVec_neg (k:ZVec d):latticeVec (-k)= -latticeVec k:=by
  ext i; simp [latticeVec,Pi.neg_apply]
lemma latticeVec_sub (k l:ZVec d):latticeVec (k-l)=latticeVec k-latticeVec l:=by
  rw [sub_eq_add_neg,latticeVec_add,latticeVec_neg,←sub_eq_add_neg]
lemma latticeVec_zero:latticeVec (0:ZVec d)=0:=by ext i;simp [latticeVec]
lemma latticeVec_injective:Function.Injective (@latticeVec d):=by
  intro k l h
  funext i
  have H:(k i:ℝ)=(l i:ℝ):=congrArg (fun x:X d=>x i) h
  exact_mod_cast H
lemma latticeVec_norm_ge_one {k:ZVec d}(hk:k≠0):1≤‖latticeVec k‖:=by
  obtain ⟨i,hi⟩:∃i:Fin d,k i≠0:=by by_contra! H;exact hk (funext H)
  have h1:1≤|k i|:=by
    by_cases h:0≤k i
    · rw [abs_of_nonneg h];omega
    · rw [abs_of_nonpos (le_of_not_ge h)];omega
  have h2:‖(latticeVec k) i‖≤‖latticeVec k‖:=PiLp.norm_apply_le (p:=2) _ _
  rw [latticeVec_apply,Real.norm_eq_abs] at h2
  exact (by exact_mod_cast h1:1≤|(k i:ℝ)|).trans h2

def residueIndex (x:X d):ZVec d:=fun i=>⌊x i+1/2⌋
def residue (x:X d):X d:=x-latticeVec (residueIndex x)
lemma residue_coord (x:X d)(i:Fin d):residue x i=x i-(residueIndex x i:ℝ):=rfl
lemma residue_bounds (x:X d)(i:Fin d):-1/2≤residue x i∧residue x i<1/2:=by
  rw [residue_coord,residueIndex]
  constructor
  · linarith [Int.floor_le (x i+1/2)]
  · linarith [Int.lt_floor_add_one (x i+1/2)]
lemma residueIndex_period (x:X d)(k:ZVec d):residueIndex (x+latticeVec k)=residueIndex x+k:=by
  funext i
  change ⌊x i+(k i:ℝ)+1/2⌋=⌊x i+1/2⌋+k i
  rw [add_right_comm,Int.floor_add_intCast]
lemma residue_period (x:X d)(k:ZVec d):residue (x+latticeVec k)=residue x:=by
  rw [residue,residueIndex_period,latticeVec_add,add_sub_add_right_eq_sub]
  rfl
lemma residue_eq_of_bounds {x:X d}(h:∀i,-1/2≤x i∧x i<1/2):residue x=x:=by
  have H:residueIndex x=0:=by
    funext i
    change ⌊x i+1/2⌋=(0:ℤ)
    apply Int.floor_eq_iff.mpr
    constructor <;> push_cast <;> linarith [(h i).1,(h i).2]
  rw [residue,H,latticeVec_zero,sub_zero]
lemma residue_idempotent (x:X d):residue (residue x)=residue x:=
  residue_eq_of_bounds (residue_bounds x)
lemma residue_same (x y:X d):residue x=residue y↔∃k:ZVec d,y=x+latticeVec k:=by
  constructor
  · intro h
    refine ⟨residueIndex y-residueIndex x,?_⟩
    rw [latticeVec_sub]
    calc
      y=residue y+latticeVec (residueIndex y):=by unfold residue;abel
      _=residue x+latticeVec (residueIndex y):=by rw [h]
      _=_:=by unfold residue;abel
  · rintro ⟨k,rfl⟩
    exact (residue_period x k).symm
lemma residue_injOn_small {S:Set (X d)}(hS:∀x∈S,∀y∈S,dist x y<1):Set.InjOn residue S:=by
  intro x hx y hy he
  obtain ⟨k,hk⟩:=(residue_same x y).1 he
  by_cases hk0:k=0
  · simpa [hk0,latticeVec_zero] using hk.symm
  · have H:=hS x hx y hy
    rw [dist_comm,dist_eq_norm,hk,add_sub_cancel_left] at H
    exact (not_lt_of_ge (latticeVec_norm_ge_one hk0) H).elim
lemma residue_neg_of_interior (x:X d)(h:∀i,-1/2<residue x i):residue (-x)= -residue x:=by
  have hE:-x= -residue x+latticeVec (-residueIndex x):=by
    rw [residue,latticeVec_neg,neg_sub]
    abel
  rw [hE,residue_period]
  exact residue_eq_of_bounds (fun i=>by
    change -1/2≤ -residue x i∧ -residue x i<1/2
    constructor <;> linarith [(residue_bounds x i).2,h i])

def closedCube (d:ℕ):Set (X d):={x | ∀i, -1/2≤x i∧x i<1/2}
def openCube (d:ℕ):Set (X d):={x | ∀i, -1/2<x i∧x i<1/2}
lemma residue_mem_cube (x:X d):residue x∈closedCube d:=residue_bounds x
lemma cube_norm_le (x:X d)(hx:x∈closedCube d):‖x‖≤Real.sqrt d/2:=by
  rw [EuclideanSpace.norm_eq]
  have H:∑i:Fin d,‖x i‖^2≤(d:ℝ)/4:=by
    calc
      _≤∑i:Fin d,(1/4:ℝ):=Finset.sum_le_sum fun i _=>by
        rw [Real.norm_eq_abs]
        have hi:|x i|≤1/2:=abs_le.mpr ⟨by linarith [(hx i).1],(hx i).2.le⟩
        nlinarith [abs_nonneg (x i)]
      _=_:=by simp [div_eq_mul_inv,mul_comm]
  calc
    _≤Real.sqrt ((d:ℝ)/4):=Real.sqrt_le_sqrt H
    _=_:=by rw [Real.sqrt_div (by positivity),show Real.sqrt (4:ℝ)=2 by rw [show (4:ℝ)=2^2 by norm_num,Real.sqrt_sq (by norm_num)]]

lemma coord_measurable (i:Fin d):Measurable (fun x:X d=>x i):=
  (measurable_pi_apply i).comp (MeasurableEquiv.toLp 2 (Fin d→ℝ)).symm.measurable
lemma residueIndex_measurable:Measurable (@residueIndex d):=
  Measurable.of_eval (fun i=>Int.measurable_floor.comp ((coord_measurable i).add_const _))
lemma latticeVec_measurable:Measurable (@latticeVec d):=
  (MeasurableEquiv.toLp 2 (Fin d→ℝ)).measurable.comp
    (Measurable.of_eval (fun i=>(measurable_of_countable (fun k:ℤ=>(k:ℝ))).comp (measurable_pi_apply i)))
lemma residue_measurable:Measurable (@residue d):=measurable_id.sub (latticeVec_measurable.comp residueIndex_measurable)
lemma openCube_measurable (d:ℕ):MeasurableSet (openCube d):=by
  have he:openCube d=⋂i:Fin d,(fun x:X d=>x i) ⁻¹' Ioo (-1/2:ℝ) (1/2):=by ext x;simp [openCube]
  rw [he]
  exact MeasurableSet.iInter (fun i=>(coord_measurable i) measurableSet_Ioo)
lemma closedCube_measurable (d:ℕ):MeasurableSet (closedCube d):=by
  have he:closedCube d=⋂i:Fin d,(fun x:X d=>x i) ⁻¹' Ico (-1/2:ℝ) (1/2):=by ext x;simp [closedCube]
  rw [he]
  exact MeasurableSet.iInter (fun i=>(coord_measurable i) measurableSet_Ico)
lemma coordinate_hyperplane_null (i:Fin d)(a:ℝ):volume {x:X d|x i=a}=0:=by
  have h:=Measure.pi_eval_preimage_null (fun _:Fin d=>(volume:Measure ℝ)) (i:=i) (s:={a}) (measure_singleton a)
  have hE:=EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hMeas:MeasurableSet ((fun x:Fin d→ℝ=>x i) ⁻¹' ({a}:Set ℝ)):=
    (measurable_pi_apply i) (measurableSet_singleton _)
  have H:=hE.measure_preimage hMeas.nullMeasurableSet
  rw [show (volume:Measure (Fin d→ℝ))=Measure.pi (fun _:Fin d=>(volume:Measure ℝ)) from rfl,h] at H
  exact H
end
end R157
