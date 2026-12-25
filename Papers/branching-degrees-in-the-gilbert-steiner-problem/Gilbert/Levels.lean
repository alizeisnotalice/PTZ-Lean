import Gilbert.AxialGap
noncomputable section
open scoped BigOperators
namespace GS
namespace Levels
/-- Largest scale first; the next levels together carry at most the current scale.
The selection function may retain any fraction of each shell independently. -/
def Admissible : List ℝ → Prop
| [] => True
| x::xs => 0<x ∧ xs.sum≤x ∧ Admissible xs

def selected (φ : ℝ→ℝ) (xs : List ℝ) : ℝ := (xs.map fun x => x*φ x).sum
def defect (p : ℝ) (φ : ℝ→ℝ) (xs : List ℝ) : ℝ :=
  (xs.map fun x => x^p*min (φ x) (1-φ x)).sum
def axial (p : ℝ) (φ : ℝ→ℝ) : List ℝ → ℝ
| [] => 0
| x::xs => φ x*((xs.sum+x)^p-xs.sum^p) + axial p φ xs

theorem selected_bounds (φ : ℝ→ℝ) (xs : List ℝ) (h : Admissible xs) (fr : ∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    0≤selected φ xs ∧ selected φ xs ≤ xs.sum := by
  induction xs with
  | nil => simp [selected]
  | cons x xs ih =>
    obtain ⟨xp,_,adm⟩ := h
    have f := fr x (List.mem_cons_self)
    have t := ih adm (fun r hr => fr r (List.mem_cons_of_mem _ hr))
    simp only [selected,List.map_cons,List.sum_cons] at t ⊢
    constructor
    · exact add_nonneg (mul_nonneg xp.le f.1) t.1
    · exact add_le_add (by simpa using mul_le_mul_of_nonneg_left f.2 xp.le) t.2

theorem first_gap (p : ℝ) (hp : 0<p) (hp' : p<1) (φ : ℝ→ℝ) (xs : List ℝ)
    (h : Admissible xs) (fr : ∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    axial p φ xs + (p*(1-p)*(2:ℝ)^(p-2)/4)*defect p φ xs ≤ (selected φ xs)^p := by
  induction xs with
  | nil => simp [axial,defect,selected,Real.zero_rpow hp.ne']
  | cons x xs ih =>
    obtain ⟨xp,Tx,adm⟩ := h
    have fr' := fun r (hr : r∈xs) => fr r (List.mem_cons_of_mem _ hr)
    have f := fr x (List.mem_cons_self)
    have T := selected_bounds φ xs adm fr'
    have localstep := axial_step hp hp' T.1 T.2 Tx xp f
    have prev := ih adm fr'
    simp only [axial,defect,selected,List.map_cons,List.sum_cons] at prev localstep ⊢
    rw [add_comm (x*φ x)] 
    linarith only [localstep,prev]

/-- Dyadic list (x,x/2,...); the exact number of levels is arbitrary. -/
def ladder : ℕ → ℝ → List ℝ
| 0,_ => []
| n+1,x => x::ladder n (x/2)

theorem ladder_admissible (n : ℕ) (x : ℝ) (xp : 0<x) :
    Admissible (ladder n x) ∧ (ladder n x).sum ≤ 2*x := by
  induction n generalizing x with
  | zero => simp [ladder,Admissible,xp.le]
  | succ n ih =>
    obtain ⟨a,t⟩ := ih (x/2) (by positivity)
    change (0<x ∧ (ladder n (x/2)).sum≤x ∧ Admissible (ladder n (x/2))) ∧ _
    refine ⟨⟨xp,by linarith,a⟩,?_⟩
    simp only [ladder,List.sum_cons]; linarith

theorem dyadic_first_gap {p : ℝ} (hp : 0<p) (hp' : p<1) (n : ℕ) (φ : ℝ→ℝ)
    (fr : ∀ x∈ladder n (1/2),φ x∈Set.Icc (0:ℝ) 1) :
    let xs := ladder n (1/2)
    axial p φ xs + (p*(1-p)*(2:ℝ)^(p-2)/4)*defect p φ xs ≤ (selected φ xs)^p :=
  first_gap p hp hp' φ _ (ladder_admissible n (1/2) (by norm_num)).1 fr
end Levels
end GS
