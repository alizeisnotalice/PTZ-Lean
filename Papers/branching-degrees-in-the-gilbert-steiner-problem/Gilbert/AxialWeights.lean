import Gilbert.MajorityLevels
noncomputable section
namespace GS.Levels
/-- The smallest level of the nonempty ladder, extended to n=0 so the
geometric telescoping identity holds without an exceptional endpoint. -/
def floorScale (n:ℕ) (x:ℝ) := 2*x/(2:ℝ)^n
theorem floorScale_step (n:ℕ)(x:ℝ) : floorScale (n+1) x=floorScale n (x/2) := by
  simp only [floorScale,pow_succ];ring
theorem ladder_sum (n:ℕ)(x:ℝ) : (ladder n x).sum=2*x-floorScale n x := by
  induction n generalizing x with
  | zero => simp [ladder,floorScale]
  | succ n ih => simp only [ladder,List.sum_cons,ih,floorScale_step];ring
theorem floorScale_positive (n:ℕ){x:ℝ}(xp:0<x) : 0<floorScale n x := by unfold floorScale;positivity
theorem ladder_range {n:ℕ}{x r:ℝ} (xp:0<x) (hr:r∈ladder n x) :
    floorScale n x ≤ r ∧ r≤x := by
  induction n generalizing x with
  | zero => simp [ladder] at hr
  | succ n ih =>
    rw [floorScale_step]
    rcases List.mem_cons.mp hr with eq|hh
    · subst r
      have non:=sum_nonnegative _ (ladder_admissible n (x/2) (by positivity)).1
      rw [ladder_sum] at non;exact ⟨by linarith,le_rfl⟩
    · obtain ⟨rr,rx⟩:=ih (by positivity : 0<x/2) hh
      exact ⟨rr,by linarith⟩
theorem ladder_nodup (n:ℕ){x:ℝ}(xp:0<x) : (ladder n x).Nodup := by
  induction n generalizing x with
  | zero => simp [ladder]
  | succ n ih =>
    apply List.nodup_cons.mpr
    exact ⟨fun h=>by have := (ladder_range (by positivity : 0<x/2) h).2;linarith,ih (by positivity)⟩

/-- Coefficient of axial latitude at scale r, with l equal to the smallest
positive mass. It depends only on the scale, not a choice of enumeration. -/
def coeff (p l r:ℝ) := ((2*r-l)^p-(r-l)^p)/r^p
theorem coeff_bounds {p l r:ℝ} (pp:0<p) (p1:p≤1) (rp:0<r) (h:l≤r) :
    coeff p l r∈Set.Icc (0:ℝ) 1 := by
  have t0:=sub_nonneg.mpr h
  have P:=Real.rpow_pos_of_pos rp p
  have pos:=Real.rpow_le_rpow t0 (by linarith : r-l≤2*r-l) pp.le
  have hi:=diminishing_increment (p:=p) pp p1 (A:=0) (T:=r-l) le_rfl t0 rp.le
  rw [zero_add,Real.zero_rpow pp.ne',sub_zero,show r-l+r=2*r-l by ring] at hi
  exact ⟨div_nonneg (sub_nonneg.mpr pos) P.le,(div_le_one P).mpr hi⟩
theorem axial_as_sum {p x:ℝ} (xp:0<x) (n:ℕ)(φ:ℝ→ℝ) :
    axial p φ (ladder n x) =
    ((ladder n x).map (fun r=>φ r*(coeff p (floorScale n x) r*r^p))).sum := by
  induction n generalizing x with
  | zero => simp [axial,ladder]
  | succ n ih =>
    simp only [ladder,axial,List.map_cons,List.sum_cons,ih (by positivity : 0<x/2),floorScale_step]
    apply congrArg (·+_)
    apply congrArg (φ x*·)
    rw [coeff,div_mul_cancel₀ _ (Real.rpow_pos_of_pos xp p).ne',ladder_sum,
      show 2*(x/2)=x by ring,show x-floorScale n (x/2)+x=2*x-floorScale n (x/2) by ring]
theorem axial_full {p:ℝ} (pp:0<p) (xs:List ℝ) :
    axial p (fun _=>1) xs=xs.sum^p := by
  induction xs with
  | nil=>simp [axial,Real.zero_rpow pp.ne']
  | cons x xs ih => simp only [axial,List.sum_cons,one_mul,ih,sub_add_cancel];rw [add_comm]
end GS.Levels
