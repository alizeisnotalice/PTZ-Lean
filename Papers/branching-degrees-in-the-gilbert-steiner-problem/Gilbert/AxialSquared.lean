import Gilbert.Levels
noncomputable section
open scoped BigOperators
namespace GS.Levels
theorem positive_levels (xs : List ℝ) (h : Admissible xs) : ∀ x∈xs,0<x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro x hx; rcases List.mem_cons.mp hx with rfl|hx; exact h.1; exact ih h.2.2 x hx

theorem axial_add (p : ℝ) (φ χ : ℝ→ℝ) (xs : List ℝ) :
    axial p (fun x => φ x+χ x) xs= axial p φ xs+axial p χ xs := by
  induction xs with
  | nil => simp [axial]
  | cons x xs ih => simp only [axial,ih]; ring

theorem selected_add (φ χ : ℝ→ℝ) (xs : List ℝ) :
    selected (fun x => φ x+χ x) xs= selected φ xs+selected χ xs := by
  induction xs with
  | nil => simp [selected]
  | cons x xs ih =>
    change x*(φ x+χ x)+selected (fun x => φ x+χ x) xs=(x*φ x+selected φ xs)+(x*χ x+selected χ xs)
    rw [ih]; ring

theorem sum_nonnegative (xs : List ℝ) (h : Admissible xs) : 0≤xs.sum :=
  List.sum_nonneg (fun x hx => (positive_levels xs h _ hx).le)

theorem axial_nonneg {p:ℝ} (hp : 0≤p) (φ : ℝ→ℝ) (xs : List ℝ) (h : Admissible xs)
    (fr : ∀ x∈xs,0≤φ x) : 0≤axial p φ xs := by
  induction xs with
  | nil => simp [axial]
  | cons x xs ih =>
    have T := sum_nonnegative xs h.2.2
    exact add_nonneg (mul_nonneg (fr _ List.mem_cons_self)
      (sub_nonneg.mpr (Real.rpow_le_rpow T (by linarith [h.1] : xs.sum≤xs.sum+x) hp)))
      (ih h.2.2 (fun r hr => fr _ (List.mem_cons_of_mem _ hr)))

theorem budget (p : ℝ) (hp : 0<p) (hp' : p≤1) (φ : ℝ→ℝ) (w : ℝ) (xs : List ℝ) (h : Admissible xs)
    (fr : ∀ x∈xs,0≤φ x) (cap : ∀ x ∈ xs, φ x * x^p ≤ w*(x*φ x)) :
    axial p φ xs ≤ w*selected φ xs := by
  induction xs with
  | nil => simp [axial,selected]
  | cons x xs ih =>
    have rem := ih h.2.2 (fun r hr => fr _ (List.mem_cons_of_mem _ hr)) (fun r hr => cap _ (List.mem_cons_of_mem _ hr))
    have lim := diminishing_increment hp hp' (A:=0) le_rfl (sum_nonnegative xs h.2.2) h.1.le
    simp only [zero_add,Real.zero_rpow hp.ne',sub_zero] at lim
    change φ x*((xs.sum+x)^p-xs.sum^p)+_ ≤ w*(x*φ x+_)
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left lim (fr _ List.mem_cons_self)).trans (cap _ List.mem_cons_self)) rem

theorem sum_cmp (xs : List ℝ) (f g : ℝ → ℝ) (h : ∀ x ∈ xs, f x≤g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => exact add_le_add (h _ List.mem_cons_self) (ih fun y hy => h _ (List.mem_cons_of_mem _ hy))

theorem sum_scal (c : ℝ) (xs : List ℝ) (f : ℝ → ℝ) :
    (xs.map (fun x => c*f x)).sum = c*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem tangent_drop {p F Y : ℝ} (hp : 0<p) (hp' : p≤1) (FP : 0<F) (YF : Y≤F) :
    p*F^(p-1)*Y ≤ F^p-(F-Y)^p := by
  have hx : 0≤1+(-Y/F) := by
    have := (div_le_one FP).mpr YF
    rw [neg_div]; linarith
  have b := rpow_one_add_le_one_add_mul_self (s:=-Y/F) (by linarith) hp.le hp'
  have hpow : (F-Y)^p=F^p*(1+(-Y/F))^p := by
    rw [←Real.mul_rpow FP.le hx]; congr 1; field_simp; ring
  rw [hpow,Real.rpow_sub_one FP.ne']
  have bm := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg FP.le p)
  linarith only [bm,show F^p*(1+p*(-Y/F))=F^p-p*(F^p/F)*Y by ring]

def δ (p:ℝ) := p*(1-p)*(2:ℝ)^(p-2)/4

/-- A two-budget proof of the squared axial gap: classify levels by their
cost per unit mass rather than assuming a hard upper bound on all masses. -/
theorem second_gap {p : ℝ} (hp : 1/2<p) (hp' : p<1) (φ : ℝ→ℝ)
    (xs : List ℝ) (h : Admissible xs) (fr : ∀ x∈xs,φ x∈Set.Icc (0:ℝ) 1) :
    let M := selected (fun x => min (φ x) (1-φ x)) xs
    (p*δ p/(2*(1+δ p)))*M^(2*p) ≤ (selected φ xs)^(2*p)-(axial p φ xs)^2 := by
  classical
  let F := selected φ xs
  let P := axial p φ xs
  let D := F^p-P
  let μ := fun x => min (φ x) (1-φ x)
  let M := selected μ xs
  let Δ := δ p
  have p0 : 0<p := by linarith
  have a0 : 0<1-p := by linarith
  have DP : 0<Δ := by dsimp only [Δ,δ]; positivity
  have hpows (t : ℝ) (ht : 0≤t) : t^(2*p)=(t^p)^2 := by
    rw [mul_comm (2:ℝ) p,Real.rpow_mul ht,Real.rpow_two]
  have m0 (x : ℝ) (hx : x∈xs) : 0≤μ x := le_min (fr _ hx).1 (by linarith [(fr _ hx).2])
  have mφ (x : ℝ) : μ x≤φ x := min_le_left _ _
  have MF : M≤F := sum_cmp xs _ _ (fun x hx => mul_le_mul_of_nonneg_left (mφ x) (positive_levels xs h x hx).le)
  have MP : 0≤M := (selected_bounds μ xs h (fun x hx => ⟨m0 x hx,(mφ x).trans (fr x hx).2⟩)).1
  have FP : 0≤F := (selected_bounds φ xs h fr).1
  have PP : 0≤P := axial_nonneg p0.le φ xs h (fun x hx => (fr x hx).1)
  have defect0 : 0≤defect p φ xs := List.sum_nonneg (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (positive_levels xs h x hx).le p) (m0 x hx))
  have gap := first_gap p p0 hp' φ xs h fr
  change P+Δ*defect p φ xs ≤ F^p at gap
  have Dpos : 0≤D := by dsimp only [D]; linarith [mul_nonneg DP.le defect0]
  change p*Δ/(2*(1+Δ))*M^(2*p) ≤ F^(2*p)-P^2
  by_cases F0 : F=0
  · have M0 : M=0 := by linarith
    have P0 : P=0 := by dsimp only [D] at Dpos; rw [F0,Real.zero_rpow p0.ne'] at Dpos; linarith
    simp [F0,M0,P0,Real.zero_rpow (show 2*p≠0 by positivity)]
  have fp := lt_of_le_of_ne FP (Ne.symm F0)
  let w := (p/2)*F^(p-1)
  have wp : 0<w := mul_pos (by linarith) (Real.rpow_pos_of_pos fp _)
  let big := fun x : ℝ => x^p ≤ w*x
  let A := fun x => if big x then φ x else 0
  let B := fun x => if big x then 0 else φ x
  have split : φ=fun x => A x+B x := by funext x; by_cases H : big x <;> simp [A,B,H]
  have frB (x : ℝ) (hx : x∈xs) : B x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases H : big x
    · simp [B,H]
    · simpa [B,H] using fr x hx
  have frA (x : ℝ) (hx : x∈xs) : A x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases H : big x
    · simpa [A,H] using fr x hx
    · simp [A,H]
  let Y := selected A xs
  have Fsplit : F=Y+selected B xs := by calc
    F=selected (fun x => A x+B x) xs := congrArg (fun g => selected g xs) split
    _=_ := selected_add .. 
  have YF : Y≤F := by linarith [(selected_bounds B xs h frB).1]
  have Abound : axial p A xs ≤ w*Y := by
    apply budget p p0 hp'.le A w xs h (fun x hx => (frA x hx).1)
    intro x hx; by_cases H : big x
    · change x^p≤w*x at H
      dsimp only [A]; rw [if_pos H]
      nlinarith only [mul_le_mul_of_nonneg_right H (fr x hx).1]
    · simp [A,H]
  have Bb := first_gap p p0 hp' B xs h frB
  have Bdef : 0≤defect p B xs := List.sum_nonneg (fun y hy => by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (Real.rpow_nonneg (positive_levels xs h _ hx).le p)
      (le_min (frB x hx).1 (by linarith [(frB x hx).2])))
  have Bbound : axial p B xs ≤ (F-Y)^p := by
    rw [show F-Y=selected B xs by linarith]
    exact (le_add_of_nonneg_right (mul_nonneg DP.le Bdef)).trans Bb
  have Psplit : P=axial p A xs+axial p B xs := calc
    P=axial p (fun x => A x+B x) xs := congrArg (fun g => axial p g xs) split
    _=_ := axial_add ..
  have large : w*Y ≤ D := by
    have T := tangent_drop p0 hp'.le fp YF
    dsimp only [D,w] at *; nlinarith only [T,Psplit,Abound,Bbound]
  have a (x : ℝ) (hx : x∈xs) : w*(x*μ x) ≤ w*(x*A x)+x^p*μ x := by
    by_cases H : big x
    · rw [show A x=φ x by simp [A,H]]
      have L := mul_le_mul_of_nonneg_left (mφ x) (mul_nonneg wp.le (positive_levels xs h x hx).le)
      nlinarith only [L,mul_nonneg (Real.rpow_nonneg (positive_levels xs h x hx).le p) (m0 x hx)]
    · rw [show A x=0 by simp [A,H],mul_zero,mul_zero,zero_add]
      change ¬ x^p ≤ w*x at H
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_lt (not_le.mp H)) (m0 x hx)]
  have b := sum_cmp xs _ _ a
  rw [sum_scal] at b
  have Bsum : (xs.map (fun x => w*(x*A x)+x^p*μ x)).sum = w*Y+defect p φ xs := by
    rw [List.sum_map_add,sum_scal]
    rfl
  rw [Bsum] at b
  change w*M ≤ w*Y+defect p φ xs at b
  have all : Δ*(w*M)≤(1+Δ)*D := by
    have c := mul_le_mul_of_nonneg_left b DP.le
    have l := mul_le_mul_of_nonneg_left large DP.le
    dsimp only [D] at *; nlinarith only [c,l,gap]
  have power : M^(2*p) ≤ M*F^(2*p-1) := by
    calc M^(2*p)=M^(2*p-1)*M := (congrArg (fun r : ℝ => M^r) (show 2*p=(2*p-1)+1 by ring)).trans
            (Real.rpow_add_one' MP (by linarith : 2*p-1+1≠0))
         _ ≤ _ := ?_
    calc M^(2*p-1)*M ≤ F^(2*p-1)*M := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow MP MF (by linarith)) MP
         _ = _ := mul_comm _ _
  have eps : F^(2*p-1)=F^p*F^(p-1) := by rw [←Real.rpow_add fp]; congr 1; ring
  rw [eps] at power
  have weighted := mul_le_mul_of_nonneg_left power (mul_nonneg p0.le DP.le)
  have paid := mul_le_mul_of_nonneg_left all (show 0≤2*F^p by positivity)
  have rhs : F^p*D ≤ F^(2*p)-P^2 := by
    rw [hpows F FP]; dsimp only [D] at *; nlinarith only [mul_nonneg PP Dpos]
  have divp : 0<2*(1+Δ) := by positivity
  rw [div_mul_eq_mul_div,div_le_iff₀ divp]
  have R := mul_le_mul_of_nonneg_right rhs divp.le
  dsimp only [w] at paid
  apply weighted.trans
  apply le_trans _ R
  convert paid using 1 <;> ring
end GS.Levels
