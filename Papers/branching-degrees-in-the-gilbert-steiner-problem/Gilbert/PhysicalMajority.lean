import Gilbert.ScaledReceiver
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
def count {k:ℕ}(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ) : ℝ := (mask (row I r)).1.card
def rowNorm {k q:ℕ}(E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ) : ℝ := ‖∑ j∈row I r,anti (E r) j‖
theorem count_bound {k:ℕ}(k0:0<k)(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ) :
    count I r ≤ (2*k)*min (occupancy I r) (1-occupancy I r) := by
  let K:=2*(k:ℝ)
  have kp:0<K := by dsimp only [K]; positivity
  have C:=mask_card (row I r)
  have CC: Fintype.card (Fin k×Bool)=2*k := by simp [mul_comm]
  have c: ((mask (row I r)).1.card:ℝ) ≤ min ((row I r).card:ℝ) (((row I r)ᶜ).card:ℝ) := by exact_mod_cast C
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ _),CC,Nat.cast_mul,Nat.cast_ofNat,row_card_eq k0] at c
  change count I r ≤ K*min _ _
  rw [mul_min_of_nonneg _ _ kp.le]
  simpa only [count,mul_sub,mul_one] using c

theorem rowNorm_count {k q:ℕ}(E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool)))(r:ℝ)
    (u:∀ j,‖E r j‖=1) : rowNorm E I r≤count I r := by
  unfold rowNorm count; rw [mask_sum]; exact word_norm_le_card _ u _

theorem scale_in_unit {k:ℕ} {p l r:ℝ} (pp:0<p) (p1:p<1) (k0:0<k) (rp:0<r) (lr:l≤r) :
    scale (k:=k) p l r∈Set.Icc (0:ℝ) 1 := by
  unfold scale
  exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (coeff p l r*(2*(k:ℝ))^(p-1))])⟩

theorem transverse_split {q:ℕ} {p x:ℝ} (xp:0<x) (n:ℕ)(V:ℝ→Space q)(c s:ℝ→ℝ)(s₀:ℝ)
    (scaleOK:∀ r∈ladder n x,c r∈Set.Icc (0:ℝ) 1)
    (small:∀ r∈ladder n x,‖V r‖≤s r) :
    ‖∑ r∈(ladder n x).toFinset,(r^p*c r) • V r‖ ≤
    ((ladder n x).map (fun r=>r^p*(if s r<s₀ then s r else 0))).sum+
    ((ladder n x).map (fun r=>r^p*(if s₀≤s r then ‖V r‖ else 0))).sum := by
  classical
  simp only [map_sum_finset _ (ladder_nodup n xp),←Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum _)
  intro r hr
  have mem:=List.mem_toFinset.mp hr
  have rp:=Real.rpow_nonneg (positive_levels _ (ladder_admissible _ _ xp).1 _ mem).le p
  have c01:=scaleOK r mem
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg rp c01.1)]
  have c1:=mul_le_mul_of_nonneg_right c01.2 (norm_nonneg (V r))
  rw [one_mul] at c1
  rw [mul_assoc]
  by_cases h:s r<s₀
  · rw [if_pos h,if_neg (not_le.mpr h),mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (c1.trans (small _ mem)) rp
  · rw [if_neg h,if_pos (le_of_not_gt h),mul_zero,zero_add]
    exact mul_le_mul_of_nonneg_left c1 rp

/-- For the actual finite signed network geometry, the majority case of every
subset test follows from a frame estimate and the explicit dimension budget. -/
theorem physical_majority {k q n:ℕ} {p x s₀ η:ℝ} (hp:1/2<p) (p1:p<1) (k0:0<k) (xp:0<x)
    (sp:0<s₀) (η0:0≤η) (E:ℝ→Fin k→Space q) (unit:∀ r∈ladder n x,∀ i,‖E r i‖=1)
    (I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x)
    (recv:Receiver p x (2*k) q 4 η s₀ n)
    (wbound:∀ r∈ladder n x, s₀≤count I r → rowNorm E I r≤4*(Real.sqrt (count I r)+count I r*Real.sqrt (1+Real.log ((2*k)/count I r))/Real.sqrt q))
    (choice:4*η^2≤p*δ p/(2*(1+δ p)))
    (size:4*(s₀*x^p/(1-(1/2:ℝ)^p))*(2*k)≤((2*(k:ℝ))^p)^2*(selected (occupancy I) (ladder n x))^p*δ p) :
    ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖ ≤ (∑ i∈I,i.1)^p := by
  classical
  let K:=2*(k:ℝ)
  let φ:=occupancy I
  let ψ:=fun r=>min (φ r) (1-φ r)
  let xs:=ladder n x
  let s:=count I
  let Z:=rowNorm E I
  have pp:0<p:=by linarith
  have Kp:0<K:=by dsimp only [K];positivity
  have fr r (_:r∈xs):φ r∈Set.Icc (0:ℝ) 1:=occupancy_range k0 _ _
  have ψ0 r (hr:r∈xs):0≤ψ r:=le_min (fr _ hr).1 (sub_nonneg.mpr (fr _ hr).2)
  have Y0:0≤K*selected ψ xs := mul_nonneg Kp.le ((selected_bounds ψ xs (ladder_admissible n x xp).1 (fun r hr=>⟨ψ0 _ hr,(min_le_left _ _).trans (fr _ hr).2⟩)).1)
  have loc (r:ℝ)(hr:r∈xs):r*s r≤K*selected ψ xs := by
    have t:=mul_le_mul_of_nonneg_left (count_bound k0 I r) (positive_levels _ (ladder_admissible n x xp).1 _ hr).le
    have j:=mul_le_mul_of_nonneg_left (individual_budget xp ψ ψ0 hr) Kp.le
    dsimp only [K,s,ψ,φ] at *;linarith only [t,j]
  have high:=receive_mask pp xp Kp Y0 recv (fun r=>s₀≤s r) s Z
    (fun r hr _ => ⟨Nat.cast_nonneg _,(count_bound k0 I r).trans (by
      apply le_trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (fr r hr).2) Kp.le);rw [mul_one])⟩)
    (fun _ _ h=>h) (fun r hr _=>loc r hr) wbound
  let Y:=(xs.map (fun r=>r^p*(if s₀≤s r then Z r else 0))).sum
  have y0:0≤Y := List.sum_nonneg fun y hy=>by
    obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy;apply mul_nonneg (Real.rpow_nonneg (positive_levels _ (ladder_admissible n x xp).1 _ hr).le _)
    split_ifs;exact norm_nonneg _;rfl
  have major:=majority_levels hp p1 xp Kp sp η0 y0 n φ s fr (fun r _=>Nat.cast_nonneg _) (fun r _=>count_bound k0 I r) choice size high
  have tri:=transverse_split (p:=p) xp n (fun r=>∑ j∈row I r,anti (E r) j) (scale (k:=k) p (floorScale n x)) s s₀
    (fun r hr=>scale_in_unit pp p1 k0 (positive_levels _ (ladder_admissible n x xp).1 _ hr) (ladder_range xp hr).1)
    (fun r hr=>rowNorm_count _ _ _ (unit r hr))
  have triSq:=mul_self_le_mul_self (norm_nonneg _) tri
  rw [←sq,←sq] at triSq
  have T:=triSq.trans major
  have comp:=actual_components k0 xp pp E I inside
  rw [comp, row_mass k0 xp I inside,Real.mul_rpow Kp.le (selected_bounds φ xs (ladder_admissible n x xp).1 fr).1]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.rpow_nonneg Kp.le p) (Real.rpow_nonneg (selected_bounds φ xs (ladder_admissible n x xp).1 fr).1 p))).mp
  rw [cat_norm,mul_pow,mul_pow]; dsimp only at T
  have F0:0≤selected φ xs := (selected_bounds φ xs (ladder_admissible n x xp).1 fr).1
  have e:(selected φ xs)^(2*p)=((selected φ xs)^p)^2 := by rw [mul_comm (2:ℝ),Real.rpow_mul F0,Real.rpow_two]
  rw [e] at T
  linarith only [T]
end GS.Multiscale
