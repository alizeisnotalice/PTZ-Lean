import R248.ActualCubeLaw

/-! True one-coordinate Gaussian dilation estimates for the short-time
exterior tail. Dilation is applied only to at most two coordinates, never
to all d coordinates (which would introduce an exponential loss). -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000

theorem heat1_four_ratio {t:ℝ} (ht:0<t) (x y:ℝ):
    R245.heat1 t x y=2*Real.exp (-3*(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
  have hS:Real.sqrt (4*Real.pi*(4*t))=2*Real.sqrt (4*Real.pi*t):=by
    rw [show 4*Real.pi*(4*t)=4*(4*Real.pi*t) by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have hp:0<4*Real.pi*t:=by positivity
  unfold R245.heat1
  rw [hS]
  have he:Real.exp (-(y-x)^2/(4*t))=Real.exp (-3*(y-x)^2/(16*t))*Real.exp (-(y-x)^2/(4*(4*t))):=by
    rw [←Real.exp_add]
    congr 1
    field_simp [ht.ne'];ring
  rw [he]
  field_simp [(Real.sqrt_pos.2 hp).ne'];ring

theorem heat1_four_bound {t:ℝ} (ht:0<t) (x y:ℝ):
    R245.heat1 t x y≤2*Real.exp (-(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
  rw [heat1_four_ratio ht x y]
  have H:Real.exp (-3*(y-x)^2/(16*t))≤Real.exp (-(y-x)^2/(16*t)):=by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (y-x)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) (R245.heat1_nonneg _ _ _)

theorem heat1_deriv_four_bound {t:ℝ} (ht:0<t) (x y:ℝ):
    |(y-x)/(2*t)| *R245.heat1 t x y≤
      (2/Real.sqrt t)*Real.exp (-(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
  let u:=|y-x|/Real.sqrt t
  have hu:0≤u:=by dsimp [u];positivity
  have hsq:u^2=(y-x)^2/t:=by
    dsimp [u];rw [div_pow,sq_abs,Real.sq_sqrt ht.le]
  have h1:u/2≤1+u^2/8:=by nlinarith [sq_nonneg (u-2)]
  have h2:u/2≤Real.exp (u^2/8):=h1.trans (by simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp (u^2/8))
  -- Avoid dividing by small Gaussian factors: multiply the elementary
  -- exponential inequality by its exact reciprocal.
  have h3:u*Real.exp (-u^2/8)≤2:=by
    have H:=mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-u^2/8)).le
    rw [←Real.exp_add,show u^2/8+(-u^2/8)=0 by ring,Real.exp_zero] at H
    linarith
  rw [abs_div,abs_of_pos (show 0<2*t by positivity),heat1_four_ratio ht x y]
  have H:|(y-x)|/(2*t)*(2*Real.exp (-3*(y-x)^2/(16*t))*R245.heat1 (4*t) x y)=
      (1/Real.sqrt t)*(u*Real.exp (-u^2/8))*Real.exp (-(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by
    rw [hsq]
    have he:Real.exp (-(y-x)^2/t/8)*Real.exp (-(y-x)^2/(16*t))=Real.exp (-3*(y-x)^2/(16*t)):=by
      rw [←Real.exp_add]
      congr 1
      field_simp [ht.ne'];ring
    -- Reassociate the two exponential factors explicitly.
    calc
      _=(|y-x|/t)*Real.exp (-3*(y-x)^2/(16*t))*R245.heat1 (4*t) x y:=by ring
      _=(|y-x|/t)*(Real.exp (-(y-x)^2/t/8)*Real.exp (-(y-x)^2/(16*t)))*R245.heat1 (4*t) x y:=by rw [he]
      _=_:=by
        dsimp [u]
        field_simp [(Real.sqrt_pos.2 ht).ne',ht.ne']
        ring_nf <;> simp
  rw [H]
  have hB:(1/Real.sqrt t)*(u*Real.exp (-u^2/8))≤2/Real.sqrt t:=
    (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le) (R245.heat1_nonneg _ _ _)

def heatTwoWidened {d:ℕ} (t:ℝ) (i j:Fin d) (x y:R245.HeatSpace d):ℝ:=
    ∏ k:Fin d,R245.heat1 (if k=i ∨ k=j then 4*t else t) (x k) (y k)

theorem heatTwoWidened_integrable {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d) (y:R245.HeatSpace d):
    Integrable (fun x=>heatTwoWidened t i j x y):=by
  unfold heatTwoWidened
  have H:∀ k:Fin d,Integrable (fun x=>R245.heat1 (if k=i ∨ k=j then 4*t else t) x (y k)):=by
    intro k
    have hP:0<(if k=i ∨ k=j then 4*t else t):=by split <;> positivity
    have H:(fun x:ℝ=>R245.heat1 (if k=i ∨ k=j then 4*t else t) x (y k))=R245.heat1 (if k=i ∨ k=j then 4*t else t) (y k):=funext fun x=>R245.heat1_symm _ _ _
    rw [H];exact R245.heat1_integrable _ _ hP
  simpa [volume_pi] using (Integrable.fin_nat_prod H)

theorem heatTwoWidened_mass {d:ℕ} {t:ℝ} (ht:0<t) (i j:Fin d) (y:R245.HeatSpace d):
    ∫ x,heatTwoWidened t i j x y=1:=by
  unfold heatTwoWidened
  have H:∀ (k:Fin d) (x:ℝ),R245.heat1 (if k=i ∨ k=j then 4*t else t) x (y k)=
    R245.heat1 (if k=i ∨ k=j then 4*t else t) (y k) x:=fun k x=>R245.heat1_symm _ _ _
  simp_rw [H]
  rw [integral_fintype_prod_volume_eq_prod]
  apply Finset.prod_eq_one
  intro k _
  have hp:0<(if k=i ∨ k=j then 4*t else t):=by split <;> positivity
  exact R245.heat1_mass _ (y k) hp

theorem heatTwoWidened_nonneg {d:ℕ} (t:ℝ) (i j:Fin d) (x y:R245.HeatSpace d):0≤heatTwoWidened t i j x y:=by
  unfold heatTwoWidened
  exact Finset.prod_nonneg fun k _=>R245.heat1_nonneg _ _ _

theorem heatDK_tail_bound {d:ℕ} {t r:ℝ} (ht:0<t) (hr:0≤r) (i j:Fin d)
    (x y:R245.HeatSpace d) (hx:r≤|x i-y i|):
    |R245.heatDK t j x y|≤(4/Real.sqrt t)*Real.exp (-r^2/(16*t))*heatTwoWidened t i j x y:=by
  -- Separate the real derivative coordinate from the other normalized
  -- factors, then apply the one-dimensional estimates.
  let e:=Real.exp (-r^2/(16*t))
  have he:Real.exp (-(y i-x i)^2/(16*t))≤e:=by
    unfold e
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H:=pow_le_pow_left₀ hr hx 2
    rw [sq_abs] at H
    nlinarith
  have hj:=heat1_deriv_four_bound ht (x j) (y j)
  have hE:Real.exp (-(y j-x j)^2/(16*t))≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  unfold R245.heatDK
  rw [abs_mul,abs_of_nonneg (R245.heatKernel_nonneg _ _ _)]
  unfold R245.heatKernel heatTwoWidened
  rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j),←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [or_true,if_true]
  by_cases hij:i=j
  · subst i
    have hEq:(∏ k∈Finset.univ.erase j,R245.heat1 (if k=j ∨ k=j then 4*t else t) (x k) (y k))=
        ∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k):=by
      apply Finset.prod_congr rfl
      intro k hk
      simp [Finset.ne_of_mem_erase hk]
    rw [hEq]
    have hP:0≤∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k):=Finset.prod_nonneg fun k _=>R245.heat1_nonneg _ _ _
    have H:=mul_le_mul_of_nonneg_right (hj.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) (R245.heat1_nonneg _ _ _))) hP
    calc
      _≤((2/Real.sqrt t)*e*R245.heat1 (4*t) (x j) (y j))*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k)):=by
        convert H using 1 <;> ring
      _≤_:=by
        have h:0≤e*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k))*R245.heat1 (4*t) (x j) (y j):=mul_nonneg (mul_nonneg (Real.exp_pos _).le hP) (R245.heat1_nonneg _ _ _)
        calc
          _=(2/Real.sqrt t)*(e*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k))*R245.heat1 (4*t) (x j) (y j)):=by ring
          _≤(4/Real.sqrt t)*(e*(∏ k∈Finset.univ.erase j,R245.heat1 t (x k) (y k))*R245.heat1 (4*t) (x j) (y j)):=by
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)) h
          _=_:=by ring
  · have hi: i∈Finset.univ.erase j:=Finset.mem_erase.mpr ⟨hij,Finset.mem_univ i⟩
    rw [←Finset.prod_erase_mul _ _ hi,←Finset.prod_erase_mul _ _ hi]
    simp only [true_or,if_true]
    have hEq:(∏ k∈(Finset.univ.erase j).erase i,R245.heat1 (if k=i ∨ k=j then 4*t else t) (x k) (y k))=
        ∏ k∈(Finset.univ.erase j).erase i,R245.heat1 t (x k) (y k):=by
      apply Finset.prod_congr rfl
      intro k hk
      simp [Finset.ne_of_mem_erase hk,Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)]
    rw [hEq]
    have hP:0≤∏ k∈(Finset.univ.erase j).erase i,R245.heat1 t (x k) (y k):=Finset.prod_nonneg fun k _=>R245.heat1_nonneg _ _ _
    have hI: R245.heat1 t (x i) (y i)≤2*e*R245.heat1 (4*t) (x i) (y i):=
      (heat1_four_bound ht _ _).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) (R245.heat1_nonneg _ _ _))
    have hJ:|( (y j-x j)/(2*t))| *R245.heat1 t (x j) (y j)≤(2/Real.sqrt t)*R245.heat1 (4*t) (x j) (y j):=
      hj.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (R245.heat1_nonneg _ _ _) hE) (by positivity))
    have H:=mul_le_mul hI hJ (mul_nonneg (abs_nonneg _) (R245.heat1_nonneg _ _ _))
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (Real.exp_pos _).le) (R245.heat1_nonneg _ _ _))
    have H':=mul_le_mul_of_nonneg_left H hP
    convert H' using 1 <;> ring

end
end R248.Actual
