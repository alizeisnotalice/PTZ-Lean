import GridSqrt.BinomialTail
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! Actual binomial local limit via the exact Mathlib Stirling
normalization. This is used pointwise on the real continuum after
embedding finite scale sums as step integrals. Draft. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open MeasureTheory Real Set Filter Finset
open scoped ENNReal BigOperators Topology

theorem stirling_positive {N : ℕ} (hN : 0<N) : 0<Stirling.stirlingSeq N := by
  unfold Stirling.stirlingSeq
  positivity

theorem binWeight_stirling_exact {n j : ℕ} (hj : 0<j) (hjn : j<n) :
    √(n:ℝ)*binWeight n (pAt n j) j =
      Stirling.stirlingSeq n /
      (Stirling.stirlingSeq j*Stirling.stirlingSeq (n-j)*
        √(2*pAt n j*(1-pAt n j))) := by
  let k := n-j
  let p := pAt n j
  let e := Real.exp 1
  have hk : 0<k := by unfold k;omega
  have hn : 0<n := by omega
  have hnk : j+k=n := by unfold k;omega
  have hjr : (0:ℝ)<j := by exact_mod_cast hj
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hnr : (0:ℝ)<n := by exact_mod_cast hn
  have hnkr : (j:ℝ)+(k:ℝ)=n := by exact_mod_cast hnk
  have he : 0<e := Real.exp_pos _
  have hp : 0<p := div_pos hjr hnr
  have hp1 : 0<1-p := sub_pos.mpr ((div_lt_one hnr).mpr (by exact_mod_cast hjn))
  have hpc : 1-p=(k:ℝ)/(n:ℝ) := by
    unfold p pAt
    field_simp [hnr.ne'] <;> linarith
  have hpow : ((n:ℝ)/e)^n*p^j*(1-p)^k =
      ((j:ℝ)/e)^j*((k:ℝ)/e)^k := by
    have hbase : ((n:ℝ)/e)^n=((n:ℝ)/e)^j*((n:ℝ)/e)^k := by
      rw [←pow_add,hnk]
    have h₁ : ((n:ℝ)/e)*((j:ℝ)/(n:ℝ))=(j:ℝ)/e := by
      field_simp [hnr.ne',he.ne']
    have h₂ : ((n:ℝ)/e)*((k:ℝ)/(n:ℝ))=(k:ℝ)/e := by
      field_simp [hnr.ne',he.ne']
    calc
      _ = (((n:ℝ)/e)^j*p^j)*(((n:ℝ)/e)^k*(1-p)^k) := by
        rw [hbase]; ring
      _ = (((n:ℝ)/e)*p)^j*(((n:ℝ)/e)*(1-p))^k := by
        simp only [mul_pow]
      _ = _ := by
        rw [hpc]
        change (((n:ℝ)/e)*((j:ℝ)/(n:ℝ)))^j*
          (((n:ℝ)/e)*((k:ℝ)/(n:ℝ)))^k=_
        rw [h₁,h₂]
  have hsqrt : √(n:ℝ)*√(2*(n:ℝ))*√(2*p*(1-p)) =
      √(2*(j:ℝ))*√(2*(k:ℝ)) := by
    rw [←Real.sqrt_mul hnr.le,←Real.sqrt_mul (by positivity : 0≤(n:ℝ)*(2*(n:ℝ))),
      ←Real.sqrt_mul (by positivity : 0≤2*(j:ℝ))]
    congr 1
    rw [hpc]
    unfold p pAt
    field_simp [hnr.ne'] <;> ring
  have hfac : (n.choose j:ℝ)*(j.factorial:ℝ)*(k.factorial:ℝ)=n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn.le
  have hSj := stirling_positive hj
  have hSk := stirling_positive hk
  change √(n:ℝ)*binWeight n p j=
    Stirling.stirlingSeq n/(Stirling.stirlingSeq j*Stirling.stirlingSeq k*√(2*p*(1-p)))
  apply (eq_div_iff (by positivity : Stirling.stirlingSeq j*Stirling.stirlingSeq k*
    √(2*p*(1-p))≠0)).mpr
  unfold binWeight
  change √(n:ℝ)*((n.choose j:ℝ)*p^j*(1-p)^k)*
    (Stirling.stirlingSeq j*Stirling.stirlingSeq k*√(2*p*(1-p)))=
    Stirling.stirlingSeq n
  unfold Stirling.stirlingSeq
  -- Multiply through the actual positive Stirling denominators and
  -- use the factorial identity plus exact power/square-root algebra.
  have hdj : 0<√(2*(j:ℝ))*((j:ℝ)/e)^j := by positivity
  have hdk : 0<√(2*(k:ℝ))*((k:ℝ)/e)^k := by positivity
  have hdn : 0<√(2*(n:ℝ))*((n:ℝ)/e)^n := by positivity
  change _ * ((j.factorial:ℝ)/(√(2*(j:ℝ))*((j:ℝ)/e)^j)*
    ((k.factorial:ℝ)/(√(2*(k:ℝ))*((k:ℝ)/e)^k))*√(2*p*(1-p))) =
    (n.factorial:ℝ)/(√(2*(n:ℝ))*((n:ℝ)/e)^n)
  field_simp [hdj.ne',hdk.ne',hdn.ne']
  calc
    _ = ((n.choose j:ℝ)*(j.factorial:ℝ)*(k.factorial:ℝ))*
        (√(n:ℝ)*√(2*(n:ℝ))*√(2*p*(1-p)))*
        (((n:ℝ)/e)^n*p^j*(1-p)^k) := by ring
    _ = _ := by rw [hfac,hsqrt,hpow];ring

def scaleIndex (p : ℝ) (n : ℕ) : ℕ := ⌊p*(n:ℝ)⌋₊

theorem scaleIndex_ratio_tendsto {p : ℝ} (hp : 0≤p) :
    Tendsto (fun n=>pAt n (scaleIndex p n)) atTop (𝓝 p) :=
  (tendsto_nat_floor_mul_div_atTop hp).comp tendsto_natCast_atTop_atTop

theorem scaleIndex_tendsto {p : ℝ} (hp : 0<p) :
    Tendsto (scaleIndex p) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hp tendsto_natCast_atTop_atTop)

theorem scaleIndex_le {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (n : ℕ) :
    scaleIndex p n≤n := by
  have hfloor : (scaleIndex p n:ℝ)≤p*(n:ℝ) :=
    Nat.floor_le (mul_nonneg hp (by positivity))
  have h : p*(n:ℝ)≤(n:ℝ) := mul_le_of_le_one_left (by positivity) hp1
  exact_mod_cast hfloor.trans h

theorem scaleIndex_compl_tendsto {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    Tendsto (fun n=>n-scaleIndex p n) atTop atTop := by
  have hlow (n : ℕ) : scaleIndex (1-p) n≤n-scaleIndex p n := by
    have hle := scaleIndex_le hp.le hp1.le n
    -- Both floor inequalities come from the actual real product.
    have h₁ : (scaleIndex p n:ℝ)≤p*(n:ℝ) :=
      Nat.floor_le (mul_nonneg hp.le (by positivity))
    have h₂ : (scaleIndex (1-p) n:ℝ)≤(1-p)*(n:ℝ) :=
      Nat.floor_le (mul_nonneg (sub_nonneg.mpr hp1.le) (by positivity))
    have hcast : (scaleIndex (1-p) n:ℝ)≤((n-scaleIndex p n:ℕ):ℝ) := by
      rw [Nat.cast_sub hle]
      linarith
    exact_mod_cast hcast
  exact tendsto_atTop_mono hlow (scaleIndex_tendsto (sub_pos.mpr hp1))

/-- Pointwise local limit at every p in the genuine open interval (0,1).
No uniform asymptotic is assumed. -/
theorem binWeight_local_limit {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    Tendsto (fun n : ℕ=>√(n:ℝ)*binWeight n (pAt n (scaleIndex p n)) (scaleIndex p n))
      atTop (𝓝 ((√(2*π*p*(1-p)))⁻¹)) := by
  have hj := scaleIndex_tendsto hp
  have hk := scaleIndex_compl_tendsto hp hp1
  have hpT := scaleIndex_ratio_tendsto hp.le
  have hT1 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hj
  have hT2 := Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk
  have hT3 : Tendsto (fun n=>√(2*pAt n (scaleIndex p n)*(1-pAt n (scaleIndex p n))))
      atTop (𝓝 (√(2*p*(1-p)))) :=
    (((hpT.const_mul (2:ℝ)).mul (tendsto_const_nhds.sub hpT))).sqrt
  have hpos : 0<√π*√π*√(2*p*(1-p)) := by positivity [Real.pi_pos]
  have hT := Stirling.tendsto_stirlingSeq_sqrt_pi.div ((hT1.mul hT2).mul hT3) hpos.ne'
  have he : √π/(√π*√π*√(2*p*(1-p)))=(√(2*π*p*(1-p)))⁻¹ := by
    have hπ : 0<√π := by positivity [Real.pi_pos]
    have hA : 0<√(2*p*(1-p)) := by positivity
    rw [show 2*π*p*(1-p)=π*(2*p*(1-p)) by ring,Real.sqrt_mul Real.pi_pos.le]
    field_simp [hπ.ne',hA.ne'] <;> ring
  rw [he] at hT
  apply hT.congr'
  filter_upwards [hj.eventually (eventually_gt_atTop 0),hk.eventually (eventually_gt_atTop 0)]
    with n hj' hk'
  exact (binWeight_stirling_exact hj' (Nat.sub_pos_iff_lt.mp hk')).symm

end GridSqrt
