import R245.ActualRotaSharp
import R245.ActualBoundedCore
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ennreal_iSup_rpow {ι:Type*} (a:ι→ℝ≥0∞) {r:ℝ} (hr:0<r) :
    (⨆ i,a i)^r=⨆ i,a i^r := by
  apply le_antisymm _ (iSup_le fun i=>ENNReal.rpow_le_rpow (le_iSup a i) hr.le)
  have h : (⨆ i,a i)≤(⨆ i,a i^r)^(1/r):=iSup_le fun i=>by
    have hh:=ENNReal.rpow_le_rpow (le_iSup (fun i=>a i^r) i) (by positivity:0≤1/r)
    rwa [←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp [ne_of_gt hr],ENNReal.rpow_one] at hh
  have hh:=ENNReal.rpow_le_rpow h hr.le
  rwa [←ENNReal.rpow_mul,show 1/r*r=1 by field_simp [ne_of_gt hr],ENNReal.rpow_one] at hh

def heatGridTime (n i:ℕ):ℝ := (i:ℝ)/(2:ℝ)^n

def heatGrid {d:ℕ} (n:ℕ) (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):ℝ≥0∞ :=
  ⨆ i:Fin (2^(2*n)+1),heatPos (heatGridTime n i.val) g x

def actualHeatMax {d:ℕ} (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):ℝ≥0∞ := ⨆ n:ℕ,heatGrid n g x

lemma heatGrid_measurable {d:ℕ} (n:ℕ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (heatGrid n g):=
  Measurable.iSup fun i=>heatPos_measurable _ hg

lemma actualHeatMax_measurable {d:ℕ} {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (actualHeatMax g):=
  Measurable.iSup (fun n=>heatGrid_measurable n hg)

lemma heatGrid_succ {d:ℕ} (n:ℕ) (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):
    heatGrid n g x≤heatGrid (n+1) g x := by
  unfold heatGrid
  apply iSup_le
  intro i
  have hi : i.val≤2^(2*n):=Nat.le_of_lt_succ i.isLt
  have hj : 2*i.val<2^(2*(n+1))+1:=by
    have he:2^(2*(n+1))=4*2^(2*n):=by rw [show 2*(n+1)=2*n+2 by omega,pow_add]; omega
    rw [he]; omega
  let j:Fin (2^(2*(n+1))+1):=⟨2*i.val,hj⟩
  have he:heatGridTime n i.val=heatGridTime (n+1) j.val:=by
    unfold heatGridTime j
    push_cast
    rw [pow_succ]
    field_simp [ne_of_gt (by positivity:(0:ℝ)<2^n)] <;> ring
  rw [he]
  exact le_iSup (fun j:Fin (2^(2*(n+1))+1)=>heatPos (heatGridTime (n+1) j.val) g x) j

lemma heatGrid_mono {d:ℕ} (g:HeatSpace d→ℝ≥0∞):Monotone (fun n=>heatGrid n g) :=
  monotone_nat_of_le_succ (fun n x=>heatGrid_succ n g x)

lemma heatGrid_bounded_energy {d:ℕ} (r:ℝ) (hr:1<r) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hF:(∫⁻ x,g x^r)≠⊤) (n:ℕ):
    (∫⁻ x,heatGrid n g x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  let δ:ℝ:=1/(2*(2:ℝ)^n)
  let N:ℕ:=2^(2*n)
  have hδ:0≤δ:=by dsimp [δ];positivity
  apply le_trans _ (rotaMoment_sharp r δ hr hδ hg hB hgB hF N)
  apply lintegral_mono
  intro x
  change (⨆ i:Fin (2^(2*n)+1),heatPos (heatGridTime n i.val) g x)^r≤rotaMoment r δ g 0 N x
  rw [ennreal_iSup_rpow _ (by linarith:0<r)]
  apply iSup_le
  intro i
  have hi:i.val≤N:=Nat.le_of_lt_succ i.isLt
  have he:heatGridTime n i.val=2*(i.val:ℝ)*δ:=by
    unfold heatGridTime δ
    field_simp [ne_of_gt (by positivity:(0:ℝ)<2^n)] <;> ring
  rw [he]
  exact rotaMoment_dominates r δ hr hδ hg _ ENNReal.ofReal_ne_top hgB N i.val hi x

theorem actualHeatMax_bounded_energy {d:ℕ} (r:ℝ) (hr:1<r) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hF:(∫⁻ x,g x^r)≠⊤):
    (∫⁻ x,actualHeatMax g x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  unfold actualHeatMax
  simp_rw [ennreal_iSup_rpow _ (by linarith:0<r)]
  rw [lintegral_iSup (fun n=>(heatGrid_measurable n hg).pow_const r)
    (fun n m hnm x=>ENNReal.rpow_le_rpow (heatGrid_mono g hnm x) (by linarith))]
  exact iSup_le fun n=>heatGrid_bounded_energy r hr hg hB hgB hF n

lemma heatPos_ofReal_heatR {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B) (x:HeatSpace d):
    heatPos t g x=ENNReal.ofReal (heatR t (fun y=>(g y).toReal) x) := by
  have hf (y:HeatSpace d):g y≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgB y)
  have hn (y:HeatSpace d):|(g y).toReal|≤B:=by
    rw [abs_of_nonneg ENNReal.toReal_nonneg,←ENNReal.toReal_ofReal hB]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgB y)
  unfold heatPos heatR
  simp only [if_neg (ne_of_gt ht)]
  rw [ofReal_integral_eq_lintegral_ofReal
    (heatR_bounded_integrable t ht hg.ennreal_toReal B hB hn x)
    (Eventually.of_forall fun y=>mul_nonneg (heatKernel_nonneg _ _ _) ENNReal.toReal_nonneg)]
  apply lintegral_congr
  intro y
  rw [ENNReal.ofReal_mul (heatKernel_nonneg _ _ _),ENNReal.ofReal_toReal (hf y)]

lemma bounded_heatPos_time_continuousAt {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B) (x:HeatSpace d):
    ContinuousAt (fun t=>heatPos t g x) t := by
  have hn (y:HeatSpace d):|(g y).toReal|≤B:=by
    rw [abs_of_nonneg ENNReal.toReal_nonneg,←ENNReal.toReal_ofReal hB]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hgB y)
  have hc := (heatR_time_kernel_deriv t ht hg.ennreal_toReal B hB hn x).continuousAt
  have hc' := ENNReal.continuous_ofReal.continuousAt.comp hc
  apply hc'.congr
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (heatPos_ofReal_heatR s hs hg hB hgB x).symm

/-- Positive dyadic grids exhaust every real heat time. -/
lemma gridTime_ceil_tendsto (t:ℝ) (ht:0≤t):
    Tendsto (fun n:ℕ=>heatGridTime n ⌈t*(2:ℝ)^n⌉₊) atTop (𝓝 t) := by
  have h0:∀ n:ℕ,t≤heatGridTime n ⌈t*(2:ℝ)^n⌉₊ := fun n=>
    (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
  have h1:∀ n:ℕ,heatGridTime n ⌈t*(2:ℝ)^n⌉₊≤t+(1/2:ℝ)^n:=by
    intro n
    have hp:0<(2:ℝ)^n:=by positivity
    have hceil:=Nat.ceil_lt_add_one (show 0≤t*(2:ℝ)^n by positivity)
    unfold heatGridTime
    rw [div_pow,one_pow]
    apply (div_le_iff₀ hp).2
    calc (⌈t*(2:ℝ)^n⌉₊:ℝ)≤t*(2:ℝ)^n+1:=hceil.le
      _=(t+1/(2:ℝ)^n)*(2:ℝ)^n:=by field_simp [ne_of_gt hp]
  have hh:Tendsto (fun n:ℕ=>t+(1/2:ℝ)^n) atTop (𝓝 (t+0)):=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh h0 h1

lemma gridTime_ceil_eventually (t:ℝ) (ht:0≤t):
    ∀ᶠ n:ℕ in atTop,⌈t*(2:ℝ)^n⌉₊≤2^(2*n) := by
  have hd:Tendsto (fun n:ℕ=>(2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hd.eventually_ge_atTop (t+1)] with n hn
  have hp:0<(2:ℝ)^n:=by positivity
  have hpp:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
  have hceil:=Nat.ceil_lt_add_one (show 0≤t*(2:ℝ)^n by positivity)
  have hbound : (⌈t*(2:ℝ)^n⌉₊:ℝ)≤((2^(2*n):ℕ):ℝ):=by
    push_cast
    rw [show 2*n=n+n by omega,pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hn hp.le]
  exact_mod_cast hbound

theorem heatPos_le_actualHeatMax_bounded {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B) (x:HeatSpace d):
    heatPos t g x≤actualHeatMax g x := by
  have hlim := (bounded_heatPos_time_continuousAt t ht hg hB hgB x).tendsto.comp (gridTime_ceil_tendsto t ht.le)
  apply le_of_tendsto hlim
  filter_upwards [gridTime_ceil_eventually t ht.le] with n hn
  let i:Fin (2^(2*n)+1):=⟨⌈t*(2:ℝ)^n⌉₊,Nat.lt_succ_of_le hn⟩
  exact (le_iSup (fun j:Fin (2^(2*n)+1)=>heatPos (heatGridTime n j.val) g x) i).trans
    (le_iSup (fun n=>heatGrid n g x) n)

end
end R245
#print axioms R245.actualHeatMax_bounded_energy
#print axioms R245.heatPos_le_actualHeatMax_bounded
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def heatTrunc {d:ℕ} (g:HeatSpace d→ℝ≥0∞) (n:ℕ) (x:HeatSpace d) :=
    min (g x) (n:ℝ≥0∞)

lemma heatTrunc_measurable {d:ℕ} {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (n:ℕ):
    Measurable (heatTrunc g n):=hg.min measurable_const

lemma heatTrunc_mono {d:ℕ} (g:HeatSpace d→ℝ≥0∞):Monotone (heatTrunc g) :=
  fun i j hij x=>min_le_min le_rfl (by exact_mod_cast hij)

lemma heatTrunc_iSup {d:ℕ} (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):
    (⨆ n:ℕ,heatTrunc g n x)=g x := by
  change (⨆ n:ℕ,g x ⊓ (n:ℝ≥0∞))=g x
  rw [←inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]

lemma heatPos_iSup_actual {d:ℕ} (t:ℝ) {g:ℕ→HeatSpace d→ℝ≥0∞}
    (hg:∀ n,Measurable (g n)) (hm:Monotone g) (x:HeatSpace d):
    heatPos t (fun y=>⨆ n,g n y) x=⨆ n,heatPos t (g n) x := by
  by_cases ht:t=0
  · simp [ht,heatPos_zero]
  simp only [heatPos,if_neg ht]
  simp_rw [ENNReal.mul_iSup]
  change (∫⁻ y,⨆ n,heatDensity t x y*g n y)=⨆ n,∫⁻ y,heatDensity t x y*g n y
  exact lintegral_iSup (fun n=>(heatDensity_section_measurable t x).mul (hg n))
    (fun i j hij y=>mul_le_mul_left' (hm hij y) _)

lemma heatPos_trunc_iSup {d:ℕ} (t:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    (⨆ n,heatPos t (heatTrunc g n) x)=heatPos t g x := by
  rw [←heatPos_iSup_actual t (heatTrunc_measurable hg) (heatTrunc_mono g)]
  simp_rw [heatTrunc_iSup]

lemma heatGrid_trunc_iSup {d:ℕ} (m:ℕ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    (⨆ n,heatGrid m (heatTrunc g n) x)=heatGrid m g x := by
  unfold heatGrid
  rw [iSup_comm]
  simp_rw [heatPos_trunc_iSup _ hg]

lemma actualHeatMax_trunc_iSup {d:ℕ} {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    (⨆ n,actualHeatMax (heatTrunc g n) x)=actualHeatMax g x := by
  unfold actualHeatMax
  rw [iSup_comm]
  simp_rw [heatGrid_trunc_iSup _ hg]

lemma actualHeatMax_mono {d:ℕ} {g h:HeatSpace d→ℝ≥0∞} (hh:∀ x,g x≤h x) (x:HeatSpace d):
    actualHeatMax g x≤actualHeatMax h x:=iSup_mono fun n=>iSup_mono fun i=>heatPos_mono _ hh _

/-- The actual dimension-independent maximal inequality with exact
constant r/(r−1), for every measurable nonnegative input. -/
theorem actualHeatMax_energy {d:ℕ} (r:ℝ) (hr:1<r) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (hF:(∫⁻ x,g x^r)≠⊤):
    (∫⁻ x,actualHeatMax g x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  simp_rw [←actualHeatMax_trunc_iSup hg,ennreal_iSup_rpow _ (by linarith:0<r)]
  rw [lintegral_iSup (fun n=>(actualHeatMax_measurable (heatTrunc_measurable hg n)).pow_const r)
    (fun i j hij x=>ENNReal.rpow_le_rpow (actualHeatMax_mono (heatTrunc_mono g hij) x) (by linarith))]
  apply iSup_le
  intro n
  have htr : (∫⁻ x,heatTrunc g n x^r)≤∫⁻ x,g x^r :=
    lintegral_mono (fun x=>ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith))
  apply (actualHeatMax_bounded_energy r hr (heatTrunc_measurable hg n) (B:=(n:ℝ))
    (by positivity) (fun x=>by simpa [heatTrunc] using (min_le_right (g x) (n:ℝ≥0∞)))
    (ne_top_of_le_ne_top hF htr)).trans
  exact mul_le_mul_left' htr _

/-- Supremum includes every positive real time, not only the dyadic grid. -/
theorem heatPos_le_actualHeatMax {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    heatPos t g x≤actualHeatMax g x := by
  by_cases hz:t=0
  · rw [hz,heatPos_zero]
    have hh:heatPos (heatGridTime 0 (0:Fin (2^(2*0)+1)).val) g x≤heatGrid 0 g x:=
      le_iSup (fun i:Fin (2^(2*0)+1)=>heatPos (heatGridTime 0 i.val) g x) 0
    have he:heatGridTime 0 (0:Fin (2^(2*0)+1)).val=0:=by norm_num [heatGridTime]
    rw [he,heatPos_zero] at hh
    exact hh.trans (le_iSup (fun n=>heatGrid n g x) 0)
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  rw [←heatPos_trunc_iSup t hg,←actualHeatMax_trunc_iSup hg]
  apply iSup_mono
  intro n
  exact heatPos_le_actualHeatMax_bounded t htp (heatTrunc_measurable hg n)
    (B:=(n:ℝ)) (by positivity) (fun x=>by simpa [heatTrunc] using min_le_right (g x) (n:ℝ≥0∞)) x

end
end R245
#print axioms R245.actualHeatMax_energy
#print axioms R245.heatPos_le_actualHeatMax
