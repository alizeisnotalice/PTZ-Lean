import R324.ActualAngularLocalGood
namespace R324
open MeasureTheory Set Filter Finset Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def radialGridN (m:ℕ):ℕ:=2^(2*m)
def radialGrid (m:ℕ)(i:Time (radialGridN m)):ℝ:=((i.val:ℝ)+1)/(2:ℝ)^m
lemma radialGrid_pos (m:ℕ)(i:Time (radialGridN m)):0<radialGrid m i:=by unfold radialGrid;positivity
lemma radialGrid_strictMono (m:ℕ):StrictMono (radialGrid m):=by
  intro i j hij
  unfold radialGrid
  exact div_lt_div_of_pos_right (add_lt_add_right (by exact_mod_cast hij) _) (by positivity)

lemma radialGridN_succ (m:ℕ):radialGridN (m+1)=4*radialGridN m:=by
  unfold radialGridN
  rw [show 2*(m+1)=2+2*m by omega,pow_add]
  norm_num

def radialGridEmbed (m:ℕ)(i:Time (radialGridN m)):Time (radialGridN (m+1)):=
  ⟨2*i.val+1,by
    have hi:i.val≤radialGridN m:=Nat.le_of_lt_succ i.isLt
    have hp:0<radialGridN m:=by unfold radialGridN;positivity
    rw [radialGridN_succ]
    omega⟩
lemma radialGridEmbed_strictMono (m:ℕ):StrictMono (radialGridEmbed m):=by
  intro i j hij
  change 2*i.val+1<2*j.val+1
  change i.val<j.val at hij
  omega
lemma radialGridEmbed_eq (m:ℕ)(i:Time (radialGridN m)):radialGrid (m+1) (radialGridEmbed m i)=radialGrid m i:=by
  unfold radialGrid radialGridEmbed
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_succ]
  field_simp
  ring

def radialGridApprox (m:ℕ)(r:ℝ):Time (radialGridN m):=
  ⟨min ⌊(2:ℝ)^m*r⌋₊ (radialGridN m),Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma radialGridApprox_mono (m:ℕ):Monotone (radialGridApprox m):=by
  intro r s hrs
  change min ⌊(2:ℝ)^m*r⌋₊ (radialGridN m) ≤ min ⌊(2:ℝ)^m*s⌋₊ (radialGridN m)
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hrs (by positivity))) le_rfl

lemma radialGridApprox_tendsto {r:ℝ}(hr:0<r):Tendsto (fun m=>radialGrid m (radialGridApprox m r)) atTop (𝓝 r):=by
  have hPow:Tendsto (fun m:ℕ=>(2:ℝ)^m) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hR:∀ᶠm:ℕ in atTop,r≤(2:ℝ)^m:=hPow.eventually (eventually_ge_atTop r)
  have hB:∀ᶠm:ℕ in atTop,r≤radialGrid m (radialGridApprox m r)∧radialGrid m (radialGridApprox m r)≤r+((2:ℝ)^m)⁻¹:=by
    filter_upwards [hR] with m hm
    have hp:0<(2:ℝ)^m:=by positivity
    have hFloor:⌊(2:ℝ)^m*r⌋₊≤radialGridN m:=by
      apply Nat.floor_le_of_le
      unfold radialGridN
      push_cast
      rw [mul_comm 2 m,pow_mul,pow_two]
      simpa only [pow_two] using mul_le_mul_of_nonneg_left hm hp.le
    have hA:radialGrid m (radialGridApprox m r)=(↑⌊(2:ℝ)^m*r⌋₊+1)/(2:ℝ)^m:=by
      change ((↑(min ⌊(2:ℝ)^m*r⌋₊ (radialGridN m)):ℝ)+1)/(2:ℝ)^m=_
      rw [min_eq_left hFloor]
    rw [hA]
    constructor
    · apply (le_div_iff₀ hp).2
      rw [mul_comm]
      exact (Nat.lt_floor_add_one ((2:ℝ)^m*r)).le
    · apply (div_le_iff₀ hp).2
      have hf:=Nat.floor_le (mul_nonneg hp.le hr.le)
      rw [add_mul,inv_mul_cancel₀ hp.ne']
      linarith [mul_comm r ((2:ℝ)^m)]
  have hT:=tendsto_inv_atTop_zero.comp hPow
  have hUpper:Tendsto (fun m:ℕ=>r+((2:ℝ)^m)⁻¹) atTop (𝓝 r):=by simpa only [add_zero] using hT.const_add r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper (hB.mono fun _ h=>h.1) (hB.mono fun _ h=>h.2)
end
end R324
