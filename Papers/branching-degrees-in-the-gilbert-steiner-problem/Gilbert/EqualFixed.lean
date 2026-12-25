import Gilbert.OneLevelStar
import Gilbert.PolynomialFrames
noncomputable section
open scoped BigOperators Topology
open Filter Set
namespace GS.EqualLadder
open Signs
/-- The equal-mass line of the V2 fixed-exponent theorem: an actual optimal
network with order q^(1/(2(1-p))) sinks in every sufficiently large dimension q+1. -/
theorem fixed_equal_lower {p : ℝ} (hp:1/2<p) (hp':p<1) :
    ∃ c : ℝ,0<c ∧ ∀ᶠ q:ℕ in atTop,
      ∃ n∈equalMassCounts (q+1) p, c*(q:ℝ)^(1/(2*(1-p))) ≤ (n:ℝ) := by
  classical
  let h := 1/(2*(1-p))
  let e := Real.sqrt (1-p)
  have pp:0<p := by linarith
  have ap:0<1-p := sub_pos.mpr hp'
  have ep:0<e := Real.sqrt_pos.mpr ap
  have hh:0<h := by dsimp only [h];positivity
  obtain ⟨s₀,b,s0,b0,receiver⟩ := one_level_receiver hp hp' (by norm_num : 0<(4:ℝ)) ep
  let S := (s₀/e)^(1/p)
  have Sp:0<S := Real.rpow_pos_of_pos (div_pos s0 ep) _
  have Sep : s₀=e*S^p := by
    dsimp only [S]; rw [←Real.rpow_mul (div_pos s0 ep).le,one_div_mul_cancel pp.ne',Real.rpow_one];field_simp
  let gap := (2:ℝ)^(2*p-1)-1
  have gapP:0<gap := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
  let μ := min (1/2) (gap/(4*S))
  have μp : 0<μ := lt_min (by norm_num) (div_pos gapP (by positivity))
  have μ1:μ<1 := (min_le_left _ _).trans_lt (by norm_num)
  have M : μ*S≤gap/4 := by
    calc
      _ ≤ (gap/(4*S))*S := mul_le_mul_of_nonneg_right (min_le_right _ _) Sp.le
      _ = _ := by field_simp; ring
  let k := fun q:ℕ => ⌊b*(q:ℝ)^h⌋₊
  have powT := (tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have bT : Tendsto (fun q:ℕ=>b*(q:ℝ)^h) atTop atTop := powT.const_mul_atTop b0
  have kT : Tendsto k atTop atTop := tendsto_nat_floor_atTop.comp bT
  have realK : Tendsto (fun q:ℕ=>(k q:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp kT
  have Ntop : Tendsto (fun q:ℕ=>(2:ℝ)*k q) atTop atTop := realK.const_mul_atTop (by norm_num)
  have weak0 : Tendsto (fun q:ℕ=>(2*(k q:ℝ))^(p-1)) atTop (𝓝 0) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop ap).comp Ntop
  have weak : Tendsto (fun q:ℕ=>((2*(k q:ℝ))^(p-1))^2*S) atTop (𝓝 0) := by
    simpa using (weak0.pow 2).mul_const S
  have high : Tendsto (fun q:ℕ=>(1-p)*(k q:ℝ)^(2*p-1)) atTop atTop :=
    ((tendsto_rpow_atTop (by linarith : 0<2*p-1)).comp realK).const_mul_atTop ap
  have Kmax (q:ℕ) : (k q:ℝ)≤b*(q:ℝ)^h := Nat.floor_le (by positivity)
  have frames := polynomial_frames k b0 μp μ1.le (Eventually.of_forall Kmax)
  refine ⟨b,b0,?_⟩
  filter_upwards [frames, kT.eventually (eventually_ge_atTop 1), eventually_ge_atTop (1:ℕ),
    bT.eventually (eventually_ge_atTop 2),weak.eventually_le_const (show 0<gap/2 by positivity),
    high.eventually (eventually_ge_atTop S)] with q frame hk hq ssize weak high
  obtain ⟨E,unit,coh,all⟩:=frame
  have kp : (0:ℝ)<k q := by exact_mod_cast hk
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  refine ⟨2*k q,one_level_star hk E unit hp hp' μp.le μ1 coh s0 Sp ?_ Sep.le ?_ high,?_⟩
  · intro w hw
    have pos := s0.trans_le hw
    have ne := Finset.card_pos.mp (Nat.cast_pos.mp pos)
    have bound := all w ne
    apply receiver kp qp (Kmax q) hw (by exact_mod_cast (show w.1.card≤k q by simpa using Finset.card_le_univ w.1)) bound
  · dsimp only [gap] at *; linarith only [M,weak,gapP]
  · have lo := Nat.lt_floor_add_one (b*(q:ℝ)^h)
    change b*(q:ℝ)^h<(k q:ℝ)+1 at lo
    push_cast;linarith
end GS.EqualLadder
