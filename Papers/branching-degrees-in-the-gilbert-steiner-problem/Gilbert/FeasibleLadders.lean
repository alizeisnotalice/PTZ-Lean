import Gilbert.ScalarBudgets
noncomputable section
open Filter
open scoped Topology
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
/-- Each sublogarithmic dyadic mass ladder, up to a constant fraction of log q
levels, is simultaneously feasible. The network can vary with the ladder. -/
theorem feasible_ladders {p:ℝ}(hp:1/2<p)(p1:p<1):
    ∃ a t:ℝ,0<a ∧ 0<t ∧ t≤1 ∧ ∀ᶠ q:ℕ in atTop,
    ∃ k:ℕ, a*(q:ℝ)^(1/(2*(1-p)))≤2*k ∧
      ∀ j:ℕ,(2:ℝ)^j≤(q:ℝ)^t → ∀ H:Option ℕ,∀ R:Option ℝ,
        (∀ h∈H,j+1≤h) → (∀ r∈R,(2:ℝ)^j≤r) →
        (j+1)*(2*k)∈starSinkCounts (q+1) p H R := by
  obtain ⟨β,δ,η,s₀,b,t,βp,β1,δp,δ1,ηp,ηδ,sp,bp,tp,t1,ta,tf,margin,tiny,choice,recv⟩:=core_parameters hp p1
  let a:=b/2;let h:=1/(2*(1-p));let D:=s₀/(1-(1/2:ℝ)^p)
  have pp:0<p:=by linarith
  have hh:0<h:=by dsimp only [h];have :=sub_pos.mpr p1;positivity
  have ap:0<a:=half_pos bp
  have Dp:0<D:=div_pos sp (sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) pp))
  have ap2:0<1-p:=sub_pos.mpr p1
  have Δp:0<Levels.δ p:=by unfold Levels.δ;positivity
  have bT:Tendsto (fun q:ℕ=>a*(q:ℝ)^h) atTop atTop:=((tendsto_rpow_atTop hh).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop ap
  refine ⟨a,t,ap,tp,t1,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),bT.eventually (eventually_ge_atTop 2),dimension_budget (h+1) b bp,scalar_budgets hp p1 Dp δp ap Δp ta tf] with q hq big budget scalar
  let k:=⌊a*(q:ℝ)^h⌋₊
  have qp:(0:ℝ)<q:=by exact_mod_cast hq
  have q1:(1:ℝ)≤q:=by exact_mod_cast hq
  have ku:(k:ℝ)≤a*(q:ℝ)^h:=Nat.floor_le (by positivity)
  have kd:a*(q:ℝ)^h<(k:ℝ)+1:=Nat.lt_floor_add_one _
  have kp:(0:ℝ)<k:=by linarith only [kd,big]
  have k0:0<k:=Nat.cast_pos.mp kp
  have Kl:a*(q:ℝ)^h≤2*(k:ℝ):=by linarith only [kd,big]
  have Ku:2*(k:ℝ)≤b*(q:ℝ)^h:=by dsimp only [a] at ku;linarith only [ku]
  refine ⟨k,Kl,?_⟩
  intro j levels H R Hn Rn
  have J:((j+1:ℕ):ℝ)≤(2:ℝ)^j:=by exact_mod_cast (show j+1≤2^j from Nat.lt_two_pow_self)
  have dims:((j+1:ℕ):ℝ)≤q:=(J.trans levels).trans (by simpa using Real.rpow_le_rpow_of_exponent_le q1 t1)
  have Nbound:((j+1:ℕ):ℝ)*k≤b*(q:ℝ)^(h+1):=by
    have K':(k:ℝ)≤b*(q:ℝ)^h:=by linarith only [Ku,kp]
    have m:=mul_le_mul dims K' (Nat.cast_nonneg _) qp.le
    rw [Real.rpow_add_one qp.ne'];linarith only [m]
  let μ:=(q:ℝ)^(-(1/4:ℝ))
  have μp:0<μ:=Real.rpow_pos_of_pos qp _
  have μ1:μ≤1:=Real.rpow_le_one_of_one_le_of_nonpos q1 (by norm_num)
  have lEq:floorScale (j+1) (1:ℝ)=((2:ℝ)^j)⁻¹:=by rw [floorScale,pow_succ];field_simp <;> ring
  have ll:(q:ℝ)^(-t)≤floorScale (j+1) (1:ℝ):=by
    rw [lEq,Real.rpow_neg qp.le];exact (inv_le_inv₀ (Real.rpow_pos_of_pos qp t) (by positivity)).mpr levels
  obtain ⟨E,unit,coh,fr⟩:=scale_frames (x:=1) (by norm_num) k0 hq (Nat.succ_pos j) μp μ1 (budget _ (by positivity) Nbound)
  obtain ⟨size,ax,tr,sc,sm⟩:=scalar (2*(k:ℝ)) _ Kl ll
  apply ladder_network pp p1 k0 (Nat.succ_pos j) (by norm_num:0<(1:ℝ)) E unit _ H R Hn
  · intro r hr;rw [lEq,←div_eq_mul_inv];exact (one_le_div (by positivity)).mpr (Rn r hr)
  · apply all_subsets (s₀:=s₀) (β:=β) (δ:=δ) (η:=η) (μ:=μ) (L:=(q:ℝ)^(t*(1-p))) hp p1 k0 (by norm_num) sp μp.le βp β1 δp.le δ1 ηp.le ηδ (Real.rpow_nonneg qp.le _)
      E unit coh (recv (by norm_num) (by positivity) qp Ku _) fr choice _ margin ax tr _ sm tiny
    · simpa [D] using size
    · simpa using sc
end GS.Multiscale
