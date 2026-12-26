import R324.GreedyDyadicPower
import R324.PositiveMomentSummation
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E]
variable {X:Type*}[MeasurableSpace X]

lemma jumpCount_ennreal_measurable (a:X→Time N→E)(ha:∀i,Measurable (fun x=>a x i))(lam:ℝ):
    Measurable (fun x=>(finiteJumpCount (a x) lam:ℝ≥0∞)):=by
  exact (show Measurable (fun n:ℕ=>(n:ℝ≥0∞)) by exact measurable_of_countable _) |>.comp (finiteJumpCount_measurable a ha lam)

lemma ofReal_rpow_pos (x:ℝ)(hx:0≤x){s:ℝ}(hs:0≤s):
    (ENNReal.ofReal x)^s=ENNReal.ofReal (x^s):=
  ENNReal.ofReal_rpow_of_nonneg hx hs

lemma layer_constant_budget {r s lam J a:ℝ}(hr:0<r)(hs:0<s)(hlam:0<lam)(hJ:0<J)(ha:0<a):
    (ENNReal.ofReal ((2*a*lam)^r))^(min 1 s)*
      ENNReal.ofReal ((J/(a*lam))^(2*min 1 s))=
      ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s)*a^((r-2)*min 1 s)):=by
  let t:=min 1 s
  have ht:0<t:=lt_min zero_lt_one hs
  have hpos:0<a*lam:=mul_pos ha hlam
  have h1:0≤(2*a*lam)^r:=Real.rpow_nonneg (by positivity) _
  rw [ofReal_rpow_pos _ h1 ht.le,←ENNReal.ofReal_mul (Real.rpow_nonneg h1 _)]
  congr 1
  have hL:((2*a*lam)^r)^t=(2:ℝ)^(r*t)*a^(r*t)*lam^(r*t):=by
    rw [←Real.rpow_mul (by positivity:0≤2*a*lam),Real.mul_rpow (by positivity:0≤2*a) hlam.le,
      Real.mul_rpow (by norm_num:0≤(2:ℝ)) ha.le]
  change ((2*a*lam)^r)^t*(J/(a*lam))^(2*t)=(2^r*lam^(r-2)*J^2)^t*a^((r-2)*t)
  rw [hL,Real.div_rpow hJ.le hpos.le,Real.mul_rpow ha.le hlam.le]
  rw [Real.mul_rpow (by positivity:0≤2^r*lam^(r-2)) (by positivity:0≤J^2),
    Real.mul_rpow (by positivity:0≤(2:ℝ)^r) (by positivity:0≤lam^(r-2))]
  rw [←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_mul hlam.le]
  rw [←Real.rpow_natCast J 2,←Real.rpow_mul hJ.le]
  norm_num
  have hA:a^(r*t)=a^(2*t)*a^((r-2)*t):=by rw [←Real.rpow_add ha];congr 1;ring
  have hB:lam^(r*t)=lam^(2*t)*lam^((r-2)*t):=by rw [←Real.rpow_add hlam];congr 1;ring
  rw [hA,hB]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos ha (2*t)),ne_of_gt (Real.rpow_pos_of_pos hlam (2*t))]
  <;> ring

/-- Genuine finite MSZ approximant estimate on arbitrary measure spaces.
The jump budget is the actual finite disjoint count, and no interpolation
norm equivalence is used. -/
theorem greedy_variation_moment_bound (μ:Measure X)(a:X→Time N→E)
    (ha:∀i,Measurable (fun x=>a x i)){s r lam J:ℝ}
    (hs:0<s)(hr:0<r)(hr2:r<2)(hlam:0<lam)(hJ:0<J)
    (hJump:∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a x) u:ℝ≥0∞))≤
      ENNReal.ofReal ((J/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>finiteVariationPower (greedyApprox (a x) lam) r)≤
      ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))*
        (1+∑'k:ℕ,ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s))):=by
  let b:X→ℝ≥0∞:=fun x=>ENNReal.ofReal ((2*lam)^r)*(finiteJumpCount (a x) lam:ℝ≥0∞)
  let c:ℕ→X→ℝ≥0∞:=fun k x=>ENNReal.ofReal (((2:ℝ)^(k+1)*lam)^r)*
        (finiteJumpCount (a x) (((2:ℝ)^k)*lam):ℝ≥0∞)
  have hb:Measurable b:=measurable_const.mul (jumpCount_ennreal_measurable a ha lam)
  have hc:∀k,Measurable (c k):=fun k=>measurable_const.mul (jumpCount_ennreal_measurable a ha _)
  let C:=ENNReal.ofReal ((2^r*lam^(r-2)*J^2)^(min 1 s))
  have hbB:positiveMoment μ s b≤C:=by
    unfold b
    rw [positiveMoment_mul_const μ hs _ (jumpCount_ennreal_measurable a ha lam)]
    refine (mul_le_mul_left' (hJump lam hlam) _).trans ?_
    have he:=layer_constant_budget hr hs hlam hJ (a:=1) (by norm_num)
    simpa [C] using he.le
  have hcB:∀k,positiveMoment μ s (c k)≤C*ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s)):=by
    intro k
    unfold c
    rw [positiveMoment_mul_const μ hs _ (jumpCount_ennreal_measurable a ha _)]
    refine (mul_le_mul_left' (hJump _ (by positivity)) _).trans ?_
    have he:=layer_constant_budget hr hs hlam hJ (a:=(2:ℝ)^k) (by positivity)
    rw [pow_succ] 
    rw [mul_comm ((2:ℝ)^k) 2,mul_assoc] -- align 2*a*lam using ring
    have h₂:2*((2:ℝ)^k*lam)=2*(2:ℝ)^k*lam:=by ring
    rw [h₂,he,ENNReal.ofReal_mul (by positivity)]
  calc
    positiveMoment μ s (fun x=>finiteVariationPower (greedyApprox (a x) lam) r)
      ≤positiveMoment μ s (fun x=>b x+∑'k,c k x):=
        positiveMoment_mono μ hs (fun x=>finite_greedy_variation_power_bound (a x) hlam hr)
    _≤positiveMoment μ s b+positiveMoment μ s (fun x=>∑'k,c k x):=
      positiveMoment_add μ hs hb (Measurable.ennreal_tsum hc)
    _≤ C+∑'k:ℕ,C*ENNReal.ofReal (((2:ℝ)^k)^((r-2)*min 1 s)) :=
      add_le_add hbB ((positiveMoment_tsum μ hs c hc).trans (ENNReal.tsum_le_tsum hcB))
    _=_:=by rw [ENNReal.tsum_mul_left,mul_add,mul_one]
end
end R324
