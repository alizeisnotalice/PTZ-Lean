import R324.ActualContinuumAllLp
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {n:ℕ}
lemma allPositiveMaxSq_le_variationSq {E:Type*}[NormedAddCommGroup E](a:ℝ→E){q:ℝ}(hq:0<q):
    allPositiveMaxSq a≤allPositiveVariationSq a q:=by
  have hPair:∀u v:ℝ,0<u→u≤v→ENNReal.ofReal (‖a u-a v‖^2)≤allPositiveVariationSq a q:=by
    intro u v hu huv
    let r:Time 1→ℝ:=fun i=>if i=0 then u else v
    have hr:Monotone r:=by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [r] at * <;> try exact huv
    have hr0:∀i,0<r i:=fun i=>by unfold r;split_ifs;exact hu;exact hu.trans_le huv
    let P:Finset (Interval 1):={(0,1)}
    have hP:DisjointFamily P:=by
      constructor
      · intro i hi
        simp only [P,Finset.mem_singleton] at hi
        rw [hi];decide
      · intro i hi j hj hn
        simp only [P,Finset.mem_singleton] at hi hj
        exact (hn (hi.trans hj.symm)).elim
    have hV:=finiteVariationPower_ge (a:=fun i=>a (r i)) (r:=q) hP
    have he:(∑i∈P,ENNReal.ofReal (‖a (r i.2)-a (r i.1)‖^q))=ENNReal.ofReal (‖a u-a v‖^q):=by
      simp [P,r,norm_sub_rev]
    rw [he] at hV
    have hB:=ENNReal.rpow_le_rpow hV (by positivity:0≤2/q)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (by positivity),
      ←Real.rpow_mul (norm_nonneg _),show q*(2/q)=2 by field_simp [hq.ne'],Real.rpow_two] at hB
    exact hB.trans (le_iSup_of_le 1 (le_iSup (fun s:PositiveSample 1=>(finiteVariationPower (fun i=>a (s.val i)) q)^(2/q)) ⟨r,hr,hr0⟩))
  unfold allPositiveMaxSq
  apply iSup_le
  intro u
  apply iSup_le
  intro v
  rcases le_total u.val v.val with h|h
  · exact hPair u v u.prop h
  · rw [norm_sub_rev];exact hPair v u v.prop h

def sourceMaxCp (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((4*planarAllC 1 p 3)^p)
lemma sourceMaxCp_finite (p:ℝ):sourceMaxCp p≠⊤:=ENNReal.ofReal_ne_top
theorem actual_Lp_full_max {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A p:ℝ}(hp:1<p)(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    (∫⁻x,(actualFullAngularMaxSq Ω f x)^(p/2))≤sourceMaxCp p*ENNReal.ofReal (A^p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p)):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hg:=actual_angularLocalGood_ae_Lp hmΩ hΩ hmf hp hF
  have hPt:∀ᵐx:Vec (n+2)∂volume,(actualFullAngularMaxSq Ω f x)^(p/2)≤(actualFullAngularVariationSq Ω f 3 x)^(p/2):=by
    filter_upwards [hg] with x hx
    apply ENNReal.rpow_le_rpow _ (by positivity)
    rw [actualFullAngularMaxSq_eq_path hx]
    exact allPositiveMaxSq_le_variationSq _ (by norm_num:0<(3:ℝ))
  refine (lintegral_mono_ae hPt).trans ?_
  apply power_bound_of_all_positive_budgets (by linarith:0<p) hF.ne
    (ENNReal.mul_ne_top (sourceMaxCp_finite p) ENNReal.ofReal_ne_top)
  intro L hL hI
  refine (actual_Lp_full_variation hp (q:=3) (by norm_num) hmΩ hmf hZero hA hL hMod hI).trans_eq ?_
  have hG:0<planarAllC 1 p 3:=planarAllC_pos _ hp (by norm_num)
  unfold sourceMaxCp
  rw [Real.mul_rpow (by positivity) hL.le,Real.mul_rpow (by positivity) hA.le,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)]
end
end R324
