import R324.FinitePathMeasurable
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Exact splitting of each accepted original jump, by the triangle
inequality. No false subadditivity of the jump quasi-norm is used. -/
lemma finiteJumpCount_add (a b:Time N→E)(s t:ℝ):
    finiteJumpCount (fun i=>a i+b i) (s+t)≤finiteJumpCount a s+finiteJumpCount b t:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a i+b i) (s+t) S:=(Finset.mem_filter.mp hS).2
  let L:=S.filter (fun p=>s<‖a p.2-a p.1‖)
  let R:=S.filter (fun p=>¬s<‖a p.2-a p.1‖)
  have hL:FiniteJumpFamily a s L:=⟨disjointFamily_subset hJ.1 (Finset.filter_subset _ _),fun p hp=>(Finset.mem_filter.mp hp).2⟩
  have hR:FiniteJumpFamily b t R:=by
    refine ⟨disjointFamily_subset hJ.1 (Finset.filter_subset _ _),?_⟩
    intro p hp
    have H:=Finset.mem_filter.mp hp
    have hh:‖a p.2+b p.2-(a p.1+b p.1)‖≤‖a p.2-a p.1‖+‖b p.2-b p.1‖:=by
      rw [show a p.2+b p.2-(a p.1+b p.1)=(a p.2-a p.1)+(b p.2-b p.1) by abel]
      exact norm_add_le _ _
    linarith [hJ.2 p H.1,le_of_not_gt H.2]
  have hCL:L.card≤((allFamilies N).filter (FiniteJumpFamily a s)).sup Finset.card:=finiteJumpCount_ge hL
  have hCR:R.card≤((allFamilies N).filter (FiniteJumpFamily b t)).sup Finset.card:=finiteJumpCount_ge hR
  rw [←Finset.filter_card_add_filter_neg_card_eq_card (s:=S) (p:=fun p=>s<‖a p.2-a p.1‖)]
  exact add_le_add hCL hCR

lemma disjointFamily_injective_fst {S:Finset (Interval N)}(h:DisjointFamily S):
    Set.InjOn Prod.fst (S:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases h.2 p hp q hq hn with h1|h1
  · rw [←he] at h1
    exact (not_le_of_gt (h.1 p hp)) h1
  · rw [he] at h1
    exact (not_le_of_gt (h.1 q hq)) h1

lemma disjointFamily_injective_snd {S:Finset (Interval N)}(h:DisjointFamily S):
    Set.InjOn Prod.snd (S:Set (Interval N)):=by
  intro p hp q hq he
  by_contra hn
  rcases h.2 p hp q hq hn with h1|h1
  · rw [he] at h1
    exact (not_le_of_gt (h.1 q hq)) h1
  · rw [←he] at h1
    exact (not_le_of_gt (h.1 p hp)) h1

/-- Actual jump square budget for any error path: each left endpoint and
each right endpoint used at most once. -/
theorem finiteJumpCount_square_error (b:Time N→E){lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(finiteJumpCount b lam:ℝ≥0∞)≤
      ENNReal.ofReal (4*∑i:Time N,‖b i‖^2):=by
  unfold finiteJumpCount
  have hn:((allFamilies N).filter (FiniteJumpFamily b lam)).Nonempty:=
    ⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N,by simp⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn Finset.card
  rw [←Finset.sup'_eq_sup hn,he,←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hJ:FiniteJumpFamily b lam S:=(Finset.mem_filter.mp hS).2
  have h1:(lam^2*(S.card:ℝ))≤∑p∈S,‖b p.2-b p.1‖^2:=by
    rw [mul_comm,←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_le_sum (fun p hp=>pow_le_pow_left₀ hlam.le (hJ.2 p hp).le 2)
  have h2:∀p:Interval N,‖b p.2-b p.1‖^2≤2*(‖b p.2‖^2+‖b p.1‖^2):=by
    intro p
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖b p.2‖-‖b p.1‖)])
  have h3:(∑p∈S,‖b p.2‖^2)≤∑i:Time N,‖b i‖^2:=by
    have he:(∑i∈S.image Prod.snd,‖b i‖^2)=∑p∈S,‖b p.2‖^2:=by
      rw [Finset.sum_image]
      exact fun i hi j hj hij=>disjointFamily_injective_snd hJ.1 hi hj hij
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  have h4:(∑p∈S,‖b p.1‖^2)≤∑i:Time N,‖b i‖^2:=by
    have he:(∑i∈S.image Prod.fst,‖b i‖^2)=∑p∈S,‖b p.1‖^2:=by
      rw [Finset.sum_image]
      exact fun i hi j hj hij=>disjointFamily_injective_fst hJ.1 hi hj hij
    rw [←he]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _=>sq_nonneg _)
  refine h1.trans ((Finset.sum_le_sum (fun p _=>h2 p)).trans ?_)
  rw [←Finset.mul_sum,Finset.sum_add_distrib]
  linarith

variable {X:Type*}[MeasurableSpace X][MeasurableSpace E][BorelSpace E][MeasurableSub₂ E][MeasurableAdd₂ E]

/-- Integrated L² receiver: replacing actual paths by an L² square error
preserves uniform jump estimates, with explicit finite constants. -/
theorem actual_jump_L2_perturbation (μ:Measure X)(a b:X→Time N→E)
    (ha:∀i,Measurable (fun x=>a x i))(hb:∀i,Measurable (fun x=>b x i))
    {lam:ℝ}(hlam:0<lam):
    ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞) ∂μ)≤
      ENNReal.ofReal (lam^2)*(∫⁻x,(finiteJumpCount (a x) lam:ℝ≥0∞) ∂μ)+
        4*∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2) ∂μ:=by
  let c:=ENNReal.ofReal (lam^2)
  have hA:Measurable (fun x=>(finiteJumpCount (a x) lam:ℝ≥0∞)):=jumpCount_ennreal_measurable a ha lam
  have hB:Measurable (fun x=>(finiteJumpCount (b x) lam:ℝ≥0∞)):=jumpCount_ennreal_measurable b hb lam
  have hAB:Measurable (fun x=>(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)):=
    jumpCount_ennreal_measurable _ (fun i=>(ha i).add (hb i)) _
  change c*(∫⁻x,(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞) ∂μ)≤_
  rw [←lintegral_const_mul _ hAB,←lintegral_const_mul _ hA]
  have hP:∀x,c*(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)≤
      c*(finiteJumpCount (a x) lam:ℝ≥0∞)+ENNReal.ofReal (4*∑i:Time N,‖b x i‖^2):=by
    intro x
    have hh:=finiteJumpCount_add (a x) (b x) lam lam
    rw [←two_mul] at hh
    have hh':(finiteJumpCount (fun i=>a x i+b x i) (2*lam):ℝ≥0∞)≤(finiteJumpCount (a x) lam:ℝ≥0∞)+(finiteJumpCount (b x) lam:ℝ≥0∞):=by exact_mod_cast hh
    refine (mul_le_mul_left' hh' c).trans ?_
    rw [mul_add]
    exact add_le_add_left (finiteJumpCount_square_error (b x) hlam) _
  refine (lintegral_mono hP).trans ?_
  rw [lintegral_add_left (measurable_const.mul hA)]
  apply add_le_add_left
  simp_rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_sum_of_nonneg (fun i _=>sq_nonneg _)]
  rw [lintegral_const_mul _ (Finset.univ.measurable_sum (fun i _=>((hb i).norm.pow_const (2:ℕ)).ennreal_ofReal)),lintegral_finset_sum _ (fun i _=>((hb i).norm.pow_const (2:ℕ)).ennreal_ofReal)]
  norm_num
end
end R324
