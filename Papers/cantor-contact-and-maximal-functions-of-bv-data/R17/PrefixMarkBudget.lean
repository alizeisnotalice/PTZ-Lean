import R17.RefinementPaths

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The last marked direction of the actual finite prefix, resetting
precisely when its direction changes by more than epsilon. -/
def prefixMarkDirection (θ:ℕ→I→E) (ε:ℝ):(k:ℕ)→(Fin (k+1)→I)→E
  | 0,p=>θ 0 (p (Fin.last 0))
  | k+1,p=>let v:=prefixMarkDirection θ ε k (Fin.init p)
           let z:=θ (k+1) (p (Fin.last (k+1)))
           if ε<‖z-v‖ then z else v

def prefixMarked (θ:ℕ→I→E) (ε:ℝ):(k:ℕ)→(Fin (k+1)→I)→Prop
  | 0,_=>True
  | k+1,p=> ε<‖θ (k+1) (p (Fin.last (k+1)))-prefixMarkDirection θ ε k (Fin.init p)‖

lemma prefixMarked_snoc (θ:ℕ→I→E) (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixMarked θ ε (k+1) (Fin.snoc p q) ↔ ε<‖θ (k+1) q-prefixMarkDirection θ ε k p‖:=by
  rw [prefixMarked,Fin.snoc_last,Fin.init_snoc]

lemma prefixMarkDirection_snoc (θ:ℕ→I→E) (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixMarkDirection θ ε (k+1) (Fin.snoc p q)=
    if ε<‖θ (k+1) q-prefixMarkDirection θ ε k p‖ then θ (k+1) q else prefixMarkDirection θ ε k p:=by
  rw [prefixMarkDirection,Fin.snoc_last,Fin.init_snoc]

lemma prefixMarkDirection_unit (θ:ℕ→I→E) (hθ:∀k i,‖θ k i‖=1) (ε:ℝ):
    ∀k p,‖prefixMarkDirection θ ε k p‖=1:=by
  intro k
  induction k with
  | zero=>intro p;exact hθ _ _
  | succ k ih=>
    intro p
    rw [prefixMarkDirection]
    split_ifs
    · exact hθ _ _
    · exact ih _

lemma prefixMarkDirection_close (θ:ℕ→I→E) {ε:ℝ} (hε:0≤ε):
    ∀k p,‖θ k (p (Fin.last k))-prefixMarkDirection θ ε k p‖≤ε:=by
  intro k p
  cases k with
  | zero=>simp [prefixMarkDirection,hε]
  | succ k=>
    rw [prefixMarkDirection]
    split_ifs with h
    · simpa using hε
    · exact le_of_not_gt h

lemma prefixMarkPotential_eq (b:ℝ) (u v:E) (hu:‖u‖=1) (hv:‖v‖=1):
    b*(1-@inner ℝ _ _ v u)=(b/2)*‖u-v‖^2:=by
  rw [norm_sub_sq_real,hu,hv,real_inner_comm u v]
  norm_num
  ring

def prefixMarkPotential (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E) (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I):ℝ:=
  prefixMass w a k p*(1-@inner ℝ _ _ (prefixMarkDirection θ ε k p) (θ k (p (Fin.last k))))

lemma prefixMarkPotential_nonneg (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hθ:∀k q,‖θ k q‖=1)
    (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I):
    0≤prefixMarkPotential w a θ ε k p:=by
  unfold prefixMarkPotential
  rw [prefixMarkPotential_eq _ _ _ (hθ _ _) (prefixMarkDirection_unit θ hθ ε _ _)]
  apply mul_nonneg
  · unfold prefixMass
    exact div_nonneg (mul_nonneg (prefixCoeff_nonneg w hw k p) (ha k _)) (by norm_num)
  · positivity

/-- The reset cost at a child is exactly the square-angle energy
discarded by replacing the old reference direction. No stopped-forest
construction or selection hypothesis is needed. -/
theorem prefixMark_step (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hθ:∀k q,‖θ k q‖=1)
    (ε:ℝ) (he:0≤ε) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    (ε^2/2)*(if prefixMarked θ ε (k+1) (Fin.snoc p q) then prefixMass w a (k+1) (Fin.snoc p q) else 0)
       +prefixMarkPotential w a θ ε (k+1) (Fin.snoc p q)≤
    prefixMass w a (k+1) (Fin.snoc p q)*(1-@inner ℝ _ _ (prefixMarkDirection θ ε k p) (θ (k+1) q)):=by
  rw [prefixMarked_snoc]
  unfold prefixMarkPotential
  rw [Fin.snoc_last,prefixMarkDirection_snoc]
  by_cases h:ε<‖θ (k+1) q-prefixMarkDirection θ ε k p‖
  · rw [if_pos h,if_pos h,real_inner_self_eq_norm_sq,hθ,one_pow,sub_self,mul_zero,add_zero]
    rw [prefixMarkPotential_eq _ _ _ (hθ _ _) (prefixMarkDirection_unit θ hθ ε _ _)]
    have hm:0≤prefixMass w a (k+1) (Fin.snoc p q):=by
      unfold prefixMass
      exact mul_nonneg (prefixCoeff_nonneg w hw _ _) (ha _ _)
    have H:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ he h.le 2) (show 0≤prefixMass w a (k+1) (Fin.snoc p q)/2 by positivity)
    convert H using 1 <;> ring
  · rw [if_neg h,if_neg h,mul_zero,zero_add]

/-- The exact energy before each reset, summed across all children:
vector moment conservation pays all increments of this energy. -/
theorem prefixMark_before_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (ε:ℝ) (k:ℕ) (p:Fin (k+1)→I):
    (∑q,prefixMass w a (k+1) (Fin.snoc p q)*(1-@inner ℝ _ _ (prefixMarkDirection θ ε k p) (θ (k+1) q)))=
    (∑q,prefixMass w a (k+1) (Fin.snoc p q))-prefixMass w a k p + prefixMarkPotential w a θ ε k p:=by
  simp_rw [mul_sub,mul_one,sum_sub_distrib]
  have H:=congrArg (fun z:E=>@inner ℝ _ _ (prefixMarkDirection θ ε k p) z)
    (prefixMass_vector_refine w a θ hvec k p)
  simp only [inner_sum,real_inner_smul_right] at H
  rw [H]
  unfold prefixMarkPotential
  ring

lemma sum_prefix_children {B:Type*} [AddCommMonoid B] (k:ℕ) (f:(Fin (k+2)→I)→B):
    (∑p:Fin (k+1)→I,∑q:I,f (Fin.snoc p q))=∑p:Fin (k+2)→I,f p:=by
  rw [sum_comm]
  let E:=Fin.snocEquiv (fun _ :Fin (k+2)=>I)
  calc
    _=∑t:I×(Fin (k+1)→I),f (Fin.snoc t.2 t.1):=(Fintype.sum_prod_type (fun t:I×(Fin (k+1)→I)=>f (Fin.snoc t.2 t.1))).symm
    _=_:=Fintype.sum_equiv E (fun t=>f (Fin.snoc t.2 t.1)) f (fun t=>rfl)

def markedLevelMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E) (ε:ℝ) (k:ℕ):ℝ:=
  ∑p:Fin (k+1)→I,if prefixMarked θ ε k p then prefixMass w a k p else 0

def markLevelPotential (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E) (ε:ℝ) (k:ℕ):ℝ:=
  ∑p:Fin (k+1)→I,prefixMarkPotential w a θ ε k p

/-- Actual nonroot marked mass is paid by the growth of total mass.
This proves the stopped-angle inequality directly by the local
reset energy, without a separate contracted-forest interface. -/
theorem prefixMark_level_step (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (ε:ℝ) (he:0≤ε) (k:ℕ):
    (ε^2/2)*markedLevelMass w a θ ε (k+1)+markLevelPotential w a θ ε (k+1)≤
      (∑q,a (k+1) q)-(∑q,a k q)+markLevelPotential w a θ ε k:=by
  classical
  have H:=(sum_le_sum fun p (_:p∈(univ:Finset (Fin (k+1)→I)))=>
    sum_le_sum fun q (_:q∈(univ:Finset I))=>prefixMark_step w a θ hw ha hθ ε he k p q)
  simp_rw [sum_add_distrib,←mul_sum,prefixMark_before_total w a θ hvec ε] at H
  simp_rw [sum_add_distrib,sum_sub_distrib] at H
  rw [sum_prefix_children k (fun p=>if prefixMarked θ ε (k+1) p then prefixMass w a (k+1) p else 0),
      sum_prefix_children k (prefixMarkPotential w a θ ε (k+1)),sum_prefix_children k (prefixMass w a (k+1)),
      prefixMass_level_total w a hc,prefixMass_level_total w a hc] at H
  exact H

theorem prefixMark_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hw:∀k p q,0≤w k p q) (ha:∀k q,0≤a k q) (hc:∀k q,∑p,w k p q=1)
    (hθ:∀k q,‖θ k q‖=1)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (ε:ℝ) (he:0≤ε) (N:ℕ):
    (ε^2/2)*(∑k∈range N,markedLevelMass w a θ ε (k+1))≤∑q,a N q:=by
  have H:∀n,(ε^2/2)*(∑k∈range n,markedLevelMass w a θ ε (k+1))+markLevelPotential w a θ ε n≤
      (∑q,a n q)-(∑q,a 0 q):=by
    intro n
    induction n with
    | zero=>
      have H0:markLevelPotential w a θ ε 0=0:=by
        unfold markLevelPotential prefixMarkPotential prefixMarkDirection
        simp [real_inner_self_eq_norm_sq,hθ]
      rw [H0]
      simp
    | succ n ih=>
      rw [sum_range_succ,mul_add]
      linarith [prefixMark_level_step w a θ hw ha hc hθ hvec ε he n]
  have hP:0 ≤ markLevelPotential w a θ ε N:=
    sum_nonneg (fun p _=>prefixMarkPotential_nonneg w a θ hw ha hθ ε N p)
  have h0:0≤∑q,a 0 q:=sum_nonneg (fun q _=>ha 0 q)
  linarith [H N]

end
end R17
