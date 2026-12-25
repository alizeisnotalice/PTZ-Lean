import R17.RunStartMarginals

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {I:Type*} [Fintype I] [DecidableEq I]

def timeTag (N k:ℕ):Fin (N+1):=⟨min k N,by omega⟩

lemma timeTag_val {N k:ℕ} (hk:k≤ N):(timeTag N k).val=k:=min_eq_left hk

/-- Actual time-start and label marginals for an arbitrary finite
transition system. k=0 means the first (forced) transition has occurred. -/
def runMass (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):ℝ:=
  marginals (fun l=> runStartRow (timeTag N l) (P l)) u (k+1) (i,n)

lemma runMass_nonneg (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0≤ u a) (hP:∀k,RowStochastic (P k)) (k:ℕ) (i:Fin (N+1)) (n:I):
    0≤ runMass N P u k i n:=
  marginals_nonneg _ u hu (fun l=> runStartRow_stochastic _ (hP l)) _ _

lemma runMass_mass (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hum:∑a,u a=1) (k:ℕ):
    (∑i:Fin (N+1),∑n:I,runMass N P u k i n)=1:=by
  rw [←Fintype.sum_prod_type (fun a:Fin (N+1)×I=> runMass N P u k a.1 a.2)]
  exact (marginals_mass _ u (fun l=> runStartRow_stochastic _ (hP l)) (k+1)).trans hum

lemma runMass_succ (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):
    runMass N P u (k+1) i n=
      ∑a:Fin (N+1)×I,runMass N P u k a.1 a.2*runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n):=rfl

/-- New runs cannot be born retroactively. A fixed already-present
start/label mass only loses its off-diagonal transitions. -/
lemma runMass_retain (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    {k:ℕ} (hk:k< N) {i:Fin (N+1)} (hi:i.val≤ k) (n:I):
    runMass N P u (k+1) i n=runMass N P u k i n*P (k+1) n n:=by
  rw [runMass_succ,sum_eq_single (i,n)]
  · simp [runStartRow]
  · intro a _ ha
    have hrow:runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n)=0:=by
      by_cases hna:n=a.2
      · have hia:i≠a.1:=fun H=> ha (Prod.ext H.symm hna.symm)
        simp [runStartRow,hna,hia]
      · have hit:i≠timeTag N (k+1):=by
          intro H
          have hv:=congrArg Fin.val H
          rw [timeTag_val (by omega)] at hv
          omega
        simp [runStartRow,hna,hit]
    rw [hrow,mul_zero]
  · simp

lemma runMass_future_zero (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0< a.1.val→ u a=0):
    ∀k≤ N,∀i:Fin (N+1),k< i.val→∀n,runMass N P u k i n=0:=by
  intro k
  induction k with
  | zero=>
    intro _ i hi n
    unfold runMass marginals rowPush
    apply sum_eq_zero
    intro a ha
    by_cases h:a.1.val=0
    · have hrow:runStartRow (timeTag N 0) (P 0) a (i,n)=0:=by
        by_cases hn:n=a.2
        · have H:i≠a.1:=by intro H;have hv:=congrArg Fin.val H;omega
          simp [runStartRow,hn,H]
        · have H:i≠timeTag N 0:=by
            intro H
            have hv:=congrArg Fin.val H
            rw [timeTag_val (Nat.zero_le _)] at hv
            omega
          simp [runStartRow,hn,H]
      rw [hrow,mul_zero]
    · rw [marginals,hu a (by omega),zero_mul]
  | succ k ih=>
    intro hk i hi n
    rw [runMass_succ]
    apply sum_eq_zero
    intro a ha
    by_cases h:k< a.1.val
    · rw [ih (by omega) a.1 h a.2,zero_mul]
    · have hrow:runStartRow (timeTag N (k+1)) (P (k+1)) a (i,n)=0:=by
        by_cases hn:n=a.2
        · have H:i≠a.1:=by intro H;have hv:=congrArg Fin.val H;omega
          simp [runStartRow,hn,H]
        · have H:i≠timeTag N (k+1):=by
            intro H
            have hv:=congrArg Fin.val H
            rw [timeTag_val hk] at hv
            omega
          simp [runStartRow,hn,H]
      rw [hrow,mul_zero]

/-- Terminal completion of a run: its mass drops only at a genuine
label replacement, and the last unfinished run is closed at N. -/
def completionMass (N:ℕ) (b:ℕ→ Fin (N+1)→ I→ℝ) (k:ℕ) (i:Fin (N+1)) (n:I):ℝ:=
  if i.val≤ k then if k=N then b k i n else b k i n-b (k+1) i n else 0

lemma runMass_completion_nonneg (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0≤ u a) (hP:∀k,RowStochastic (P k))
    {k:ℕ} (hk:k≤ N) (i:Fin (N+1)) (n:I):
    0≤ completionMass N (runMass N P u) k i n:=by
  unfold completionMass
  split_ifs with hi he
  · exact runMass_nonneg N P u hu hP _ _ _
  · rw [runMass_retain N P u (lt_of_le_of_ne hk he) hi]
    apply sub_nonneg.mpr
    have Hp:P (k+1) n n≤1:=(single_le_sum (fun j _=>(hP (k+1)).1 n j) (mem_univ n)).trans_eq ((hP (k+1)).2 n)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left Hp (runMass_nonneg N P u hu hP k i n)
  · exact le_rfl

/-- An already-existing run's remaining completion mass telescopes
exactly to its current marginal. This removes any need to enumerate
or differentiate complete histories. -/
theorem completionMass_tail (N:ℕ) (b:ℕ→ Fin (N+1)→ I→ℝ) {l:ℕ}
    (hl:l≤ N) (i:Fin (N+1)) (hi:i.val≤ l) (n:I):
    (∑k∈Icc l N,completionMass N b k i n)=b l i n:=by
  cases N with
  | zero=>
    have h:l=0:=by omega
    subst l
    simp [completionMass,hi]
  | succ N=>
    rw [sum_Icc_succ_top hl]
    have H:∀k∈Icc l N,completionMass (N+1) b k i n=b k i n-b (k+1) i n:=by
      intro k hk
      have hk':=mem_Icc.mp hk
      unfold completionMass
      rw [if_pos (hi.trans hk'.1),if_neg (by omega)]
    rw [sum_congr rfl H,completionMass,if_pos (hi.trans hl),if_pos rfl]
    have he:Icc l N=Ico l (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
    rw [he]
    simp_rw [show ∀k,b k i n-b (k+1) i n=-(b (k+1) i n-b k i n) by intro k;ring,
      sum_neg_distrib]
    rw [sum_Ico_sub (fun k=>b k i n) hl]
    ring

/-- At each specified time t, the total completion mass of runs
covering t is exactly one (one such run in every actual history).
This is recovered solely by the genuine start marginals. -/
theorem completionMass_cover (N:ℕ) (P:ℕ→ I→ I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hu:∀a,0< a.1.val→ u a=0) (hum:∑a,u a=1)
    {t:ℕ} (ht:t≤ N):
    (∑i:Fin (N+1),∑n:I,if i.val≤ t then ∑k∈Icc t N,completionMass N (runMass N P u) k i n else 0)=1:=by
  have H:∀i:Fin (N+1),∀n:I,(if i.val≤ t then ∑k∈Icc t N,completionMass N (runMass N P u) k i n else 0)=runMass N P u t i n:=by
    intro i n
    by_cases hi:i.val≤ t
    · rw [if_pos hi,completionMass_tail N _ ht i hi]
    · rw [if_neg hi,runMass_future_zero N P u hu t ht i (by omega)]
  simp_rw [H]
  exact runMass_mass N P u hP hum t

end
end R17
