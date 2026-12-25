import Gilbert.GlobalCalibration
import Gilbert.Split
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {d k : ℕ}
def sourceStar (e : Fin k → Space d) (m : Fin k → ℝ) (mpos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) : Network d where
  n := k
  tail _ := 0
  head := e
  mass := m
  positive := mpos
  loopless i h := by have := unit i; rw [←h,norm_zero] at this; norm_num at this
  simple i j h := by rcases h with h|h; exact inj h.2; exact inj (h.2.trans h.1)

theorem sourceStar_boundary (e : Fin k → Space d) (m : Fin k→ℝ) (pos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) :
    (sourceStar e m pos unit inj).boundary = Network.sinkBoundary 0 e m := by
  simp only [sourceStar,Network.boundary,Network.sinkBoundary,smul_sub,Finsupp.smul_single,smul_eq_mul,mul_one]

theorem sourceStar_cost (e : Fin k → Space d) (m : Fin k→ℝ) (pos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (p : ℝ) :
    (sourceStar e m pos unit inj).cost p = ∑ i,m i^p := by simp [sourceStar,Network.cost,unit]

theorem sourceStar_optimal (e : Fin k→Space d) (m : Fin k→ℝ) (mpos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (hk : 0<k)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) :
    (sourceStar e m mpos unit inj).IsOptimal p := by
  intro G B
  rw [sourceStar_boundary e m mpos unit inj] at B
  rw [sourceStar_cost]
  have sep (i : Fin k) : e i≠0 := by intro h; have := unit i; rw [h,norm_zero] at this; norm_num at this
  simpa only [sub_zero,real_inner_self_eq_norm_sq,unit,one_pow,mul_one] using
    global_calibration G 0 e e m hk mpos sep hp hp' B test

theorem sink_move_boundary (e : Fin k→Space d) (m : Fin k→ℝ) (z : Space d) :
    Network.sinkBoundary 0 e m + Network.deltaMove z 0 (∑ i,m i) = Network.sinkBoundary z e m := by
  classical
  ext y
  rw [Finsupp.add_apply,sinkBoundary_eval,Network.deltaMove,Finsupp.sub_apply,Finsupp.single_apply,
    Finsupp.single_apply,sinkBoundary_eval]
  by_cases h : (0:Space d)=y <;> by_cases h' : z=y <;> simp [h,h'] <;> ring

theorem centralStar_optimal (e : Fin k→Space d) (m : Fin k→ℝ) (u : Space d) (mpos : ∀ i, 0 < m i)
    (unit : ∀ i, ‖e i‖=1) (inj : Function.Injective e) (hu : ‖u‖=1) (sep : ∀ i,e i≠-u) (hk : 0<k)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (bal : ∑ i,m i^p • e i = (∑ i,m i)^p • u)
    (test : ∀ I : Finset (Fin k), ‖∑ i ∈ I,m i^p • e i‖ ≤ (∑ i ∈ I,m i)^p) :
    ∃ (G : Network d) (j : Fin G.n), G.IsOptimal p ∧ G.boundary=Network.sinkBoundary (-u) e m ∧
      G.tail j = -u ∧ G.head j=0 ∧ G.n=k+1 ∧ G.cost p=(∑ i,m i^p)+(∑ i,m i)^p ∧
      G.degree 0=k+1 ∧ G.outgoingMasses 0=Finset.univ.image m ∧
      (2≤k → G.IsSingleSourceStar (-u) 0) := by
  classical
  let F := sourceStar e m mpos unit inj
  have up : -u ≠ 0 := by intro h; have hh : u=0 := neg_eq_zero.mp h; rw [hh,norm_zero] at hu; norm_num at hu
  have mass : 0<∑ i,m i := Finset.sum_pos' (fun i _ => (mpos i).le) ⟨⟨0,hk⟩,Finset.mem_univ _,mpos _⟩
  have fresh : F.noEdge (-u) 0 := by
    intro j h; rcases h with h|h
    · exact up h.1.symm
    · exact sep j h.2
  let G := F.append (-u) 0 (∑ i,m i) up mass fresh
  have bound : G.boundary=Network.sinkBoundary (-u) e m := by
    rw [show G.boundary=F.boundary+Network.deltaMove (-u) 0 (∑ i,m i) from F.append_boundary _ _ _ up mass fresh,
      sourceStar_boundary]
    exact sink_move_boundary _ _ _
  have cost : G.cost p = (∑ i,m i^p)+(∑ i,m i)^p := by
    rw [show G.cost p= F.cost p+(∑ i,m i)^p*‖0-(-u)‖ from F.append_cost _ _ _ p up mass fresh]
    simp only [sourceStar_cost,zero_sub,neg_neg,hu,mul_one,F]
  have e₀ (i : Fin k) : e i ≠ 0 := by intro eq; have E := unit i; rw [eq,norm_zero] at E; norm_num at E
  have all (j : Fin (k+1)) : (G.tail j = -u ∧ G.head j=0) ∨ (G.tail j=0 ∧ G.head j ≠ -u) :=
    Fin.cases (Or.inl ⟨rfl,rfl⟩) (fun i => Or.inr ⟨rfl,sep i⟩) j
  have deg : G.degree 0=k+1 := by
    unfold Network.degree
    have un : (Finset.univ.filter fun j : Fin G.n => G.tail j=0 ∨ G.head j=0)=Finset.univ := by
      apply Finset.filter_true_of_mem
      intro j _; rcases all j with q|q; exact .inr q.2; exact .inl q.1
    rw [un,Finset.card_univ,Fintype.card_fin]; rfl
  have masses : G.outgoingMasses 0=Finset.univ.image m := by
    classical
    ext a
    simp only [Network.outgoingMasses,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,tail,ma⟩
      obtain rfl|⟨i,rfl⟩ := Fin.eq_zero_or_eq_succ j
      · exact False.elim (up tail)
      · exact ⟨i,ma⟩
    · rintro ⟨i,rfl⟩; exact ⟨i.succ,rfl,rfl⟩
  have source : G.IsOnlySource (-u) := by
    constructor
    · rw [bound,sinkBoundary_eval]; simpa [sep] using mass
    · intro x hx; rw [bound,sinkBoundary_eval,if_neg hx.symm,sub_zero]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> first | exact (mpos _).le | exact le_rfl
  have branch (h : 2≤k) : G.IsBranch 0 := by
    refine ⟨?_, by rw [deg]; omega⟩
    rw [bound,sinkBoundary_eval]; simp [e₀,up]
  refine ⟨G,(0:Fin (k+1)),?_,bound,rfl,rfl,rfl,cost,deg,masses,
    fun h => ⟨source,branch h,up,⟨(0:Fin (k+1)),rfl,rfl⟩,all⟩⟩
  intro H B; rw [cost]
  have h := global_calibration H (-u) e e m hk mpos sep hp hp' (B.trans bound) test
  apply le_trans _ h
  rw [show (∑ i,m i^p*⟪e i,e i-(-u)⟫) = (∑ i,m i^p)+⟪∑ i,m i^p • e i,u⟫ from by
    simp only [sub_neg_eq_add,inner_add_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_add,mul_one,
      Finset.sum_add_distrib,sum_inner,real_inner_smul_left]]
  rw [bal,real_inner_smul_left,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]
end GS
