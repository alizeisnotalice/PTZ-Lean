import Gilbert.CrossPolytope
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
set_option maxHeartbeats 1800000

/-- Actual star with one incoming edge (index zero) and equal-mass outgoing
edges (successor indices). Defined independently of its optimality. -/
def equalCentralNetwork {d k:ℕ} (hk:0<k) (e:Fin k→Space d) (u:Space d)
    (unit:∀ i,‖e i‖=1)(inj:Function.Injective e)(hu:‖u‖=1)(sep:∀ i,e i≠-u):Network d :=
  let F:=sourceStar e (fun _=>1) (fun _=>by norm_num) unit inj
  F.append (-u) 0 k (by
    intro E;have h:=norm_neg u;rw [E,norm_zero,hu] at h;norm_num at h)
    (Nat.cast_pos.mpr hk)
    (by
      intro i h
      rcases h with h|h
      · have hh:=norm_neg u;rw [←h.1,show F.tail i=0 from rfl,norm_zero,hu] at hh;norm_num at hh
      · exact sep i h.2)

theorem equalCentralNetwork_optimal_iff {d k:ℕ} (hk:0<k) (e:Fin k→Space d)(u:Space d)
    (unit:∀ i,‖e i‖=1)(inj:Function.Injective e)(hu:‖u‖=1)(sep:∀ i,e i≠-u)
    {p:ℝ}(hp:0<p)(hp':p<1)
    (bal:∑ i,e i=(k:ℝ)^p • u):
    (equalCentralNetwork hk e u unit inj hu sep).IsOptimal p ↔
      ∀ I:Finset (Fin k),‖∑ i∈I,e i‖≤(I.card:ℝ)^p := by
  let G:=equalCentralNetwork hk e u unit inj hu sep
  let F:=sourceStar e (fun _=>1) (fun _=>by norm_num) unit inj
  have tail (i:Fin k):G.tail i.succ=0:=rfl
  have head (i:Fin k):G.head i.succ=e i:=rfl
  have mass (i:Fin k):G.mass i.succ=1:=rfl
  have nz (i:Fin k):e i≠0:=by
    intro eq;have H:=unit i;rw [eq,norm_zero] at H;norm_num at H
  constructor
  · intro opt I
    let lift:Fin k↪Fin G.n:=⟨Fin.succ,Fin.succ_injective _⟩
    have D:=G.split_weighted p opt 0 (I.map lift)
    rw [Finset.sum_map,Finset.sum_map] at D
    have w (i:Fin k):G.mass (lift i)^p • G.outward 0 (lift i)=e i:=by
      change G.mass i.succ^p • G.outward 0 i.succ=e i
      simp [Network.outward,tail,head,mass,unit,Real.one_rpow]
    have m (i:Fin k):G.signedIn 0 (lift i)= -1:=by
      change G.signedIn 0 i.succ= -1
      simp [Network.signedIn,tail,head,mass,nz]
    simp only [Function.Embedding.coeFn_mk,w,m,Finset.sum_const,nsmul_eq_mul,mul_neg,mul_one,abs_neg] at D
    simpa only [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) I.card)] using D
  · intro test
    obtain ⟨H,j,op,bd,_,_,_,cost,_,_,_⟩:=centralStar_optimal e (fun _=>1) u
      (fun _=>by norm_num) unit inj hu sep hk hp hp' (by simpa using bal) (by simpa using test)
    have eqBd:G.boundary=Network.sinkBoundary (-u) e (fun _=>1):=by
      dsimp only [G,equalCentralNetwork]
      rw [Network.append_boundary,sourceStar_boundary]
      simpa using sink_move_boundary e (fun _=>1) (-u)
    have eqCost:G.cost p=(k:ℝ)+(k:ℝ)^p:=by
      dsimp only [G,equalCentralNetwork]
      rw [Network.append_cost,sourceStar_cost]
      simp [hu]
    have eqCostH:H.cost p=(k:ℝ)+(k:ℝ)^p:=by simpa using cost
    intro N b
    rw [eqCost,←eqCostH]
    exact op N (b.trans (eqBd.trans bd.symm))
end GS
