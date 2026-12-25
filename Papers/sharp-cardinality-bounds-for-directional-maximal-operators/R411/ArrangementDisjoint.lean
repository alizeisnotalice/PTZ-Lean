import R411.ArrangementPositive
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

lemma erase_average {S:Finset (Face a c C)}{r:Face a c C}(h:Chain a c C S)
    (rt:IsTop a c C S r)(hn:(S.erase r).Nonempty)
    (w:Face a c C→ℝ)(wp:∀ i∈S,0<w i)(ws:∑ i∈S,w i=1):
    ∃ t:ℝ,0<t ∧ t=1-w r ∧ ∑ i∈S.erase r,w i/t=1 ∧
      (∀ i∈S.erase r,0<w i/t) ∧
      (let y := ∑ i∈S.erase r,(w i/t)•center a c C i;
        y∈closedFace a c r.val ∧ strictBelow (signVector a c y) r.val ∧
        ∑ i∈S,w i•center a c C i=center a c C r+t•(y-center a c C r)):=by
  obtain ⟨t,tp,te,hz⟩:=weighted_erase a c C rt.1 hn w wp ws
  have wsum:∑ i∈S.erase r,w i=t:=by
    have H:=Finset.sum_erase_add _ w rt.1
    rw [ws] at H;linarith
  have p:∀ i∈S.erase r,0<w i/t:=fun i hi=>div_pos (wp i (Finset.mem_erase.mp hi).2) tp
  have s: ∑ i∈S.erase r,w i/t=1:=by rw [←Finset.sum_div,wsum,div_self tp.ne']
  obtain ⟨l,ltop⟩:=exists_top a c C (chain_subset a c C h (Finset.erase_subset _ _)) hn
  let y:=∑ i∈S.erase r,(w i/t)•center a c C i
  have E:y∈exactFace a c l.val:=weighted_top_exact a c C ltop (fun i=>w i/t) p s
  have sb:strictBelow l.val r.val:=erase_top_proper a c C rt ltop.1
  refine ⟨t,tp,te,s,p,closedFace_subset a c sb.1 (exact_mem_closed a c E),?_,hz _ rfl⟩
  change signVector a c y=l.val at E
  rw [E];exact sb

/-- Strictly positive barycentric representations in two equally long
chains identify the chain. Radial exit uniqueness and induction remove
the common top stratum. -/
theorem chain_positive_unique {S T:Finset (Face a c C)}(hS:Chain a c C S)(hT:Chain a c C T)
    (cs:S.card=T.card)(v w:Face a c C→ℝ)(vp:∀ i∈S,0<v i)(wp:∀ i∈T,0<w i)
    (vs:∑ i∈S,v i=1)(ws:∑ i∈T,w i=1)
    (eq:∑ i∈S,v i•center a c C i=∑ i∈T,w i•center a c C i):S=T:=by
  have H(n:ℕ): ∀ S T:Finset (Face a c C),S.card=n→T.card=n→
      Chain a c C S→Chain a c C T→∀ v w:Face a c C→ℝ,(∀ i∈S,0<v i)→(∀ i∈T,0<w i)→
      (∑ i∈S,v i=1)→(∑ i∈T,w i=1)→
      (∑ i∈S,v i•center a c C i=∑ i∈T,w i•center a c C i)→S=T:=by
    induction n using Nat.strong_induction_on with
    | h n IH=>
      intro S T sN tN hS hT v w vp wp vs ws eq
      have sNe:S.Nonempty:=by by_contra! hh;rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at vs;norm_num at vs
      have tNe:T.Nonempty:=by by_contra! hh;rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.sum_empty] at ws;norm_num at ws
      obtain ⟨r,rt⟩:=exists_top a c C hS sNe
      obtain ⟨q,qt⟩:=exists_top a c C hT tNe
      have e₁:=weighted_top_exact a c C rt v vp vs
      have e₂:=weighted_top_exact a c C qt w wp ws
      change signVector a c _=r.val at e₁
      change signVector a c _=q.val at e₂
      have rq:r=q:=Subtype.ext (e₁.symm.trans ((congrArg (signVector a c) eq).trans e₂))
      subst q
      by_cases one:n=1
      · have s:S={r}:=Finset.card_eq_one.mp (sN.trans one) |>.choose_spec.trans (by
          have e: r=(Finset.card_eq_one.mp (sN.trans one)).choose:=Finset.mem_singleton.mp ((Finset.card_eq_one.mp (sN.trans one)).choose_spec ▸ rt.1)
          rw [e])
        have t:T={r}:=Finset.card_eq_one.mp (tN.trans one) |>.choose_spec.trans (by
          have e: r=(Finset.card_eq_one.mp (tN.trans one)).choose:=Finset.mem_singleton.mp ((Finset.card_eq_one.mp (tN.trans one)).choose_spec ▸ qt.1)
          rw [e])
        exact s.trans t.symm
      have sc:0<n:=by rw [←sN];exact Finset.card_pos.mpr sNe
      have smallS:(S.erase r).card=n-1:=by rw [Finset.card_erase_of_mem rt.1,sN]
      have smallT:(T.erase r).card=n-1:=by rw [Finset.card_erase_of_mem qt.1,tN]
      have sn:(S.erase r).Nonempty:=Finset.card_pos.mp (by omega)
      have tn:(T.erase r).Nonempty:=Finset.card_pos.mp (by omega)
      obtain ⟨α,αp,_,vsum,vpos,ymem,yproper,ey⟩:=erase_average a c C hS rt sn v vp vs
      obtain ⟨β,βp,_,wsum,wpos,zmem,zproper,ez⟩:=erase_average a c C hT qt tn w wp ws
      let u:=center a c C r
      let x:=∑ i∈S,v i•center a c C i
      let y:=∑ i∈S.erase r,(v i/α)•center a c C i
      let z:=∑ i∈T.erase r,(w i/β)•center a c C i
      change x=u+α•(y-u) at ey
      change _=u+β•(z-u) at ez
      have exz:x=u+β•(z-u):=eq.trans ez
      have yRay:y=u+α⁻¹•(x-u):=by
        rw [ey,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ αp.ne',one_smul];abel
      have zRay:z=u+β⁻¹•(x-u):=by
        rw [exz,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ βp.ne',one_smul];abel
      change y∈closedFace a c r.val at ymem
      change z∈closedFace a c r.val at zmem
      change strictBelow (signVector a c y) r.val at yproper
      change strictBelow (signVector a c z) r.val at zproper
      have E:=radial_exit_unique a c (center_exact a c C r) (inv_pos.mpr αp) (inv_pos.mpr βp)
        (yRay ▸ ymem) (zRay ▸ zmem) (yRay ▸ yproper) (zRay ▸ zproper)
      have same:y=z:=by rw [yRay,zRay,E]
      have eraseEq:=IH (n-1) (by omega) (S.erase r) (T.erase r) smallS smallT
        (chain_subset a c C hS (Finset.erase_subset _ _))
        (chain_subset a c C hT (Finset.erase_subset _ _))
        (fun i=>v i/α) (fun i=>w i/β) vpos wpos vsum wsum same
      rw [←Finset.insert_erase rt.1,←Finset.insert_erase qt.1,eraseEq]
  exact H S.card S T rfl cs.symm hS hT v w vp wp vs ws eq

end
end R411.Arrangement
