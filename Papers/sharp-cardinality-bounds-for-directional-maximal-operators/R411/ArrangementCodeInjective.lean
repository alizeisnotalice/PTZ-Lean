import R411.ArrangementBasisCode
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))(wall:Finset (Fin F))

def signs (S:FullChain a c C):Fin d→Bool :=
  fun i=>decide ((atRank a c C S i.castSucc).val (selected a c C wall S i)=some true)

def code (S:FullChain a c C):(Fin d↪Fin F)×(Fin d→Bool):=(tuple a c C wall S,signs a c C wall S)

lemma same_entry_sign {S T:FullChain a c C}(eq:code a c C wall S=code a c C wall T)(i:Fin d):
    (atRank a c C S i.castSucc).val (selected a c C wall S i)=
      (atRank a c C T i.castSucc).val (selected a c C wall T i):=by
  have e:=congrArg (fun z=>z.2 i) eq
  change decide ((atRank a c C S i.castSucc).val (selected a c C wall S i)=some true)=
    decide ((atRank a c C T i.castSucc).val (selected a c C wall T i)=some true) at e
  have nS:=(selected_enters a c C wall S i).2
  have nT:=(selected_enters a c C wall T i).2
  cases hS:(atRank a c C S i.castSucc).val (selected a c C wall S i) <;>
    cases hT:(atRank a c C T i.castSucc).val (selected a c C wall T i)
  all_goals try exact False.elim (nS hS)
  all_goals try exact False.elim (nT hT)
  case some.some b b' =>
    cases b <;> cases b' <;> simp_all

lemma sign_pos_mul {r x:ℝ}(rp:0<r):sign (r*x)=sign x:=by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [sign_neg.mpr (mul_neg_of_pos_of_neg rp h),sign_neg.mpr h]
  · simp [h,sign_none.mpr rfl]
  · rw [sign_pos.mpr (mul_pos rp h),sign_pos.mpr h]

lemma same_nonzero_ratio {u v:ℝ}(same:sign u=sign v)(nz:u≠0):∃ t:ℝ,0<t ∧ v=t*u:=by
  have nv:v≠0:=fun h=>nz (sign_none.mp (same.trans (sign_none.mpr h)))
  refine ⟨v/u,?_,by field_simp⟩
  rcases lt_or_gt_of_ne nz with neg|pos
  · exact div_pos_of_neg_of_neg (sign_neg.mp (same.symm.trans (sign_neg.mpr neg))) neg
  · exact div_pos (sign_pos.mp (same.symm.trans (sign_pos.mpr pos))) pos

/-- One reverse flag step: the common next face and equal normal span at
the preceding face, with one newly active normal and its common sign,
force all preceding signs to agree. -/
lemma same_step {S T:FullChain a c C}(eq:code a c C wall S=code a c C wall T)
    (i:Fin d)(H:atRank a c C S i.succ=atRank a c C T i.succ):
    atRank a c C S i.castSucc=atRank a c C T i.castSucc:=by
  let r:=atRank a c C S i.castSucc
  let s:=atRank a c C T i.castSucc
  let h:=atRank a c C S i.succ
  let j:=selected a c C wall S i
  let V:=normalSpan a r.val
  let x:=center a c C r
  let y:=center a c C s
  let z:=center a c C h
  have tuples:=congrArg Prod.fst eq
  have idx:j=selected a c C wall T i:=congrArg (fun f:Fin d↪Fin F=>f i) tuples
  have spans:V=normalSpan a s.val:=selected_same_spans a c C wall tuples i.castSucc
  have bS:below h.val r.val:=atRank_below a c C S (Fin.castSucc_lt_succ i).le
  have bT:below h.val s.val:=by dsimp[h,s];rw [H];exact atRank_below a c C T (Fin.castSucc_lt_succ i).le
  have hx:=center_exact a c C r
  have hy:=center_exact a c C s
  have hz:=center_exact a c C h
  have xz:=diff_orthogonal a c (center_closed a c C r) (closedFace_subset a c bS (center_closed a c C h))
  have yz:=diff_orthogonal a c (center_closed a c C s) (closedFace_subset a c bT (center_closed a c C h))
  change z-x∈Vᗮ at xz
  change z-y∈(normalSpan a s.val)ᗮ at yz
  rw [←spans] at yz
  have xne:value a c j x≠0:=fun e=>(selected_enters a c C wall S i).2 ((exactFace_zero a c hx j).1 e)
  have signSame:sign (value a c j x)=sign (value a c j y):=by
    have e:=same_entry_sign a c C wall eq i
    rw [←idx] at e
    exact (congrFun hx j).trans (e.trans (congrFun hy j).symm)
  obtain ⟨t,tp,te⟩:=same_nonzero_ratio signSame xne
  have jz:value a c j z=0:=(exactFace_zero a c hz j).2 (selected_enters a c C wall S i).1
  apply Subtype.ext
  funext l
  by_cases zero:h.val l=none
  · have M:a l∈normalSpan a h.val:=Submodule.subset_span ⟨l,zero,rfl⟩
    rw [show normalSpan a h.val=V⊔ℝ∙a j from enters_span_step a c C S i (selected_enters a c C wall S i)] at M
    obtain ⟨v,hv,w,hw,E⟩:=Submodule.mem_sup.mp M
    obtain ⟨b,rfl⟩:=Submodule.mem_span_singleton.mp hw
    have vx:inner ℝ v (z-x)=0:=((Submodule.mem_orthogonal _ _).mp xz) v hv
    have vy:inner ℝ v (z-y)=0:=((Submodule.mem_orthogonal _ _).mp yz) v hv
    have lz:value a c l z=0:=(exactFace_zero a c hz l).2 zero
    have eval (X:DVec d) (hV:inner ℝ v (z-X)=0):
        value a c l X=b*value a c j X:=by
      have eq:inner ℝ (a l) (z-X)=b*inner ℝ (a j) (z-X):=by rw [←E,inner_add_left,real_inner_smul_left,hV,zero_add]
      rw [inner_sub_right,inner_sub_right] at eq
      unfold value at *
      have K:=congrArg (fun t:ℝ=>b*t) jz
      change b*(c j+inner ℝ (a j) z)=b*0 at K
      nlinarith only [eq,lz,K]
    have e1:=eval x vx; have e2:=eval y vy
    change r.val l=s.val l
    rw [←congrFun hx l,←congrFun hy l]
    change sign (value a c l x)=sign (value a c l y)
    rw [e1,e2,te,mul_left_comm,sign_pos_mul tp]
  · change r.val l=s.val l
    exact ((bS l).resolve_left zero).symm.trans ((bT l).resolve_left zero)

theorem code_injective:Function.Injective (code a c C wall):=by
  intro S T eq
  have tupleEq:=congrArg Prod.fst eq
  have vertEq:atRank a c C S (Fin.last d)=atRank a c C T (Fin.last d):=by
    obtain ⟨z,hz,uniq⟩:=selected_vertex_unique a c C wall S
    let x:=center a c C (atRank a c C S (Fin.last d))
    let y:=center a c C (atRank a c C T (Fin.last d))
    have z₁:x=z:=uniq _ (selected_vertex_zero a c C wall S)
    have z₂:y=z:=uniq _ (by change ∀ i:Fin d,value a c (tuple a c C wall S i) y=0;change tuple a c C wall S=tuple a c C wall T at tupleEq;rw [tupleEq];exact selected_vertex_zero a c C wall T)
    apply Subtype.ext
    have eS:signVector a c x=(atRank a c C S (Fin.last d)).val:=center_exact a c C _
    have eT:signVector a c y=(atRank a c C T (Fin.last d)).val:=center_exact a c C _
    exact eS.symm.trans ((congrArg (signVector a c) (z₁.trans z₂.symm)).trans eT)
  have all (i:Fin (d+1)):atRank a c C S i=atRank a c C T i:=by
    induction i using Fin.reverseInduction with
    | last=>exact vertEq
    | cast i ih=>exact same_step a c C wall eq i ih
  apply Subtype.ext
  have E:=congrArg Set.range (funext all)
  rw [atRank_all,atRank_all] at E
  exact Finset.coe_inj.mp E
end
end R411.Arrangement
