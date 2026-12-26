import R324.ActualRadialContinuum
namespace R324
open MeasureTheory Set Filter Finset Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {E:Type*}[NormedAddCommGroup E]

/-- Actual infinite-jump obstruction: if a jump of fixed positive size
can always be found after each positive start, every finite count is
realized by an ordered sample. -/
theorem allPositiveJumpCount_eq_top_of_far (a:ℝ→E)(lam:ℝ)
    (h:∀R:ℝ,0<R→∃u v:ℝ,R≤u∧u<v∧lam<‖a v-a u‖):
    allPositiveJumpCount a lam=⊤:=by
  let next:(R:{r:ℝ // 0<r})→ℝ×ℝ:=fun R=>(Classical.choose (h R R.prop),Classical.choose (Classical.choose_spec (h R R.prop)))
  have hNext:∀R:{r:ℝ // 0<r},R.val≤(next R).1∧(next R).1<(next R).2∧lam<‖a (next R).2-a (next R).1‖:=
    fun R=>Classical.choose_spec (Classical.choose_spec (h R R.prop))
  let seq:ℕ→{p:ℝ×ℝ // 0<p.2}:=Nat.rec
    ⟨next ⟨1,by norm_num⟩,lt_of_lt_of_le (by norm_num:0<(1:ℝ))
      ((hNext ⟨1,by norm_num⟩).1.trans (hNext ⟨1,by norm_num⟩).2.1.le)⟩
    (fun _ p=>⟨next ⟨p.val.2,p.prop⟩,lt_of_lt_of_le p.prop
      ((hNext ⟨p.val.2,p.prop⟩).1.trans (hNext ⟨p.val.2,p.prop⟩).2.1.le)⟩)
  let u:=fun k=>(seq k).val.1
  let v:=fun k=>(seq k).val.2
  have hUV:∀k,0<u k∧u k<v k∧lam<‖a (v k)-a (u k)‖:=by
    intro k
    cases k with
    | zero=>
      have hs:=hNext ⟨1,by norm_num⟩
      exact ⟨lt_of_lt_of_le (by norm_num:0<(1:ℝ)) hs.1,hs.2⟩
    | succ k=>
      have hs:=hNext ⟨(seq k).val.2,(seq k).prop⟩
      exact ⟨lt_of_lt_of_le (seq k).prop hs.1,hs.2⟩
  have hStep:∀k,v k≤u (k+1):=fun k=>(hNext ⟨(seq k).val.2,(seq k).prop⟩).1
  let r:ℕ→ℝ:=fun k=>if k%2=0 then u (k/2) else v (k/2)
  have hEven:∀k,r (2*k)=u k:=by
    intro k
    have h1:(2*k)%2=0:=by omega
    have h2:2*k/2=k:=by omega
    simp [r,h1,h2]
  have hOdd:∀k,r (2*k+1)=v k:=by
    intro k
    have h1:(2*k+1)%2=1:=by omega
    have h2:(2*k+1)/2=k:=by omega
    simp [r,h1,h2]
  have hPos:∀k,0<r k:=by
    intro k
    unfold r
    split_ifs
    · exact (hUV _).1
    · exact (hUV _).1.trans (hUV _).2.1
  have hMono:Monotone r:=by
    apply monotone_nat_of_le_succ
    intro k
    by_cases he:k%2=0
    · have hk:k=2*(k/2):=by omega
      conv_lhs=>rw [hk,hEven]
      conv_rhs=>rw [show k+1=2*(k/2)+1 by omega,hOdd]
      exact (hUV _).2.1.le
    · have hk:k=2*(k/2)+1:=by omega
      conv_lhs=>rw [hk,hOdd]
      conv_rhs=>rw [show k+1=2*(k/2+1) by omega,hEven]
      exact hStep _
  have hN:∀m:ℕ,(m+1:ℝ≥0∞)≤allPositiveJumpCount a lam:=by
    intro m
    let R:PositiveSample (2*m+1):=⟨fun i=>r i.val,fun i j hij=>hMono (show i.val≤j.val from hij),fun i=>hPos i.val⟩
    let e:Time m→Interval (2*m+1):=fun i=>(⟨2*i.val,by have hi:=i.isLt;omega⟩,⟨2*i.val+1,by have hi:=i.isLt;omega⟩)
    have he:Function.Injective e:=by
      intro i j he
      have hh:=congrArg (fun p:Interval (2*m+1)=>p.1.val) he
      apply Fin.ext
      change 2*i.val=2*j.val at hh
      omega
    let S:=Finset.univ.image e
    have hS:FiniteJumpFamily (fun i=>a (R.val i)) lam S:=by
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro p hp
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
        change 2*i.val<2*i.val+1
        omega
      · intro p hp t ht hne
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
        obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ht
        have hij:i≠j:=fun hh=>hne (congrArg e hh)
        have hV:i.val≠j.val:=fun hh=>hij (Fin.ext hh)
        change 2*i.val+1≤2*j.val∨2*j.val+1≤2*i.val
        omega
      · intro p hp
        obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
        change lam<‖a (r (2*i.val+1))-a (r (2*i.val))‖
        rw [hOdd,hEven]
        exact (hUV i.val).2.2
    have hCard:S.card=m+1:=by unfold S;rw [Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]
    have hc:=finiteJumpCount_ge hS
    rw [hCard] at hc
    refine (show (m+1:ℝ≥0∞)≤(finiteJumpCount (fun i=>a (R.val i)) lam:ℝ≥0∞) by exact_mod_cast hc).trans ?_
    unfold allPositiveJumpCount
    exact le_iSup_of_le (2*m+1) (le_iSup (fun r:PositiveSample (2*m+1)=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) R)
  have hi:⨆m:ℕ,(m:ℝ≥0∞)=⊤:=ENNReal.iSup_natCast
  apply top_unique
  rw [←hi]
  exact iSup_le fun m=> (show (m:ℝ≥0∞) ≤ m+1 from le_self_add).trans (hN m)

lemma allPositiveJumpCount_inv_le (a:ℝ→E)(lam:ℝ):
    allPositiveJumpCount (fun r=>a r⁻¹) lam≤allPositiveJumpCount a lam:=by
  unfold allPositiveJumpCount
  apply iSup_le
  intro N
  apply iSup_le
  intro r
  let s:PositiveSample N:=⟨fun i=>(r.val i.rev)⁻¹,fun i j hij=>inv_anti₀ (r.prop.2 _) (r.prop.1 (Fin.rev_le_rev.mpr hij)),
    fun i=>inv_pos.mpr (r.prop.2 _)⟩
  have h:=finiteJumpCount_reverse_eq (fun i:Time N=>a (s.val i)) lam
  have he:∀i:Time N,s.val i.rev=(r.val i)⁻¹:=fun i=>by unfold s;simp
  simp_rw [he] at h
  change (finiteJumpCount (fun i=>a (r.val i)⁻¹) lam:ℝ≥0∞)≤_
  rw [h]
  exact le_iSup_of_le N (le_iSup (fun r:PositiveSample N=>(finiteJumpCount (fun i=>a (r.val i)) lam:ℝ≥0∞)) s)

theorem actual_finite_jumps_cauchy_atTop (a:ℝ→E)(h:∀lam>0,allPositiveJumpCount a lam≠⊤):
    Cauchy (Filter.map a atTop):=by
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,?_⟩
  intro ε hε
  have hR:∃R:ℝ,0<R∧∀u v:ℝ,R≤u→R≤v→dist (a u) (a v)<ε:=by
    by_contra! hn
    have hb:∀R:ℝ,0<R→∃u v:ℝ,R≤u∧u<v∧ε/2<‖a v-a u‖:=by
      intro R hR
      obtain ⟨u,v,hu,hv,h1⟩:=hn R hR
      have hh:ε/2<‖a v-a u‖:=by rw [norm_sub_rev,←dist_eq_norm];linarith
      have hne:u≠v:=by intro he;rw [he,dist_self] at h1;linarith
      rcases lt_or_gt_of_ne hne with huv|hvu
      · exact ⟨u,v,hu,huv,hh⟩
      · exact ⟨v,u,hv,hvu,by simpa only [norm_sub_rev] using hh⟩
    exact h (ε/2) (by positivity) (allPositiveJumpCount_eq_top_of_far a (ε/2) hb)
  obtain ⟨R,hR,hB⟩:=hR
  refine ⟨a '' Set.Ici R,?_ ,?_⟩
  · change a ⁻¹' (a '' Set.Ici R)∈(atTop:Filter ℝ)
    exact Filter.mem_of_superset (Ici_mem_atTop R) (fun t ht=>⟨t,ht,rfl⟩)
  · intro p hp q hq
    obtain ⟨u,hu,rfl⟩:=hp
    obtain ⟨v,hv,rfl⟩:=hq
    exact hB u v hu hv

theorem actual_finite_jumps_limits [CompleteSpace E](a:ℝ→E)(h:∀lam>0,allPositiveJumpCount a lam≠⊤):
    ∃L0 Linf:E,Tendsto a (𝓝[>] (0:ℝ)) (𝓝 L0)∧Tendsto a atTop (𝓝 Linf):=by
  obtain ⟨Linf,hInf⟩:=cauchy_map_iff_exists_tendsto.mp (actual_finite_jumps_cauchy_atTop a h)
  have hInv:∀lam>0,allPositiveJumpCount (fun r=>a r⁻¹) lam≠⊤:=fun lam hlam=>
    ne_top_of_le_ne_top (h lam hlam) (allPositiveJumpCount_inv_le a lam)
  obtain ⟨L0,h0⟩:=cauchy_map_iff_exists_tendsto.mp (actual_finite_jumps_cauchy_atTop _ hInv)
  refine ⟨L0,Linf,?_ ,hInf⟩
  have hR:=h0.comp tendsto_inv_nhdsGT_zero
  simpa only [Function.comp_def,inv_inv] using hR
end
end R324
