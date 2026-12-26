import Directional.ActualSelectionSeparation
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d k:ℕ}

def avoidBand (h g:Form (EVec d)) (η a:ℝ) (T:Finset (EVec d)):Prop:=
  ∃ u∈T,η*|a|/16 ≤ |g u/h u-a|

/-- Compact finite-intersection extension of the *simultaneous* selection.
The only remaining topological prerequisite is the separately stated
odd-sphere zero principle for its actual dimension. -/
theorem simultaneous_selection_of_oddZero
    (h:Fin k→Form (EVec d)) (H:Set (Finset (EVec d)))
    (hH:∀ T∈H, T.Nonempty ∧ Submodule.span ℝ (↑T:Set (EVec d))=⊤)
    (hh:∀ i T,T∈H→∀ u∈T,h i u≠0) {η:ℝ}(hη:0<η)
    (hNo:∀ i T0 T1,T0∈H→T1∈H→∀ g:Form (EVec d),
        (∀ u∈T0,|g u/h i u-0| ≤ η)→(∀ u∈T1,|g u/h i u-1| ≤ η)→False)
    (hBU:OddSphereZero d k):
    ∃ g:Form (EVec d),g≠0∧∀ i T,T∈H→∀ a:ℝ,a≠0→avoidBand (h i) g η a T:=by
  classical
  let I:=Fin k×{T:Finset (EVec d)//T∈H}×{a:ℝ//a≠0}
  let K:I→Set (EVec d):=fun p=>{v|∃ u∈p.2.1.val,η*|p.2.2.val|/16 ≤ |quotientBy (h p.1) v u-p.2.2.val|}
  have hcl:∀ p:I,IsClosed (K p):=by
    intro p
    have he:K p=⋃ u∈p.2.1.val,{v:EVec d|η*|p.2.2.val|/16 ≤ |quotientBy (h p.1) v u-p.2.2.val|}:=by ext v;simp [K]
    rw [he]
    exact isClosed_biUnion_finset (fun u _=>isClosed_le continuous_const
      (((continuous_id.inner continuous_const).div_const (h p.1 u)).sub continuous_const).abs)
  have hF:∀ J:Finset I,(sphere (0:EVec d) 1∩⋂ p∈J,K p).Nonempty:=by
    intro J
    by_cases hJ:J.Nonempty
    · let U:Finset (Finset (EVec d)):=J.image (fun p=>p.2.1.val)
      have hU:∀ T∈U,T∈H:=by
        intro T ht
        obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp ht
        exact p.2.1.property
      have hUn:U.Nonempty:=hJ.image _
      have hN:0<U.card:=Finset.card_pos.mpr hUn
      let e:Fin U.card≃↑U:=(Finset.equivFin U).symm
      let A:SelectionFamily d U.card:=
        ⟨fun i=>(e i).val,fun i=>(hH _ (hU _ (e i).property)).1,
          fun i=>(hH _ (hU _ (e i).property)).2⟩
      have hA:∀ i j u,u∈A.witnesses j→h i u≠0:=by
        intro i j u hu;exact hh i _ (hU _ (e j).property) u hu
      have hANo:∀ i:Fin k,∀ j l:Fin U.card,∀ g:Form (EVec d),
        (∀ u∈A.witnesses j,|g u/h i u-0| ≤ η)→(∀ u∈A.witnesses l,|g u/h i u-1| ≤ η)→False:=
        fun i j l=>hNo i _ _ (hU _ (e j).property) (hU _ (e l).property)
      obtain ⟨v,hv,hvA⟩:=finite_simultaneous_selection_of_oddZero A hN h hA hη hANo hBU
      refine ⟨v,by simpa [mem_sphere,dist_zero_right] using hv,?_⟩
      apply mem_iInter.mpr;intro p
      apply mem_iInter.mpr;intro hp
      have ht:p.2.1.val∈U:=Finset.mem_image.mpr ⟨p,hp,rfl⟩
      let j:Fin U.card:=e.symm ⟨p.2.1.val,ht⟩
      have he:A.witnesses j=p.2.1.val:=congrArg Subtype.val (e.apply_symm_apply ⟨p.2.1.val,ht⟩)
      have H0:=hvA p.1 j p.2.2.val p.2.2.property
      rw [he] at H0
      exact H0
    · have he:J=∅:=Finset.not_nonempty_iff_eq_empty.mp hJ
      obtain ⟨v,hv,_⟩:=hBU (fun _=>0) continuous_const (by simp)
      refine ⟨v,by simpa [mem_sphere,dist_zero_right] using hv,?_⟩
      simp [he]
  obtain ⟨v,hv,hvK⟩:=(isCompact_sphere (0:EVec d) 1).inter_iInter_nonempty K hcl hF
  let g:Form (EVec d):=(innerSL ℝ v).toLinearMap
  have hvn:‖v‖=1:=by simpa [mem_sphere,dist_zero_right] using hv
  have hgn:g≠0:=by
    intro he
    have H0:=LinearMap.congr_fun he v
    change ⟪v,v⟫_ℝ=0 at H0
    rw [real_inner_self_eq_norm_sq,hvn] at H0
    norm_num at H0
  refine ⟨g,hgn,?_⟩
  intro i T ht a ha
  let p:I:=(i,⟨T,ht⟩,⟨a,ha⟩)
  exact mem_iInter.mp hvK p

/-- A width-r positive interval is covered by uniformly many forbidden
relative windows, including all endpoints. -/
lemma positive_annulus_windows {η r:ℝ}(hη:0<η)(hr:0<r) (N:ℕ)
    (hN:0<N)(hNη:128/η ≤ (N:ℝ)):
    ∃ c:Fin N→ℝ,(∀ i,0<c i) ∧ ∀ x∈Icc r (2*r),∃ i,|x-c i| < η * |c i|/16:=by
  let c:Fin N→ℝ:=fun i=>refinedMid (r/2) (3*r/2) N i
  have hNreal:0<(N:ℝ):=by exact_mod_cast hN
  have hci:∀ i,r≤c i:=by
    intro i
    have H:=(refinedMid_bounds (by linarith:0<r/2) i (i:=3*r/2)).1
    dsimp [c]
    linarith
  refine ⟨c,fun i=>hr.trans_le (hci i),?_⟩
  intro x hx
  have hx':|x-3*r/2| ≤ r/2:=abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨i,hi⟩:=refinedMid_cover (by linarith:0<r/2) hN hx'
  refine ⟨i,hi.trans_lt ?_⟩
  rw [abs_of_pos (hr.trans_le (hci i))]
  have H:128≤(N:ℝ)*η:=(div_le_iff₀ hη).mp hNη
  have H1:r/2/(N:ℝ)≤η*r/256:=by
    apply (div_le_iff₀ hNreal).mpr
    nlinarith [mul_le_mul_of_nonneg_left H hr.le]
  exact H1.trans_lt (by nlinarith [hη,hr,hci i,mul_le_mul_of_nonneg_left (hci i) hη.le])

lemma annulus_windows {η r:ℝ}(hη:0<η)(hr:0<r) (N:ℕ)
    (hN:0<N)(hNη:128/η ≤ (N:ℝ)):
    ∃ c:Fin (N+N)→ℝ,(∀ i,c i≠0) ∧ ∀ x:ℝ,r≤ |x|→|x| ≤2*r→
      ∃ i,|x-c i| < η * |c i|/16:=by
  obtain ⟨c,hc,hcov⟩:=positive_annulus_windows hη hr N hN hNη
  let C:Fin (N+N)→ℝ:=Fin.addCases c (fun i=> -c i)
  refine ⟨C,?_ ,?_⟩
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j;simpa [C] using (hc j).ne'
    · intro j;simpa only [C,Fin.addCases_right,neg_ne_zero] using (hc j).ne'
  intro x hxr hxR
  obtain ⟨i,hi⟩:=hcov |x| ⟨hxr,hxR⟩
  by_cases hx:0≤x
  · refine ⟨Fin.castAdd N i,?_⟩
    simpa [C,abs_of_nonneg hx] using hi
  · refine ⟨Fin.natAdd N i,?_⟩
    rw [abs_of_neg (lt_of_not_ge hx)] at hi
    have he:|-x-c i|=|x-(-c i)|:=by rw [show -x-c i=-(x-(-c i)) by ring,abs_neg]
    simpa only [C,Fin.addCases_right,he,abs_neg] using hi

end
end Directional
