import Directional.ActualScalarConverse
namespace Directional
open Set Finset
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma scalarTree_nonempty {η:ℝ}{n:ℕ}{U:Set ℝ}(h:ScalarTree η n U):U.Nonempty:=
  (scalarTree_iff_projective η 0 U).mpr (((scalarTree_iff_projective η n U).mp h).truncate (Nat.zero_le _))
lemma scalarTree_mono {η:ℝ}{n:ℕ}{U V:Set ℝ}(h:ScalarTree η n U)(hUV:U⊆V):ScalarTree η n V:=
  (scalarTree_iff_projective η n V).mpr (((scalarTree_iff_projective η n U).mp h).mono (image_mono hUV))

lemma annulus_band_general (a r M:ℝ)(hr:0<r)(N:ℕ)(hM:M≤(2:ℝ)^N):
    ∃ j:Fin (N+2)→ℤ,{x|r≤ |x-a|∧|x-a|≤M*r}⊆⋃ i,annulus a (j i):=by
  obtain ⟨j,hj⟩:=exists_mem_Ico_zpow hr (show (1:ℝ)< 2 by norm_num)
  refine ⟨fun i=>j+i.val,?_⟩
  intro x hx
  have hxne:x≠a:=by intro he;have H:=hx.1;rw [he,sub_self,abs_zero] at H;linarith
  obtain ⟨k,hk⟩:=annulus_exists a x hxne
  have hlo:j≤k:=by
    by_contra! h
    have H:(2:ℝ)^(k+1)≤ 2^j:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans (hj.1.trans hx.1))) hk.2
  have hM0:0≤M:=by
    by_contra! h
    have H:=mul_neg_of_neg_of_pos h hr
    linarith [hx.2,abs_nonneg (x-a)]
  have hu:M*r<(2:ℝ)^(j+(N:ℤ)+1):=by
    calc
      M*r≤(2:ℝ)^N*r:=mul_le_mul_of_nonneg_right hM hr.le
      _<(2:ℝ)^N*2^(j+1):=mul_lt_mul_of_pos_left hj.2 (by positivity)
      _=_:=by rw [←zpow_natCast,←zpow_add₀ (by norm_num)];congr 1;omega
  have hhi:k≤j+(N:ℤ)+1:=by
    by_contra! h
    have H:(2:ℝ)^(j+(N:ℤ)+1)≤ 2^k:=zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact (not_lt_of_ge (H.trans hk.1)) (hx.2.trans_lt hu)
  let i:Fin (N+2):=⟨Int.toNat (k-j),by omega⟩
  have he:j+(i.val:ℤ)=k:=by dsimp [i];omega
  exact mem_iUnion.mpr ⟨i,by change x∈annulus a (j+(i.val:ℤ));rw [he];exact hk⟩

lemma scalar_annular_part_weight {η:ℝ}(hη:0<η)(hη1:η<1/2)(N K:ℕ)
    (hN:(1+2*η)/(1-2*η)≤(2:ℝ)^N)(a:ℝ)(P:Set ℝ)
    (hP:∀ j:ℤ,scalarWeight η (P∩annulus a j)≤(K:ℕ∞)):
    scalarWeight η P≤(((N+2)*K+1:ℕ):ℕ∞):=by
  apply scalarWeight_le_iff.mpr
  rintro ⟨α,β,h0,h1⟩
  have hα:α≠0:=by
    intro he
    obtain ⟨u,hu⟩:=scalarTree_nonempty h0
    obtain ⟨v,hv⟩:=scalarTree_nonempty h1
    have H0:=abs_le.mp hu.2
    have H1:=abs_le.mp hv.2
    rw [he,zero_mul,zero_add,sub_zero] at H0
    rw [he,zero_mul,zero_add] at H1
    linarith
  let c0:ℝ:= -β/α
  let c1:ℝ:=(1-β)/α
  have hc:|c1-c0|=1/|α|:=by
    rw [show c1-c0=1/α by dsimp [c1,c0];field_simp <;> ring,abs_div,abs_one]
  have hSep:1/(2 * |α|)≤ max |c0-a| |c1-a|:=by
    have H:|c1-c0|≤ |c1-a|+|c0-a|:=by
      rw [show c1-c0=(c1-a)+(a-c0) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm a c0])
    rw [hc] at H
    have H0:|c1-a|+|c0-a|≤ 2*max |c0-a| |c1-a|:=by
      linarith [le_max_left |c0-a| |c1-a|,le_max_right |c0-a| |c1-a|]
    calc
      _=(1/|α|)/2:=by ring
      _≤_:=by linarith
  have child (i:ℝ)(ci:ℝ)(hci:ci=(i-β)/α)
      (hFar:1/(2 * |α|)≤ |ci-a|):
      ¬ScalarTree η ((N+2)*K) (scalarBand α β η i P):=by
    let D:= |ci-a|
    have hD:0<D:=(by positivity:0<1/(2 * |α|)).trans_le hFar
    let r:ℝ:=(1-2*η)*D
    have hr:0<r:=mul_pos (by linarith) hD
    let M:ℝ:=(1+2*η)/(1-2*η)
    obtain ⟨js,hjs⟩:=annulus_band_general a r M hr N hN
    have hC:scalarBand α β η i P⊆⋃ l:Fin (N+2),P∩annulus a (js l):=by
      intro u hu
      have hWidth:|u-ci|≤η/|α|:=by
        have he:α*(u-ci)=α*u+β-i:=by rw [hci];field_simp <;> ring
        have H:=hu.2
        rw [←he,abs_mul] at H
        exact (le_div_iff₀ (abs_pos.mpr hα)).mpr (by simpa [mul_comm] using H)
      have hWidth':|u-ci|≤ 2*η*D:=by
        apply hWidth.trans
        have H:=mul_le_mul_of_nonneg_left hFar (show 0≤ 2*η by positivity)
        have he:2*η*(1/(2 * |α|))=η/|α|:=by ring
        rwa [he] at H
      have hL:D≤ |ci-u|+|u-a|:=by
        dsimp [D];rw [show ci-a=(ci-u)+(u-a) by ring]
        exact abs_add_le _ _
      have hUp:|u-a|≤ |u-ci|+D:=by
        dsimp [D];rw [show u-a=(u-ci)+(ci-a) by ring];exact abs_add_le _ _
      rw [abs_sub_comm ci u] at hL
      have hR:r≤ |u-a|:=by dsimp [r];nlinarith
      have hM:|u-a|≤M*r:=by
        have he:M*r=(1+2*η)*D:=by dsimp [M,r];field_simp [show 1-2*η≠0 by linarith];ring
        rw [he];nlinarith
      obtain ⟨l,hl⟩:=mem_iUnion.mp (hjs ⟨hR,hM⟩)
      exact mem_iUnion.mpr ⟨l,hu.1,hl⟩
    have hWeight:scalarWeight η (scalarBand α β η i P)≤(((N+2)*K:ℕ):ℕ∞):=
      (scalarWeight_mono hC).trans (scalarWeight_finiteUnion η K (N+2) (fun l=>P∩annulus a (js l)) (fun l=>hP _))
    exact scalarWeight_le_iff.mp hWeight
  rcases le_total |c0-a| |c1-a| with hh|hh
  · rw [max_eq_right hh] at hSep
    exact child 1 c1 rfl hSep h1
  · rw [max_eq_left hh] at hSep
    exact child 0 c0 (by dsimp [c0];ring) hSep h0

theorem actual_annOrder_scalar_bound {η:ℝ}(hη:0<η)(hη1:η<1/2):
    ∀ q K:ℕ,∃ m:ℕ,∀ U:Set ℝ,AnnOrder q K U→scalarWeight η U≤(m:ℕ∞):=by
  obtain ⟨N,hN⟩:=exists_nat_ge ((1+2*η)/(1-2*η))
  have hNat:(N:ℝ)≤(2:ℝ)^N:=by exact_mod_cast (Nat.le_of_lt N.lt_two_pow_self)
  have hPow:(1+2*η)/(1-2*η)≤(2:ℝ)^N:=hN.trans hNat
  intro q K
  induction q with
  |zero=>
    refine ⟨K,?_⟩
    intro U hU
    exact (scalarWeight_finite hη1 (encard_le_coe_iff.mp hU).1).trans hU
  |succ q ih=>
    obtain ⟨m,hm⟩:=ih
    refine ⟨K*((N+2)*m+1),?_⟩
    intro U hU
    obtain ⟨P,a,hSP,hP⟩:=hU
    exact (scalarWeight_mono hSP).trans
      (scalarWeight_finiteUnion η ((N+2)*m+1) K P (fun i=>
        scalar_annular_part_weight hη hη1 N m hPow (a i) (P i) (fun j=>hm _ (hP i j))))
end
end Directional
