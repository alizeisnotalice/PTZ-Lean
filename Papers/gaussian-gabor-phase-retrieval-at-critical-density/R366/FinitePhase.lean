import R366.PhaseClassification
import R366.BoundaryIdentity
namespace R366
open Set Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

/-- Same finite total sum and unchanged outside a finite set. The
witness is an actual finitely supported perturbation of total zero. -/
def FiniteChange (c d:Z2→ℂ) : Prop :=
  ∃ S:Finset Z2,(∀ k∉S,d k=c k) ∧ (∑ k∈S,d k)=∑ k∈S,c k

lemma finiteChange_delta {c d:Z2→ℂ} (h:FiniteChange c d) :
    ∃ S:Finset Z2,(∀ k∉S,d k-c k=0) ∧ ∑ k∈S,(d k-c k)=0 := by
  obtain ⟨S,hs,hEq⟩:=h
  exact ⟨S,fun k hk=>sub_eq_zero.mpr (hs k hk),by rw [Finset.sum_sub_distrib,hEq,sub_self]⟩

lemma finiteChange_mul {c d:Z2→ℂ} (w:ℂ) (h:FiniteChange c d) :
    FiniteChange (fun k=>w*c k) (fun k=>w*d k) := by
  obtain ⟨S,hs,hEq⟩:=h
  exact ⟨S,fun k hk=>congrArg (fun z=>w*z) (hs k hk),by rw [←Finset.mul_sum,←Finset.mul_sum,hEq]⟩

lemma norm_dominant_transfer {c d:Z2→ℂ} {j:Z2} (h:∀ k,‖d k‖=‖c k‖) :
    DominantAt d j↔DominantAt c j := by
  unfold DominantAt
  simp_rw [h]

lemma dominantAt_scalar_iff {c:Z2→ℂ} {j:Z2} {a:ℂ} (ha:a≠0) :
    DominantAt (fun k=>a*c k) j↔DominantAt c j := by
  have hp:0 < ‖a‖:=norm_pos_iff.mpr ha
  constructor
  · rintro ⟨hs,hEq⟩
    have hS:Summable (fun k:{k:Z2//k≠j}=>‖a‖*‖c k‖) := by simpa only [norm_mul] using hs
    have hC : Summable (fun k:{k:Z2//k≠j}=>‖c k‖) := by
      apply hS.mul_left ‖a‖⁻¹ |>.congr
      intro k
      rw [←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
    refine ⟨hC,?_⟩
    simp only [norm_mul,tsum_mul_left] at hEq
    exact mul_left_cancel₀ hp.ne' hEq
  · rintro ⟨hs,hEq⟩
    exact ⟨by simpa only [norm_mul] using hs.mul_left ‖a‖,by simp only [norm_mul,tsum_mul_left,hEq]⟩

lemma finiteSupport_pair_sum {c:Z2→ℂ} {i j:Z2} (hij:i≠j)
    (hz:∀ k,k≠i→k≠j→c k=0) (hbd:SatisfiesBoundaryIdentity c) :
    c i+c j=0 := by
  let S:Finset Z2:={i,j}
  have hS:∀ k∉S,c k=0:=by
    intro k hk
    exact hz k (fun H=>hk (by simp [S,H])) (fun H=>hk (by simp [S,H]))
  have hs:Summable (fun k=>‖c k‖):=summable_of_ne_finset_zero (s:=S) (fun k hk=>by simp [hS k hk])
  have H:=tsum_eq_zero_of_boundary_of_summable hs hbd
  rw [tsum_eq_sum hS] at H
  simpa [S,hij] using H

/-- The noncollinear-pair perturbation is realized by an actual finite
replacement and cannot be a common phase because the boundary identity
forces a third unchanged nonzero coefficient. -/
theorem noncollinear_finiteChange {c:Z2→ℂ} (hbd:SatisfiesBoundaryIdentity c)
    {i j:Z2} (hNC:Noncollinear (c i) (c j)) :
    ∃ d:Z2→ℂ,FiniteChange c d ∧ (∀ k,‖d k‖=‖c k‖) ∧ ¬PhaseEquiv c d := by
  have hij:i≠j := by
    intro h
    subst j
    apply hNC
    rw [Complex.star_def,Complex.mul_conj]
    simp
  have hThird:∃ k:Z2,k≠i ∧ k≠j ∧ c k≠0 := by
    by_contra! H
    exact hNC.add_ne_zero (finiteSupport_pair_sum hij H hbd)
  obtain ⟨k,hki,hkj,hk⟩:=hThird
  let uv:=reflectPair (c i) (c j)
  let d:=Function.update (Function.update c i uv.1) j uv.2
  have hdi:d i=uv.1:=by simp [d,hij]
  have hdj:d j=uv.2:=by simp [d]
  have hOther (l:Z2) (hi:l≠i) (hj:l≠j):d l=c l:=by simp [d,hi,hj]
  refine ⟨d,⟨{i,j},?_,?_⟩,?_,?_⟩
  · intro l hl
    exact hOther l (fun he=>hl (by simp [he])) (fun he=>hl (by simp [he]))
  · simpa [hij,hdi,hdj] using reflectPair_sum hNC.add_ne_zero
  · intro l
    by_cases hi:l=i
    · subst l;rw [hdi];exact reflectPair_norm_fst hNC.add_ne_zero
    by_cases hj:l=j
    · subst l;rw [hdj];exact reflectPair_norm_snd hNC.add_ne_zero
    rw [hOther l hi hj]
  · rintro ⟨w,hw,he⟩
    have Hk:=congrFun he k
    change d k=w*c k at Hk
    rw [hOther k hki hkj] at Hk
    have hw1:w=1 := mul_right_cancel₀ hk (by simpa using Hk.symm)
    have Hi:=congrFun he i
    change d i=w*c i at Hi
    rw [hdi,hw1,one_mul] at Hi
    exact reflectPair_ne_fst hNC Hi

lemma eq_real_of_im_zero {z:ℂ} (h:z.im=0) : z=(z.re:ℂ) := by
  apply Complex.ext <;> simp [h]

lemma realSeq_two_signs {c:Z2→ℂ} (hr:∀ k,(c k).im=0) (hbd:SatisfiesBoundaryIdentity c)
    (hc:c≠0) : (∃ k,0 < (c k).re) ∧ (∃ k,(c k).re < 0) := by
  classical
  constructor
  · by_contra! H
    apply hc
    apply no_nonzero_single_ray (ω:=(-1:ℂ)) (by norm_num) _ hbd
    intro k
    refine ⟨-(c k).re,by linarith [H k],?_⟩
    rw [eq_real_of_im_zero (hr k)]
    push_cast
    simp
  · by_contra! H
    apply hc
    apply no_nonzero_single_ray (ω:=(1:ℂ)) (by norm_num) _ hbd
    intro k
    exact ⟨(c k).re,H k,by rw [mul_one];exact eq_real_of_im_zero (hr k)⟩

lemma realSeq_two_each {c:Z2→ℂ} (hr:∀ k,(c k).im=0) (hbd:SatisfiesBoundaryIdentity c)
    (hc:c≠0) (hNo:∀ j,¬DominantAt c j) :
    ∃ i j k l:Z2,i≠j ∧ k≠l ∧ 0 < (c i).re ∧ 0 < (c j).re ∧ (c k).re < 0 ∧ (c l).re < 0 := by
  classical
  obtain ⟨⟨i,hi⟩,⟨k,hk⟩⟩:=realSeq_two_signs hr hbd hc
  have hp:∃ j,j≠i ∧ 0 < (c j).re := by
    by_contra! H
    apply hNo i
    exact dominantAt_of_single_positive_of_boundary ⟨_,hi,eq_real_of_im_zero (hr i)⟩
      (fun j hj=>⟨-(c j).re,by linarith [H j hj],by rw [eq_real_of_im_zero (hr j)];push_cast;simp⟩) hbd
  have hn:∃ l,l≠k ∧ (c l).re < 0 := by
    by_contra! H
    let d(n:Z2):ℂ:=(-1)*c n
    have hd:SatisfiesBoundaryIdentity d:=hbd.smul (-1)
    have hD: DominantAt d k := by
      apply dominantAt_of_single_positive_of_boundary _ _ hd
      · refine ⟨-(c k).re,by linarith,?_⟩
        dsimp[d];rw [eq_real_of_im_zero (hr k)];push_cast;simp
      · intro l hl
        refine ⟨(c l).re,H l hl,?_⟩
        dsimp[d];rw [eq_real_of_im_zero (hr l)];simp
    exact hNo k ((norm_dominant_transfer (c:=c) (d:=d) (fun n=>by simp [d])).mp hD)
  obtain ⟨j,hji,hj⟩:=hp
  obtain ⟨l,hlk,hl⟩:=hn
  exact ⟨i,j,k,l,hji.symm,hlk.symm,hi,hj,hk,hl⟩

lemma noncollinear_phase {c d:Z2→ℂ} (h:PhaseEquiv c d) (i j:Z2) :
    Noncollinear (d i) (d j)↔Noncollinear (c i) (c j) := by
  obtain ⟨w,hw,rfl⟩:=h
  unfold Noncollinear
  simp only [Pi.smul_apply,smul_eq_mul,star_mul']
  have H : w*star w=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hw];norm_num
  rw [show w*c i*(star w*star (c j))=(w*star w)*(c i*star (c j)) by ring,H,one_mul]

/-- The four-entry perturbation is genuinely noncollinear: the first
two entries have positive real resultant and nonzero opposite
imaginary parts. -/
theorem realSeq_finiteChange {c:Z2→ℂ} (hr:∀ k,(c k).im=0) (hbd:SatisfiesBoundaryIdentity c)
    (hc:c≠0) (hNo:∀ j,¬DominantAt c j) :
    ∃ d:Z2→ℂ,FiniteChange c d ∧ (∀ k,‖d k‖=‖c k‖) ∧ ¬PhaseEquiv c d := by
  obtain ⟨i,j,k,l,hij,hkl,hi,hj,hk,hl⟩:=realSeq_two_each hr hbd hc hNo
  have hik:i≠k:=by intro H;rw [H] at hi;linarith
  have hil:i≠l:=by intro H;rw [H] at hi;linarith
  have hjk:j≠k:=by intro H;rw [H] at hj;linarith
  have hjl:j≠l:=by intro H;rw [H] at hj;linarith
  let A:ℝ:=(c i).re
  let B:ℝ:=(c j).re
  let C:ℝ:=-(c k).re
  let D:ℝ:=-(c l).re
  have hA:0 < A:=hi
  have hB:0 < B:=hj
  have hC:0 < C:=neg_pos.mpr hk
  have hD:0 < D:=neg_pos.mpr hl
  let δ:=min (min A B) (min C D)
  have hδ:0 < δ:=lt_min (lt_min hA hB) (lt_min hC hD)
  have hδA:δ ≤ A:=(min_le_left _ _).trans (min_le_left _ _)
  have hδB:δ ≤ B:=(min_le_left _ _).trans (min_le_right _ _)
  have hδC:δ ≤ C:=(min_le_right _ _).trans (min_le_left _ _)
  have hδD:δ ≤ D:=(min_le_right _ _).trans (min_le_right _ _)
  let s:=A+B-δ
  let t:=C+D-δ
  have hs:0 < s:=by dsimp[s];linarith
  have hs1:|A-B| < s:=by dsimp[s];rw [abs_lt];constructor<;>linarith
  have hs2:s < A+B:=by dsimp[s];linarith
  have ht1:|C-D| < t:=by dsimp[t];rw [abs_lt];constructor<;>linarith
  have ht2:t < C+D:=by dsimp[t];linarith
  let z:=splitPair A B s
  let w:=splitPair C D t
  have hz: z.1+z.2=(s:ℂ):=splitPair_sum _ _ _
  have hw:w.1+w.2=(t:ℂ):=splitPair_sum _ _ _
  have hzim:0 < z.1.im:=splitPair_im_fst_pos hs1 hs2
  have hNC:Noncollinear z.1 z.2 := by
    intro H
    have He: z.1.re+z.2.re=s:=by simpa using congrArg Complex.re hz
    have Hi: z.1.im+z.2.im=0:=by simpa using congrArg Complex.im hz
    unfold Noncollinear at *
    rw [Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im] at H
    have Hp:=mul_pos hs hzim
    nlinarith [congrArg (fun a:ℝ=>a*z.1.im) He,congrArg (fun a:ℝ=>a*z.1.re) Hi]
  let d:=Function.update (Function.update (Function.update (Function.update c i z.1) j z.2) k (-w.1)) l (-w.2)
  have hdi:d i=z.1:=by simp [d,hij,hik,hil]
  have hdj:d j=z.2:=by simp [d,hjk,hjl]
  have hdk:d k=-w.1:=by simp [d,hkl]
  have hdl:d l=-w.2:=by simp [d]
  have hOther (n:Z2) (hi:n≠i) (hj:n≠j) (hk:n≠k) (hl:n≠l):d n=c n:=by simp [d,hi,hj,hk,hl]
  have hci:c i=(A:ℂ):=eq_real_of_im_zero (hr i)
  have hcj:c j=(B:ℂ):=eq_real_of_im_zero (hr j)
  have hck:c k=-(C:ℂ):=by dsimp[C];push_cast;simpa using eq_real_of_im_zero (hr k)
  have hcl:c l=-(D:ℂ):=by dsimp[D];push_cast;simpa using eq_real_of_im_zero (hr l)
  refine ⟨d,⟨{i,j,k,l},?_,?_⟩,?_,?_⟩
  · intro n hn
    exact hOther n (fun he=>hn (by simp [he])) (fun he=>hn (by simp [he])) (fun he=>hn (by simp [he])) (fun he=>hn (by simp [he]))
  · simp [hij,hik,hil,hjk,hjl,hkl,hdi,hdj,hdk,hdl,hci,hcj,hck,hcl]
    calc z.1+(z.2+(-w.1+-w.2)) = (z.1+z.2)-(w.1+w.2) := by ring
      _ = (A:ℂ)+((B:ℂ)+(-(C:ℂ)+-(D:ℂ))) := by rw [hz,hw];dsimp[s,t];push_cast;ring
  · intro n
    by_cases h:n=i
    · subst n;rw [hdi,hci,splitPair_norm_fst hA hs1 hs2,Complex.norm_real,Real.norm_of_nonneg hA.le]
    by_cases h':n=j
    · subst n;rw [hdj,hcj,splitPair_norm_snd hB hs1 hs2,Complex.norm_real,Real.norm_of_nonneg hB.le]
    by_cases h'':n=k
    · subst n;rw [hdk,hck,norm_neg,norm_neg,splitPair_norm_fst hC ht1 ht2,Complex.norm_real,Real.norm_of_nonneg hC.le]
    by_cases h''':n=l
    · subst n;rw [hdl,hcl,norm_neg,norm_neg,splitPair_norm_snd hD ht1 ht2,Complex.norm_real,Real.norm_of_nonneg hD.le]
    rw [hOther n h h' h'' h''']
  · intro hph
    have H:Noncollinear (d i) (d j):=by rw [hdi,hdj];exact hNC
    have H0:Noncollinear (c i) (c j):=(noncollinear_phase hph i j).mp H
    apply H0
    rw [hci,hcj]
    simp [Complex.star_def,←Complex.ofReal_mul]

/-- Exact finite replacement dichotomy for every sequence satisfying the
actual Abel identity, including sequences not absolutely summable. -/
theorem boundary_finiteChange {c:Z2→ℂ} (hbd:SatisfiesBoundaryIdentity c) (hc:c≠0)
    (hNo:∀ j,¬DominantAt c j) :
    ∃ d:Z2→ℂ,FiniteChange c d ∧ (∀ k,‖d k‖=‖c k‖) ∧ ¬PhaseEquiv c d := by
  by_cases H:∃ i j,Noncollinear (c i) (c j)
  · obtain ⟨i,j,h⟩:=H
    exact noncollinear_finiteChange hbd h
  · push_neg at H
    obtain ⟨i,hi⟩:∃ i,c i≠0:=by
      by_contra! H;exact hc (funext H)
    let a:ℂ:=(c i)⁻¹
    have ha:a≠0:=inv_ne_zero hi
    let e(k:Z2):ℂ:=a*c k
    have hreal (k:Z2):(e k).im=0 := by
      have H0:(c k*star (c i)).im=0:=not_not.mp (H k i)
      rw [Complex.star_def] at H0
      change ((c i)⁻¹*c k).im=0
      rw [mul_comm,←div_eq_mul_inv,Complex.div_im]
      rw [Complex.mul_im,Complex.conj_im,Complex.conj_re] at H0
      rw [←sub_div,show (c k).im*(c i).re-(c k).re*(c i).im=0 by linarith,zero_div]
    have he:e≠0 := by
      intro Hz
      have H0:=congrFun Hz i
      change a*c i=0 at H0
      exact (mul_ne_zero ha hi) H0
    have hNo' (j:Z2):¬DominantAt e j:=fun h=>hNo j ((dominantAt_scalar_iff ha).mp h)
    obtain ⟨g,hg,hmod,hnot⟩:=realSeq_finiteChange hreal (hbd.smul a) he hNo'
    let d(k:Z2):ℂ:=a⁻¹*g k
    have hce:(fun k=>a⁻¹*e k)=c:=by funext k;dsimp[e];rw [←mul_assoc,inv_mul_cancel₀ ha,one_mul]
    refine ⟨d,?_,?_,?_⟩
    · have :=finiteChange_mul a⁻¹ hg
      rw [hce] at this
      exact this
    · intro k
      have He:=congrFun hce k
      change a⁻¹*e k=c k at He
      rw [←He,show d k=a⁻¹*g k from rfl,norm_mul,norm_mul,hmod k]
    · rintro ⟨w,hw,h⟩
      apply hnot
      refine ⟨w,hw,?_⟩
      funext k
      have Hk:=congrFun h k
      change a⁻¹*g k=w*c k at Hk
      have HH:=congrArg (fun x:ℂ=>a*x) Hk
      simp only [←mul_assoc,mul_inv_cancel₀ ha,one_mul] at HH
      change g k=w*(a*c k)
      rw [HH]
      ring

end
end R366
