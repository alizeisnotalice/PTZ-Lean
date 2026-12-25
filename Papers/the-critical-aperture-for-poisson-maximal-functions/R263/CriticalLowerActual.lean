import R263.AnnulusEnergyLower
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def criticalT0 (p:ℝ):ℝ := max 4 (2/(p-1))
def criticalA0 (p:ℝ):ℝ := √((p-1)/2)
def criticalB (p:ℝ):ℝ := criticalA0 p/((1+p)*96*Real.pi)
def criticalK (p:ℝ):ℝ := criticalB p*exp (-20)/16
def criticalC (p:ℝ):ℝ := criticalK p*(1/32:ℝ)^(1/p)

lemma criticalA0_pos {p:ℝ} (hp:1<p):0 < criticalA0 p := Real.sqrt_pos.mpr (by linarith)
lemma criticalB_pos {p:ℝ} (hp:1<p):0 < criticalB p := by
  unfold criticalB
  have h:=criticalA0_pos hp
  have h1:0<1+p:=by linarith
  positivity
lemma criticalK_pos {p:ℝ} (hp:1<p):0 < criticalK p := by
  unfold criticalK
  have h:=criticalB_pos hp
  positivity
lemma criticalC_pos {p:ℝ} (hp:1<p):0 < criticalC p := by
  unfold criticalC
  exact mul_pos (criticalK_pos hp) (Real.rpow_pos_of_pos (by norm_num) _)

lemma critical_alpha_range {p α T:ℝ} (hp:1<p) (hα:0≤α) (hT:criticalT0 p≤T)
    (hδ:|p-1-α^2| *T≤1):
    criticalA0 p≤α ∧ α^2≤p := by
  have hT4:4≤T:=(le_max_left _ _).trans hT
  have hT2:2/(p-1)≤T:=(le_max_right _ _).trans hT
  have hT0:0<T:=by linarith
  have hp1:0<p-1:=by linarith
  let δ:=|p-1-α^2|
  have hδ0:0≤δ:=abs_nonneg _
  have hδ1:δ≤1:=(le_mul_of_one_le_right hδ0 (by linarith:1≤T)).trans hδ
  have hδh:δ≤(p-1)/2:=by
    have h1:δ*(2/(p-1))≤1:=(mul_le_mul_of_nonneg_left hT2 hδ0).trans hδ
    rw [← mul_div_assoc,div_le_one hp1] at h1
    linarith
  have ha:=abs_le.mp hδh
  have hb:=abs_le.mp hδ1
  refine ⟨?_,by linarith [hb.1]⟩
  unfold criticalA0
  rw [← Real.sqrt_sq hα]
  exact sqrt_le_sqrt (by linarith [ha.2])

lemma critical_rectangle_local (n:ℕ) {p α T r:ℝ} (hp:1<p) (hα:0≤α)
    (hT:criticalT0 p≤T) (hδ:|p-1-α^2| *T≤1) (hTd:T^2≤((n:ℝ)+2))
    (hr:1+1/((n:ℝ)+2)≤r) (hr2:r≤1+T/(2*((n:ℝ)+2)))
    (x:Space (n+2)) (hx:radius x=r):
    ENNReal.ofReal (criticalK p*r^(-((n:ℝ)+2)/p)) ≤
      coneMax α (annulusInput (n+2) p (√T/((n:ℝ)+2))) x := by
  let d:ℝ:=(n:ℝ)+2
  let e:=r-1
  let δ:=|p-1-α^2|
  let w:=√(e/d)/8
  let A:=√T/d
  let L:=criticalB p*d/e*exp (-20)
  have hd:1≤d:=by
    dsimp[d]
    have hn:0≤(n:ℝ):=by positivity
    linarith only [hn]
  have hd0:0<d:=by linarith
  have hT4:4≤T:=(le_max_left _ _).trans hT
  have hT1:1≤T:=by linarith
  have hT0:0<T:=by linarith
  have hE0:0<e:=by dsimp[e];linarith [show 0<1/d by positivity]
  have hr0:1<r:=by dsimp[e] at hE0;linarith
  have heU:e≤(1/2:ℝ)*T/d:=by
    change r-1≤(1/2:ℝ)*T/((n:ℝ)+2)
    rw [show (1/2:ℝ)*T/((n:ℝ)+2)=T/(2*((n:ℝ)+2)) by field_simp [show (n:ℝ)+2≠0 by positivity] <;> ring]
    linarith only [hr2]
  have hde:1≤d*e:=by
    have H:1/d≤e:=by dsimp[e];linarith
    rw [div_le_iff₀ hd0] at H
    exact (by simpa [mul_comm] using H)
  have hTe:T/d≤1:= (div_le_one hd0).mpr (by
    change T≤(n:ℝ)+2
    nlinarith only [hTd,hT1,hT0,mul_nonneg (sub_nonneg.mpr hT1) hT0.le])
  have he2:e≤1/2:=heU.trans (by rw [mul_div_assoc];nlinarith)
  have hr3:r≤3/2:=by dsimp[e] at he2;linarith
  obtain ⟨hαa,hαP⟩:=critical_alpha_range hp hα hT hδ
  have hα0:0<α:=(criticalA0_pos hp).trans_le hαa
  have hw0:0<w:=by dsimp[w];positivity
  have hwE:w≤e/4:=by
    have h1:e/d≤e^2:=(div_le_iff₀ hd0).mpr (by nlinarith [mul_le_mul_of_nonneg_right hde hE0.le])
    have h2:√(e/d)≤e:=(sqrt_le_sqrt h1).trans_eq (sqrt_sq hE0.le)
    dsimp[w]
    linarith
  have hwA:w≤A:=by
    have h1:e/d≤T/d^2:=by
      rw [div_le_div_iff₀ hd0 (sq_pos_of_pos hd0)]
      have H: e*d≤T/2:=by
        have H2: e≤T/2/d:=by simpa [mul_comm,div_eq_mul_inv] using heU
        exact (le_div_iff₀ hd0).mp H2
      have J:e*d≤T:=H.trans (by linarith)
      nlinarith only [mul_le_mul_of_nonneg_right J hd0.le]
    have h2:√(e/d)≤√T/d:=(sqrt_le_sqrt h1).trans_eq (by rw [sqrt_div hT0.le,sqrt_sq hd0.le])
    dsimp[w,A]
    linarith [show 0≤√T/d by positivity]
  have hA0:0<A:=by dsimp[A];positivity
  have hA2:A≤1/2:=by
    have h1:√T≤T:=by nlinarith [sq_sqrt hT0.le,sqrt_nonneg T]
    have h2: T/d≤1/4:=by rw [div_le_iff₀ hd0];nlinarith [hTd]
    exact (div_le_div_of_nonneg_right h1 hd0.le).trans (h2.trans (by norm_num))
  have hA1:A<1:=by linarith
  have hU:Icc (shellUStar r-w) (shellUStar r+w)⊆Ioo (-1:ℝ) 1 := by
    intro u hu
    have huA:|u-shellUStar r|≤w:=abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have H:=angular_rectangle_bounds hr0 hr3 hw0.le hwE huA
    exact ⟨by linarith [H.1],H.2.1⟩
  have hbudget:d*(δ*e+e^2+(δ+e)*w+w^2/e)≤1:=by
    have H:=five_term_bound (d:=d) (δ:=δ) (T:=T) (c:=1/2) (κ:=1/8) (ε:=e) (w:=w)
      hd (abs_nonneg _) hT1 (by norm_num) (by norm_num) hE0 hw0.le hδ hTd heU
      (by dsimp[w];rw [show √(e/d)/8=(1/8:ℝ)*√(e/d) by ring]) hde
    exact H.trans (by
      have hS:√(1/2:ℝ)≤1:=by rw [← sqrt_one];exact sqrt_le_sqrt (by norm_num)
      linarith)
  have hL0:0<L:=by dsimp[L];have h:=criticalB_pos hp;positivity
  have hamp:∀ρ∈Icc (1-w) (1+w),∀u∈Icc (shellUStar r-w) (shellUStar r+w),
      L≤shellAmplitude n p r α ρ u := by
    intro ρ hρ u hu
    have hρA:|ρ-1|≤w:=abs_le.mpr ⟨by linarith [hρ.1],by linarith [hρ.2]⟩
    have huA:|u-shellUStar r|≤w:=abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hρ0:0<ρ:=by linarith [hρ.1]
    have hu2:u^2<1:=by
      have H:=angular_rectangle_bounds hr0 hr3 hw0.le hwE huA
      nlinarith [mul_pos H.1 (show 0<1-u by linarith [H.2.1])]
    have hph:=critical_rectangle_phase hp hr0 hr3 hα0 hw0.le hwE huA hρA
    have hcomp:δ*e+3*e^2+(δ+3*e)*w+20*w^2/e≤20*(δ*e+e^2+(δ+e)*w+w^2/e):=by
      have hD0:0≤δ:=abs_nonneg _
      have H1:0≤δ*e:=mul_nonneg hD0 hE0.le
      have H2:0≤δ*w:=mul_nonneg hD0 hw0.le
      have H3:0≤e*w:=mul_nonneg hE0.le hw0.le
      apply sub_nonneg.mp
      rw [show 20*(δ*e+e^2+(δ+e)*w+w^2/e)-(δ*e+3*e^2+(δ+3*e)*w+20*w^2/e)=19*(δ*e)+17*e^2+19*(δ*w)+17*(e*w) by ring]
      positivity
    have hG: -20≤d*phaseG p r α ρ u := by
      have H:=mul_le_mul_of_nonneg_left hph hd0.le
      change d*(-(δ*e+3*e^2+(δ+3*e)*w+20*w^2/e))≤_ at H
      have J:=mul_le_mul_of_nonneg_left hcomp hd0.le
      have J2:d*(20*(δ*e+e^2+(δ+e)*w+w^2/e))≤20:=by
        rw [show d*(20*(δ*e+e^2+(δ+e)*w+w^2/e))=20*(d*(δ*e+e^2+(δ+e)*w+w^2/e)) by ring]
        linarith only [hbudget]
      rw [mul_neg] at H
      exact (neg_le_neg (J.trans J2)).trans H
    have hE:exp (-20)≤exp (d*phaseG p r α ρ u):=Real.exp_le_exp.mpr hG
    rw [shellAmplitude_identity n hp hr0 hα0 hρ0 hu2]
    have hP:=critical_prefactor n (criticalA0_pos hp) hαa hαP hr0 hr3 hw0.le hwE huA hρA
    change criticalB p*d/e≤shellPrefactor n r α ρ u at hP
    exact mul_le_mul hP hE (exp_nonneg _) (shellPrefactor_pos n hr0 hα0 hρ0 hu2).le
  have H:=annulus_cone_local_lower n (show 0<p by linarith) hr0 hα0 hA1 hw0 hwA hL0.le hU hamp x hx
  have hW:w^2=e/d/64:=by dsimp[w];rw [div_pow,sq_sqrt (by positivity)];norm_num
  have hL:4*w^2*L=criticalK p:=by
    rw [hW]
    dsimp[L,criticalK]
    field_simp [hd0.ne',hE0.ne']
    ring
  rw [hL] at H
  exact H

theorem critical_lower_dim (n:ℕ) {p α T:ℝ} (hp:1<p) (hα:0≤α)
    (hT:criticalT0 p≤T) (hδ:|p-1-α^2| * T≤1) (hT2:T^2≤((n:ℝ)+2)):
    ENNReal.ofReal (criticalC p*T^(1/(2*p)))≤poissonNorm (n+2) p α := by
  have hT4:4≤T:=(le_max_left _ _).trans hT
  let A:=√T/((n:ℝ)+2)
  let K:=criticalK p
  let lo:=1+1/((n:ℝ)+2)
  let hi:=1+T/(2*((n:ℝ)+2))
  have hp0:0<p:=by linarith
  have hT0:0<T:=by linarith
  have hd0:0<(n:ℝ)+2:=by positivity
  have hA0:0<A:=by dsimp[A]; positivity
  have hA2:A≤1/2:=by
    have h1:√T≤T:=by nlinarith [sq_sqrt hT0.le,sqrt_nonneg T]
    have h2:T/((n:ℝ)+2)≤1/2:=by rw [div_le_iff₀ hd0];nlinarith
    exact (div_le_div_of_nonneg_right h1 hd0.le).trans h2
  have hlo:0<lo:=by dsimp[lo];positivity
  have hhi:hi≤2:=by
    dsimp[hi]
    have H:T/(2*((n:ℝ)+2))≤1:=(div_le_one (by positivity)).mpr (by nlinarith)
    linarith
  have hwidth:T/(4*((n:ℝ)+2))≤hi-lo:=by
    have he:hi-lo=(T/2-1)/((n:ℝ)+2):=by dsimp[hi,lo];field_simp [hd0.ne'];ring
    rw [he,show T/(4*((n:ℝ)+2))=T/4/((n:ℝ)+2) by field_simp [hd0.ne'] <;> ring]
    exact div_le_div_of_nonneg_right (by linarith) hd0.le
  have hlohi:lo≤hi:=by have h:=lt_of_lt_of_le (show 0<T/(4*((n:ℝ)+2)) by positivity) hwidth;linarith
  have hK0:0<K:=criticalK_pos hp
  have hloc:∀x:Space (n+2),radius x∈Icc lo hi→
    ENNReal.ofReal (K*radius x^(-((n+2:ℕ):ℝ)/p))≤coneMax α (annulusInput (n+2) p A) x := by
    intro x hx
    have H:=critical_rectangle_local n hp hα hT hδ hT2 hx.1 hx.2 x rfl
    simpa [K,A] using H
  have Hnorm:=radial_annulus_norm_lower (by omega:0<n+2) hp0 hA0 hA2 hlo
    (lt_of_lt_of_le (by positivity:0<T/(4*((n:ℝ)+2))) hwidth |> sub_pos.mp) hK0 hloc
  have hhi0:0<hi:=hlo.trans_le hlohi
  have hratio:√T/32≤(hi-lo)/(4*A*hi) := by
    apply (le_div_iff₀ (by positivity:0<4*A*hi)).mpr
    calc
      _ = T/(8*((n:ℝ)+2))*hi := by
        dsimp[A]
        field_simp [hd0.ne']
        nlinarith only [congrArg (fun z:ℝ=>z*hi*64) (sq_sqrt hT0.le),
          congrArg (fun z:ℝ=>z*hi*(n:ℝ)*32) (sq_sqrt hT0.le)]
      _≤T/(8*((n:ℝ)+2))*2:=mul_le_mul_of_nonneg_left hhi (by positivity)
      _=T/(4*((n:ℝ)+2)):=by field_simp [hd0.ne'];ring
      _≤_:=hwidth
  have hCeq:criticalC p*T^(1/(2*p))=K*(√T/32)^(1/p) := by
    unfold criticalC K
    rw [show √T/32=(1/32:ℝ)*√T by ring,
      Real.mul_rpow (by norm_num) (sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul hT0.le,
      show (1/2:ℝ)*(1/p)=1/(2*p) by ring]
    ring
  rw [hCeq]
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hratio (by positivity:0≤1/p)) hK0.le)).trans Hnorm

theorem critical_lower_actual (d:ℕ) {p α:ℝ} (hp:1<p) (hα:0≤α)
    (hT:criticalT0 p≤criticalT d p α):
    ENNReal.ofReal (criticalC p*(criticalT d p α)^(1/(2*p)))≤poissonNorm d p α := by
  have hT4:4≤criticalT d p α:=(le_max_left _ _).trans hT
  have hTd:=criticalT_sq_le_d d p α
  have hδ:=criticalT_mul_delta_le_one d p α
  have hd2:2≤d:=by exact_mod_cast (show (2:ℝ)≤d by nlinarith)
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le hd2
  simp only [Nat.add_comm 2 n] at *
  exact critical_lower_dim n hp hα hT hδ (by simpa only [Nat.cast_add,Nat.cast_ofNat] using hTd)
end
end R263
