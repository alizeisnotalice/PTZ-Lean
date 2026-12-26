import Directional.Survival
namespace Directional
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000
attribute [local instance] Real.fact_zero_lt_one

lemma shortened_intersection {e x:ℝ} (he:0≤e) (hx:0<x) (hx1:x<1/2):
    edgeArc e x false∩edgeArc e x true=phaseArc e (x-e):=by
  ext u
  constructor
  · intro hu
    have h0: u∈edgeArc 0 x false∩edgeArc 0 x true:=
      ⟨edgeArc_subset_zero he x false hu.1,edgeArc_subset_zero he x true hu.2⟩
    rw [exact_arc_intersection hx hx1] at h0
    obtain ⟨t,ht,rfl⟩:=h0
    have hf: (t:Phase)∈phaseArc e (1/2-e):=hu.1
    obtain ⟨v,hv,hev⟩:=hf
    have ht' : t∈Ioc (0:ℝ) 1 := ⟨ht.1,by linarith [ht.2]⟩
    have hv' : v∈Ioc (0:ℝ) 1 := ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have heq:=phase_coe_inj_Ioc hv' ht' hev
    have hs:(t:Phase)-(x:Phase)∈phaseArc (1/2+e) (1-e):=hu.2
    obtain ⟨s,hs,hes⟩:=hs
    have hs':s∈Ioc (0:ℝ) 1:=⟨by linarith [hs.1],by linarith [hs.2]⟩
    have htx:t-x+1∈Ioc (0:ℝ) 1:=⟨by linarith [ht.1],by linarith [ht.2]⟩
    have hse:(s:Phase)=((t-x+1:ℝ):Phase):=by rw [AddCircle.coe_add_period,←phase_sub_coe];exact hes
    have hst:=phase_coe_inj_Ioc hs' htx hse
    exact ⟨t,⟨by linarith [hv.1],by linarith [hs.2]⟩,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    have hf:(t:Phase)∈phaseArc e (1/2-e):=⟨t,⟨ht.1,by linarith [ht.2]⟩,rfl⟩
    have hs:(t:Phase)-(x:Phase)∈phaseArc (1/2+e) (1-e):=by
      refine ⟨t-x+1,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
      rw [AddCircle.coe_add_period,←phase_sub_coe]
    exact ⟨hf,hs⟩

theorem actual_edgeOverlap_exact {e x:ℝ} (he:0≤e) (hx:0<x) (hx1:x<1/2):
    edgeOverlap e x=max 0 (x-2*e):=by
  unfold edgeOverlap
  rw [shortened_intersection he hx hx1,phaseArc_mass he (by linarith),ENNReal.toReal_ofReal']
  rw [show x-e-e=x-2*e by ring,max_comm]

lemma survival_positive {e x:ℝ} (he:0≤e) (he1:e≤1/200) (hx:0<x) (hx1:x<1/2) (n:ℕ):
    0<survivalProb e x n:=by
  induction n with
  | zero=>rw [actual_survival_zero];norm_num
  | succ n ih =>
    rw [actual_survival_rec he (by linarith) n]
    have H:=actual_survival_bounds e x n
    have C:=edgeOverlap_bound he hx hx1
    have hp:0<1-4*e-edgeOverlap e x*survivalProb e x n:=by
      have hh:edgeOverlap e x*survivalProb e x n≤x:=by
        calc _≤edgeOverlap e x*1:=mul_le_mul_of_nonneg_left H.2 C.1
             _≤x:=by simpa using C.2
      linarith
    rw [show (1-4*e)*survivalProb e x n-edgeOverlap e x*(survivalProb e x n)^2=
      survivalProb e x n*(1-4*e-edgeOverlap e x*survivalProb e x n) by ring]
    exact mul_pos ih hp

lemma lateReciprocal_step {x:ℝ} (hx:1/4≤x) (hx1:x<1/2) (n:ℕ):
    1/(survivalProb 0 x n)+1/4≤1/(survivalProb 0 x (n+1)):=by
  have hxp:0<x:=by linarith
  have hp:=survival_positive (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1/200) hxp hx1 n
  have hp' := survival_positive (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1/200) hxp hx1 (n+1)
  have hrec:=actual_survival_rec (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)<1/4) n (x:=x)
  rw [edgeOverlap_zero hxp hx1] at hrec
  simp only [mul_zero,sub_zero,one_mul] at hrec
  let p:=survivalProb 0 x n
  have h1:0<1-x*p:=by nlinarith [(actual_survival_bounds 0 x n).2, mul_le_mul_of_nonneg_left (actual_survival_bounds 0 x n).2 hxp.le]
  have h2:1-x*p≤1:=by dsimp [p];nlinarith
  have H:1/survivalProb 0 x (n+1)=1/p+x/(1-x*p):=by
    rw [hrec]
    change 1/(p-x*p^2)=1/p+x/(1-x*p)
    have hden: p-x*p^2≠0:=by rw [show p-x*p^2=p*(1-x*p) by ring];exact mul_ne_zero hp.ne' h1.ne'
    field_simp [hp.ne',h1.ne',hden] <;> ring
  rw [H]
  have hh:(1/4:ℝ)≤x/(1-x*p):=(le_div_iff₀ h1).mpr (by linarith)
  exact add_le_add_left hh (1/p)

theorem late_actual_probability_bound {x:ℝ} (hx:1/4≤x) (hx1:x<1/2) (n:ℕ):
    survivalProb 0 x n≤4/((n:ℝ)+4):=by
  have hxp:0<x:=by linarith
  have hrec:∀ j:ℕ,1+(j:ℝ)/4≤1/survivalProb 0 x j:=by
    intro j
    induction j with
    | zero=>simp [actual_survival_zero]
    | succ j ih =>
      have H:=lateReciprocal_step hx hx1 j
      push_cast
      linarith
  have hp:=survival_positive (by norm_num:0≤(0:ℝ)) (by norm_num: (0:ℝ)≤1/200) hxp hx1 n
  have H: (1+(n:ℝ)/4)*survivalProb 0 x n≤1:=(le_div_iff₀ hp).mp (hrec n)
  apply (le_div_iff₀ (by positivity : 0<(n:ℝ)+4)).mpr
  nlinarith

def arcMargin (n:ℕ):ℝ:=1/(100*(n:ℝ))
lemma arcMargin_nonneg (n:ℕ):0≤arcMargin n:=by unfold arcMargin;positivity
lemma arcMargin_small {n:ℕ} (hn:2≤n):arcMargin n≤1/200:=by
  have hn':(2:ℝ)≤n:=by exact_mod_cast hn
  unfold arcMargin
  apply (div_le_iff₀ (by positivity :0<100*(n:ℝ))).mpr
  nlinarith

theorem early_actual_probability_bound {n:ℕ} (hn:2≤n) {x:ℝ} (hx:0<x) (hx1:x<1/16):
    1/(2+8*(n:ℝ)*x)≤survivalProb (arcMargin n) x n:=by
  let e:=arcMargin n
  let a:=1-4*e
  let q:=edgeOverlap e x
  let p:=survivalProb e x
  have he:0≤e:=arcMargin_nonneg n
  have hes:e≤1/200:=arcMargin_small hn
  have hap:0<a:=by dsimp [a];linarith
  have ha1:a≤1:=by dsimp [a];linarith
  have hq0:0≤q:=(edgeOverlap_bound he hx (by linarith)).1
  have hqx:q≤x:=(edgeOverlap_bound he hx (by linarith)).2
  have hpp:∀ j,0<p j:=fun j=>survival_positive he hes hx (by linarith) j
  have hp1:∀ j,p j≤1:=fun j=>(actual_survival_bounds e x j).2
  have hA:∀ j:ℕ, a-q*p j≥1/2:=by
    intro j
    have hh:q*p j≤q:=(mul_le_mul_of_nonneg_left (hp1 j) hq0).trans_eq (mul_one q)
    dsimp [a]
    linarith
  have hstep:∀ j:ℕ,a^(j+1)/p (j+1)≤a^j/p j+2*x:=by
    intro j
    have hrec:p (j+1)=a*p j-q*(p j)^2:=actual_survival_rec he (by linarith) j
    have h1:0<a-q*p j:=lt_of_lt_of_le (by norm_num) (hA j)
    have heq:a^(j+1)/p (j+1)=a^j/p j+a^j*q/(a-q*p j):=by
      rw [hrec,pow_succ]
      have hden:a*p j-q*(p j)^2≠0:=by
        rw [show a*p j-q*(p j)^2=p j*(a-q*p j) by ring]
        exact mul_ne_zero (hpp j).ne' h1.ne'
      field_simp [(hpp j).ne',h1.ne',hden] <;> ring
    rw [heq]
    apply add_le_add_left
    apply (div_le_iff₀ h1).mpr
    have hpq:a^j*q≤q:=(mul_le_mul_of_nonneg_right (pow_le_one₀ hap.le ha1) hq0).trans_eq (one_mul _)
    have hprod:=mul_le_mul_of_nonneg_left (hA j) (show 0≤2*x by positivity)
    rw [show 2*x*(1/2:ℝ)=x by ring] at hprod
    exact hpq.trans (hqx.trans hprod)
  have hrec:∀ j:ℕ,a^j/p j≤1+2*(j:ℝ)*x:=by
    intro j
    induction j with
    | zero=>simp [p,actual_survival_zero]
    | succ j ih=>
      push_cast
      linarith [hstep j]
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have heeq:4*(n:ℝ)*e=1/25:=by dsimp [e,arcMargin];field_simp [hn'.ne'];ring
  have hein:1-4*(n:ℝ)*e≤a^n:=by
    have H:=one_add_mul_le_pow (a:= -4*e) (by linarith : (-2:ℝ)≤ -4*e) n
    rw [show 1+(-4*e)=a by dsimp [a];ring] at H
    convert H using 1 <;> ring
  rw [heeq] at hein
  have H: a^n≤(1+2*(n:ℝ)*x)*p n:=(div_le_iff₀ (hpp n)).mp (hrec n)
  apply (div_le_iff₀ (by positivity:0<2+8*(n:ℝ)*x)).mpr
  have hxnx:0≤(n:ℝ)*x*p n:=mul_nonneg (mul_nonneg hn'.le hx.le) (hpp n).le
  nlinarith

end
end Directional
