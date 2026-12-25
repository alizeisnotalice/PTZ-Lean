import R210.ActualLocalization
import R210.ActualLpTools
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

def realTest {h:Plane→ℝ} (hh:MemLp h 2 volume):L2 :=
  (hh.ofReal (K:=ℂ)).toLp (fun x=>(h x:ℂ))
lemma realTest_ae {h:Plane→ℝ} (hh:MemLp h 2 volume):realTest hh=ᵐ[volume] (fun x=>(h x:ℂ)):=
  (hh.ofReal (K:=ℂ)).coeFn_toLp

lemma realTest_norm {h:Plane→ℝ} (hh:MemLp h 2 volume):‖realTest hh‖=Real.sqrt (∫ x,h x^2):=by
  rw [←Real.sqrt_sq (norm_nonneg (realTest hh)),l2_energy]
  congr 1
  apply integral_congr_ae
  filter_upwards [realTest_ae hh] with x hx
  rw [hx,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma Spectrum.pair_squares {h:Plane→ℝ} (hh:MemLp h 2 volume) (s:Spectrum):
    inner ℂ (realTest hh) s.squared.l2=(∫ x,‖s.inverse x‖^2*h x:ℝ):=by
  rw [Spectrum.inner_inverse,←integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [realTest_ae hh] with x hx
  rw [hx,Spectrum.squared_inverse]
  simp

lemma Spectrum.pair_bound (s:Spectrum) (h:L2):
    ‖inner ℂ h s.l2‖≤∫ x,‖s.inverse x‖*‖h x‖:=by
  rw [Spectrum.inner_inverse]
  apply norm_integral_le_of_norm_le (s.inverse_mem2.norm.integrable_mul (Lp.memLp h).norm)
  filter_upwards with x
  simp [norm_mul]

lemma Spectrum.pair_bound_pointwise (s:Spectrum) (m:Symbol) (hc:CompactFrequency m) (h:L2):
    ‖inner ℂ (T m h) s.l2‖≤∫ x,‖s.inverse x‖*‖pointwiseT m h x‖:=by
  refine (s.pair_bound (T m h)).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [pointwiseT_ae m hc h] with x hx
  rw [hx]

/-- Actual paired |Y|² localization: replaces a real nonnegative dual
test by the absolute value of its genuinely localized Fourier output. -/
lemma actual_paired_square (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ r)) {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
    (∫ x,‖s.inverse x‖^2*h x)≤∫ x,‖s.inverse x‖^2*‖pointwiseT (localB β γ lam mu θ) (realTest hh) x‖:=by
  have H:=Spectrum.localized_pair s.squared hlam hmu β γ θ r hβ hγ (Spectrum.mixed_on_doubled hs hs) (realTest hh)
  rw [Spectrum.pair_squares hh s] at H
  have hn:0≤∫ x,‖s.inverse x‖^2*h x:=integral_nonneg (fun x=>mul_nonneg (sq_nonneg _) (hh0 x))
  have C:=Spectrum.pair_bound_pointwise s.squared (localB β γ lam mu θ)
    (rotate_compact β γ hlam hmu θ 0 0 false) (realTest hh)
  rw [←H,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn] at C
  have hS:∀ x,‖s.squared.inverse x‖=‖s.inverse x‖^2:=by intro x;rw [Spectrum.squared_inverse,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simp_rw [hS] at C
  exact C

lemma Spectrum.cotlar_paired (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ r)) {h:Plane→ℝ} (hh:MemLp h 2 volume) (hh0:∀ x,0≤h x):
    (∫ x,‖(s.apply (hilbert θ)).inverse x‖^2*h x)≤
      (∫ x,‖s.inverse x‖^2*h x)+
      2*(∫ x,‖s.inverse x‖*‖(s.apply (hilbert θ)).inverse x‖*
          ‖pointwiseT (localHB β γ lam mu θ) (realTest hh) x‖):=by
  let q:=s.apply (hilbert θ)
  let c:=s.product q.reflectConj
  let d:=q.product s.reflectConj
  let H:=hilbert θ
  have hq:q.on (rectangle lam mu θ r):=Spectrum.on_apply hs H
  have hc:c.on (rectangle lam mu θ (2*r)):=Spectrum.mixed_on_doubled hs hq
  have hd:d.on (rectangle lam mu θ (2*r)):=Spectrum.mixed_on_doubled hq hs
  have E:(s.reflectConj.apply H).fn=q.reflectConj.fn:=(Spectrum.reflect_hilbert θ s).symm
  have hE:(s.reflectConj.apply H)=q.reflectConj:=by
    cases h1:s.reflectConj.apply H with
    | mk f hf hi hbd =>
      cases h2:q.reflectConj with
      | mk f' hf' hi' hbd' =>
        rw [h1,h2] at E
        congr 1
  have hCot:=actual_cotlar_spectrum θ s s.reflectConj
  rw [hE] at hCot
  have hCot':∀ x,((‖q.inverse x‖^2:ℝ):ℂ)=((‖s.inverse x‖^2:ℝ):ℂ)+(c.apply H).inverse x+(d.apply H).inverse x:=by
    intro x
    have HH:=congrFun hCot x
    change q.squared.inverse x=s.inverse x*s.reflectConj.inverse x+(c.apply H).inverse x+(d.apply H).inverse x at HH
    rw [Spectrum.squared_inverse,Spectrum.inverse_reflectConj] at HH
    have HS:s.inverse x*star (s.inverse x)=((‖s.inverse x‖^2:ℝ):ℂ):=by rw [Complex.ofReal_pow];exact Complex.mul_conj' _
    rw [HS] at HH
    exact HH
  have hI (a:Spectrum):Integrable (fun x=>a.inverse x*(h x:ℂ)):=a.inverse_mem2.integrable_mul hh.ofReal
  have hPair:inner ℂ (realTest hh) q.squared.l2=
      inner ℂ (realTest hh) s.squared.l2+inner ℂ (realTest hh) (c.apply H).l2+
      inner ℂ (realTest hh) (d.apply H).l2:=by
    simp_rw [Spectrum.inner_inverse]
    have hi (a:Spectrum): (∫ x,a.inverse x*star (realTest hh x))=∫ x,a.inverse x*(h x:ℂ):=by
      apply integral_congr_ae
      filter_upwards [realTest_ae hh] with x hx
      rw [hx];simp
    simp_rw [hi]
    rw [←integral_add (hI s.squared) (hI (c.apply H)),←integral_add (f:=fun x=>s.squared.inverse x*(h x:ℂ)+(c.apply H).inverse x*(h x:ℂ))
      (g:=fun x=>(d.apply H).inverse x*(h x:ℂ)) ((hI s.squared).add (hI (c.apply H))) (hI (d.apply H))]
    apply integral_congr_ae
    filter_upwards with x
    rw [Spectrum.squared_inverse,Spectrum.squared_inverse]
    have HH:=hCot' x
    linear_combination (h x:ℂ)*HH
  rw [Spectrum.pair_squares hh q,Spectrum.pair_squares hh s,
    Spectrum.localized_hilbert_pair c hlam hmu β γ θ r hβ hγ hc,
    Spectrum.localized_hilbert_pair d hlam hmu β γ θ r hβ hγ hd] at hPair
  have HP:=congrArg Complex.re hPair
  simp only [Complex.ofReal_re,Complex.add_re,Complex.neg_re] at HP
  have HC:=Spectrum.pair_bound_pointwise c (localHB β γ lam mu θ) (rotate_compact β γ hlam hmu θ 0 0 true) (realTest hh)
  have HD:=Spectrum.pair_bound_pointwise d (localHB β γ lam mu θ) (rotate_compact β γ hlam hmu θ 0 0 true) (realTest hh)
  have hcn:∀ x,‖c.inverse x‖=‖s.inverse x‖*‖q.inverse x‖:=by intro x;unfold c;rw [Spectrum.inverse_product,Spectrum.inverse_reflectConj,norm_mul,norm_star]
  have hdn:∀ x,‖d.inverse x‖=‖s.inverse x‖*‖q.inverse x‖:=by intro x;unfold d;rw [Spectrum.inverse_product,Spectrum.inverse_reflectConj,norm_mul,norm_star,mul_comm]
  simp_rw [hcn] at HC
  simp_rw [hdn] at HD
  have hC':-(inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) c.l2).re≤
      ‖inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) c.l2‖:=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have hD':-(inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) d.l2).re≤
      ‖inner ℂ (T (localHB β γ lam mu θ) (realTest hh)) d.l2‖:=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  change (∫ x,‖q.inverse x‖^2*h x)≤_
  linarith
end
end R210.Actual
