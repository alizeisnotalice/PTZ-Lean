import R210.ActualCotlar
import R210.ActualAdjoint
import R210.ActualRotatingMax
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical Pointwise
noncomputable section
set_option maxHeartbeats 2400000

def rectangle (lam mu θ r:ℝ):Set Plane:={ξ| |tac θ ξ|≤r*lam ∧ |coord θ ξ|≤r*mu}
def Spectrum.on (s:Spectrum) (E:Set Plane):Prop:=∀ ξ,ξ∉ E→s ξ=0

lemma tac_add (θ:ℝ) (x y:Plane):tac θ (x+y)=tac θ x+tac θ y:=by unfold tac;simp;ring
lemma tac_neg (θ:ℝ) (x:Plane):tac θ (-x)= -tac θ x:=by unfold tac;simp;ring

lemma rectangle_neg (lam mu θ r:ℝ):-(rectangle lam mu θ r)=rectangle lam mu θ r:=by
  ext x
  change -x∈rectangle lam mu θ r↔x∈rectangle lam mu θ r
  simp [rectangle,tac_neg,coord_neg]

lemma rectangle_sum_subset (lam mu θ r:ℝ):
    rectangle lam mu θ r+rectangle lam mu θ r⊆rectangle lam mu θ (2*r):=by
  rintro z ⟨x,hx,y,hy,rfl⟩
  obtain ⟨h1,h2⟩:=hx
  obtain ⟨h3,h4⟩:=hy
  rw [rectangle,mem_setOf_eq,tac_add,coord_add]
  exact ⟨(abs_add _ _).trans (by linarith),(abs_add _ _).trans (by linarith)⟩

lemma Spectrum.on_apply {s:Spectrum} {E:Set Plane} (hs:s.on E) (m:Symbol):(s.apply m).on E:=by
  intro ξ hξ
  change m ξ*s ξ=0
  rw [hs ξ hξ,mul_zero]

lemma Spectrum.on_product {s t:Spectrum} {E G:Set Plane} (hs:s.on E) (ht:t.on G):
    (s.product t).on (E+G):=Spectrum.product_support hs ht

lemma Spectrum.on_reflect {s:Spectrum} {E:Set Plane} (hs:s.on E):s.reflectConj.on (-E):=Spectrum.reflect_support _ hs

def Spectrum.squared (s:Spectrum):Spectrum:=s.product s.reflectConj
lemma Spectrum.squared_inverse (s:Spectrum) (x:Plane):s.squared.inverse x=(‖s.inverse x‖^2:ℝ):=by
  rw [Spectrum.squared,Spectrum.inverse_product,Spectrum.inverse_reflectConj,Complex.ofReal_pow]
  exact Complex.mul_conj' _

lemma Spectrum.mixed_on_doubled {s t:Spectrum} {lam mu θ r:ℝ}
    (hs:s.on (rectangle lam mu θ r)) (ht:t.on (rectangle lam mu θ r)):
    (s.product t.reflectConj).on (rectangle lam mu θ (2*r)):=by
  have H:=Spectrum.on_product hs (Spectrum.on_reflect ht)
  rw [rectangle_neg] at H
  exact fun ξ hξ=>H ξ (fun h=>hξ (rectangle_sum_subset _ _ _ _ h))

def localB (β γ:Cutoff) (lam mu θ:ℝ):Symbol:=rotateSymbol β γ lam mu θ 0 0 false
def localHB (β γ:Cutoff) (lam mu θ:ℝ):Symbol:=rotateSymbol β γ lam mu θ 0 0 true

lemma localB_fn (β γ:Cutoff) (lam mu θ:ℝ) (ξ:Plane):localB β γ lam mu θ ξ=
    (β (tac θ ξ/lam):ℂ)*(γ (coord θ ξ/mu):ℂ):=by
  change rotateWave β γ lam mu θ 0 0 false ξ=_
  simp [rotateWave,wave,phase]

lemma localHB_fn (β γ:Cutoff) (lam mu θ:ℝ) (ξ:Plane):
    localHB β γ lam mu θ ξ=localB β γ lam mu θ ξ*hilbert θ ξ:=by
  rw [localB_fn]
  change rotateWave β γ lam mu θ 0 0 true ξ=_*R210.hilbertSymbol (coord θ ξ)
  simp [rotateWave,wave,phase]

lemma localB_real (β γ:Cutoff) (lam mu θ:ℝ) (ξ:Plane):star (localB β γ lam mu θ ξ)=localB β γ lam mu θ ξ:=by rw [localB_fn];simp

lemma localHB_apply (β γ:Cutoff) (lam mu θ:ℝ) (h:L2):
    T (localHB β γ lam mu θ) h=T (localB β γ lam mu θ) (T (hilbert θ) h):=by
  rw [←T_mul]
  apply T_ae_congr
  apply Eventually.of_forall
  intro ξ
  exact localHB_fn β γ lam mu θ ξ

lemma localB_one (β γ:Cutoff) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    {ξ:Plane} (hx:ξ∈rectangle lam mu θ (2*r)):
    localB β γ lam mu θ ξ=1:=by
  obtain ⟨hx1,hx2⟩:=hx
  rw [localB_fn,hβ _ (by rw [abs_div,abs_of_pos hlam,div_le_iff₀ hlam];exact hx1),
    hγ _ (by rw [abs_div,abs_of_pos hmu,div_le_iff₀ hmu];exact hx2)]
  simp

lemma Spectrum.inner_inverse (s:Spectrum) (h:L2):
    inner ℂ h s.l2=∫ x,s.inverse x*star (h x):=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [s.inverse_ae] with x hx
  rw [RCLike.inner_apply,←hx]
  rfl

/-- True localization of the pairing using the multiplier equal to one on the
actual Fourier support. -/
lemma Spectrum.localized_pair (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ (2*r))) (h:L2):
    inner ℂ h s.l2=inner ℂ (T (localB β γ lam mu θ) h) s.l2:=by
  have H:=T_real_self_adjoint (localB β γ lam mu θ) (localB_real β γ lam mu θ) h s.l2
  rw [Spectrum.T_fixed_support _ s hs (fun _ hξ=>localB_one β γ hlam hmu θ r hβ hγ hξ)] at H
  exact H.symm

lemma Spectrum.localized_hilbert_pair (s:Spectrum) {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (β γ:Cutoff) (θ r:ℝ)
    (hβ:∀ a,|a|≤2*r → β a=1) (hγ:∀ a,|a|≤2*r → γ a=1)
    (hs:s.on (rectangle lam mu θ (2*r))) (h:L2):
    inner ℂ h (s.apply (hilbert θ)).l2= -inner ℂ (T (localHB β γ lam mu θ) h) s.l2:=by
  have H:=T_imag_skew_adjoint (hilbert θ) (hilbert_conj θ) h s.l2
  rw [Spectrum.T_eq] at H
  rw [localHB_apply]
  have G:=Spectrum.localized_pair s hlam hmu β γ θ r hβ hγ hs (T (hilbert θ) h)
  rw [←G]
  rw [H,neg_neg]

end
end R210.Actual
