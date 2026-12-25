import R493.BFChebScalar
import R493.BFBandAlgebra
import R493.ChainReceiver
namespace R493
open MeasureTheory Set Filter Metric
open scoped FourierTransform SchwartzMap Classical Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem BFFreq_mono {d:ℕ} {f:ActualL2 d} {S T:Set (DVec d)} (hf:FreqSupport f S) (h:S⊆T) :
    FreqSupport f T := by
  filter_upwards [hf] with ξ hx
  exact fun hξ=> hx (fun hy=> hξ (h hy))

theorem BFbuffer_mono {d:ℕ} (S:Set (DVec d)) {a b:ℝ} (hab:a ≤ b) :
    bufferedSet S a⊆bufferedSet S b := fun _ hx=> ⟨hx.1,hx.2.trans hab⟩

theorem BFbuffer_sum {d:ℕ} (S:Set (DVec d)) (a b:ℝ) :
    thickSupport (bufferedSet S a) b ⊆ bufferedSet S (a+b) := by
  intro x hx
  have hSn : S.Nonempty := by obtain ⟨y,hy⟩ := hx.1; exact hy.1
  refine ⟨hSn,?_⟩
  have ht : infDist x S - a ≤ infDist x (bufferedSet S a) := by
    apply (le_infDist hx.1).mpr
    intro y hy
    have H := infDist_le_infDist_add_dist (s:=S) (x:=x) (y:=y)
    linarith [hy.2]
  linarith [hx.2]

theorem BFfreq_add {d:ℕ} {f g:ActualL2 d} {S:Set (DVec d)} (hf:FreqSupport f S) (hg:FreqSupport g S) :
    FreqSupport (f+g) S := by
  unfold FreqSupport
  rw [map_add]
  filter_upwards [hf,hg,Lp.coeFn_add (actualFourierL2 d f) (actualFourierL2 d g)] with ξ h1 h2 h3
  intro hξ
  change (actualFourierL2 d f+actualFourierL2 d g) ξ=actualFourierL2 d f ξ+actualFourierL2 d g ξ at h3
  rw [h3,h1 hξ,h2 hξ,zero_add]

theorem BFfreq_sub {d:ℕ} {f g:ActualL2 d} {S:Set (DVec d)} (hf:FreqSupport f S) (hg:FreqSupport g S) :
    FreqSupport (f-g) S := by
  unfold FreqSupport
  rw [map_sub]
  filter_upwards [hf,hg,Lp.coeFn_sub (actualFourierL2 d f) (actualFourierL2 d g)] with ξ h1 h2 h3
  intro hξ
  change (actualFourierL2 d f-actualFourierL2 d g) ξ=actualFourierL2 d f ξ-actualFourierL2 d g ξ at h3
  rw [h3,h1 hξ,h2 hξ,sub_zero]

theorem BFfreq_smul {d:ℕ} {f:ActualL2 d} (c:ℂ) {S:Set (DVec d)} (hf:FreqSupport f S) :
    FreqSupport (c • f) S := by
  unfold FreqSupport
  rw [map_smul]
  filter_upwards [hf,Lp.coeFn_smul c (actualFourierL2 d f)] with ξ h1 h2
  intro hξ
  change (c•actualFourierL2 d f) ξ=c * actualFourierL2 d f ξ at h2
  rw [h2,h1 hξ,mul_zero]

theorem BFband_localize {d:ℕ} {ρ a:ℝ} (φ:𝓢(DVec d,ℂ)) (hφ:BFBand ρ φ)
    (S:Set (DVec d)) (f:ActualL2 d) (hf:FreqSupport f (bufferedSet S a)) :
    FreqSupport (boundedMul (schwartzBounded φ) f) (bufferedSet S (a+ρ)) :=
  BFFreq_mono (frequencyLocalization ρ φ hφ f hf) (BFbuffer_sum S a ρ)

def BFmultiplier {d:ℕ} (v:𝓢(DVec d,ℂ)) (h0:∀ x,0 ≤ 1+(v x).re) (h2:∀ x,1+(v x).re ≤ 2)
    (n:ℕ) : BoundedFunction d where
  fn := fun x => ((BFcheb n (1+(v x).re):ℝ):ℂ)
  meas := by unfold BFcheb; fun_prop
  C := (4:ℝ)^n
  bd x := by rw [Complex.norm_real,Real.norm_eq_abs]; exact BFcheb_bound n (h0 x) (h2 x)

lemma BFmultiplier_apply {d:ℕ} (v:𝓢(DVec d,ℂ)) (h0:∀ x,0 ≤ 1+(v x).re)
    (h2:∀ x,1+(v x).re ≤ 2) (n:ℕ) (x:DVec d) :
    (BFmultiplier v h0 h2 n).fn x=((BFcheb n (1+(v x).re):ℝ):ℂ) := rfl

theorem BFmult_freq {d:ℕ} {ρ:ℝ} (hρ:0 ≤ ρ) (v:𝓢(DVec d,ℂ)) (hv:BFBand ρ v)
    (hreal:∀ x,v x=((v x).re:ℂ)) (h0:∀ x,0 ≤ 1+(v x).re) (h2:∀ x,1+(v x).re ≤ 2)
    (S:Set (DVec d)) (a:ℝ) (f:ActualL2 d) (hf:FreqSupport f (bufferedSet S a)) (n:ℕ) :
    FreqSupport (boundedMul (BFmultiplier v h0 h2 n) f) (bufferedSet S (a+n*ρ)) := by
  let W := BFmultiplier v h0 h2
  let G := fun n=> boundedMul (W n) f
  have Wae (k:ℕ) : ⇑(G k)=ᵐ[volume] fun x=> (W k).fn x*f x := boundedMul_ae _ _
  have hZ : G 0=f := by
    apply Lp.ext
    filter_upwards [Wae 0] with x hx
    rw [hx,BFmultiplier_apply,BFcheb_zero,Complex.ofReal_one,one_mul]
  have hO : G 1=f+boundedMul (schwartzBounded v) f := by
    apply Lp.ext
    filter_upwards [Wae 1,boundedMul_ae (schwartzBounded v) f,Lp.coeFn_add f (boundedMul (schwartzBounded v) f)] with x hx hvx hsum
    change (f+boundedMul (schwartzBounded v) f) x=f x+boundedMul (schwartzBounded v) f x at hsum
    rw [hx,hsum,hvx,BFmultiplier_apply,BFcheb_one]
    change ((1+(v x).re:ℝ):ℂ)*f x=f x+v x*f x
    conv_rhs => rw [hreal x]
    push_cast; ring
  have hRec (k:ℕ) :
    G (k+2)=(2:ℂ) • (G (k+1)+boundedMul (schwartzBounded v) (G (k+1))) - G k := by
    let g := G (k+1)
    let h := boundedMul (schwartzBounded v) g
    apply Lp.ext
    filter_upwards [Wae (k+2),Wae (k+1),Wae k,boundedMul_ae (schwartzBounded v) g,
      Lp.coeFn_add g h,Lp.coeFn_smul (2:ℂ) (g+h),Lp.coeFn_sub ((2:ℂ) • (g+h)) (G k)]
      with x hN hN1 hN0 hx1 hx2 hx3 hx4
    change ((2:ℂ) • (g+h)-G k) x= ((2:ℂ) • (g+h)) x-G k x at hx4
    change ((2:ℂ) • (g+h)) x=2*(g+h) x at hx3
    change (g+h) x=g x+h x at hx2
    change h x=v x*g x at hx1
    rw [hN,hx4,hx3,hx2,hx1]
    change _=2*(G (k+1) x+v x*G (k+1) x)-G k x
    rw [hN1,hN0]
    simp only [W,BFmultiplier_apply,BFcheb_rec]
    conv_rhs => rw [hreal x]
    push_cast; simp only [Complex.ofReal_re]; ring
  change FreqSupport (G n) (bufferedSet S (a+n*ρ))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · rw [hZ,Nat.cast_zero,zero_mul,add_zero]; exact hf
    rcases n with _|k
    · rw [hO,Nat.cast_one,one_mul]
      exact BFfreq_add (BFFreq_mono hf (BFbuffer_mono S (by linarith))) (BFband_localize v hv S f hf)
    · change FreqSupport (G (k+2)) (bufferedSet S (a+((k+2:ℕ):ℝ)*ρ))
      have hk := ih k (by omega)
      have hk1 := ih (k+1) (by omega)
      have hvk1 := BFband_localize v hv S (G (k+1)) hk1
      have hmono0 : a+(k:ℝ)*ρ ≤ a+((k+2:ℕ):ℝ)*ρ := by push_cast; nlinarith
      have hmono1 : a+((k+1:ℕ):ℝ)*ρ ≤ a+((k+2:ℕ):ℝ)*ρ := by push_cast; nlinarith
      have hvk1' : FreqSupport (boundedMul (schwartzBounded v) (G (k+1))) (bufferedSet S (a+((k+2:ℕ):ℝ)*ρ)) := by
        rw [show a+((k+2:ℕ):ℝ)*ρ=(a+((k+1:ℕ):ℝ)*ρ)+ρ by push_cast; ring]
        exact hvk1
      rw [hRec]
      exact BFfreq_sub (BFfreq_smul _ (BFfreq_add (BFFreq_mono hk1 (BFbuffer_mono S hmono1)) hvk1'))
        (BFFreq_mono hk (BFbuffer_mono S hmono0))

end
end R493
