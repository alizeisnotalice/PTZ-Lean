import R210.ActualBoundaryGeometry
import R210.ActualFineMixedAssembly
import R210.ActualShearNormalize
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2700000

def stripHBump : ContDiffBump (0:ℝ):=⟨4,5,by norm_num,by norm_num⟩
def stripVBump : ContDiffBump (0:ℝ):=⟨2,3,by norm_num,by norm_num⟩
def stripBase : 𝓢(Plane,ℂ):=
  normalizedPacketSchwartz (fun _=>1) (fun _=>1) contDiff_const contDiff_const stripHBump stripVBump 0

lemma stripBase_apply (x:Plane):stripBase x=↑(stripHBump (x 0)*stripVBump (x 1)):=by
  simp [stripBase,normalizedPacketSchwartz_apply,normalizedPacketFamily]

lemma stripBase_compact:HasCompactSupport (⇑stripBase):=
  normalizedPacketSchwartz_compact _ _ _ _ _ _ _

lemma stripBase_tsupport (x:Plane) (hx:x∈tsupport (⇑stripBase)):|x 0|≤5∧|x 1|≤3:=
  normalizedPacketSchwartz_tsupp _ _ _ _ _ _ _ hx

def stripScale (δ:ℝ) (hδ:0<δ):Plane≃ₗ[ℝ]Plane:=shearEquiv δ 1 0 hδ (by norm_num)

def stripPacket (δ:ℝ) (hδ:0<δ) (t:ℝ):Spectrum:=
  spectrumOfSchwartz (pullSchwartz (stripScale δ hδ)
    (translateCompactSchwartz stripBase stripBase_compact (!₂[t/δ,0])))

lemma stripPacket_apply (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane):
    stripPacket δ hδ t ξ=↑(stripHBump ((ξ 0-t)/δ)*stripVBump (ξ 1)):=by
  change stripBase (stripScale δ hδ ξ- !₂[t/δ,0])=_
  rw [stripBase_apply]
  unfold stripScale
  rw [shearEquiv_apply]
  simp [PiLp.sub_apply,sub_div]

lemma stripPacket_one (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane)
    (hx:|ξ 0-t|≤4*δ) (hy:|ξ 1|≤2):stripPacket δ hδ t ξ=1:=by
  rw [stripPacket_apply]
  have H:stripHBump ((ξ 0-t)/δ)=1:=by
    apply stripHBump.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hx
  have H':stripVBump (ξ 1)=1:=by
    apply stripVBump.one_of_mem_closedBall
    simpa [mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hy
  simp [H,H']

lemma stripPacket_norm_le (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane):
    ‖stripPacket δ hδ t ξ‖≤1:=by
  rw [stripPacket_apply,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  rw [abs_of_nonneg (stripHBump.nonneg (x:=(ξ 0-t)/δ)),abs_of_nonneg (stripVBump.nonneg (x:=ξ 1))]
  exact (mul_le_mul (stripHBump.le_one (x:=(ξ 0-t)/δ)) (stripVBump.le_one (x:=ξ 1)) (stripVBump.nonneg (x:=ξ 1)) (by norm_num)).trans_eq (by ring)

lemma stripPacket_support (δ:ℝ) (hδ:0<δ) (t:ℝ) (ξ:Plane)
    (h:stripPacket δ hδ t ξ≠0):|ξ 0/δ-t/δ|≤5:=by
  rw [stripPacket_apply] at h
  by_contra! H
  have H':stripHBump ((ξ 0-t)/δ)=0:=by
    apply stripHBump.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,sub_div]
    exact H.le
  simp [H'] at h

theorem strip_overlap {ι:Type*} [Fintype ι] (r:ι→ℝ) {δ b:ℝ} (hδ:0<δ) (hb:0<b)
    (hsep:∀ i j,i≠j→b*δ≤|r i-r j|) (ξ:Plane):
    ((univ.filter fun i=>stripPacket δ hδ (r i) ξ≠0).card:ℝ)≤(10+b)/b:=by
  let U:=univ.filter fun i=>stripPacket δ hδ (r i) ξ≠0
  let rr:=fun i=>r i/δ
  have Hsep:∀ i∈U,∀ j∈U,i≠j→b≤|rr i-rr j|:=by
    intro i hi j hj hne
    unfold rr;rw [←sub_div,abs_div,abs_of_pos hδ];exact (le_div_iff₀ hδ).mpr (hsep i j hne)
  have Hw:∀ i∈U,|rr i-ξ 0/δ|≤5:=by
    intro i hi
    rw [abs_sub_comm]
    exact stripPacket_support δ hδ (r i) ξ (mem_filter.mp hi).2
  have H:=separated_window_card U rr hb (by norm_num:0≤(5:ℝ)) Hsep Hw
  exact (le_div_iff₀ hb).mpr (by linarith)

theorem actual_strip_kernel {b:ℝ} (hb:0<b):
    ∃ B:ℝ,0<B∧∀ {ι:Type} [Fintype ι] (δ:ℝ) (hδ:0<δ) (r:ι→ℝ),
      (∀ i j,i≠j→b*δ≤|r i-r j|)→∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→
      Integrable (fun z=>∑ j,c j*(stripPacket δ hδ (r j)).inverse z)∧
      (∫ z,‖∑ j,c j*(stripPacket δ hδ (r j)).inverse z‖)≤B:=by
  let E0 : ℝ := ∫ ξ,‖stripBase ξ‖^2
  let E2 : Fin 2 → ℝ := fun i => ∫ ξ,‖partialIter i 2 stripBase ξ‖^2
  let E:ℝ:=E0+∑ i:Fin 2,E2 i
  let R:ℝ:=(10+b)/b
  let B:=1+Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*R*E)
  refine ⟨B,by unfold B;positivity,?_⟩
  intro ι _ δ hδ r hsep c hc
  let center:=fun i:ι=>(!₂[r i/δ,0]:Plane)
  have hE0:0≤E0:=integral_nonneg fun x=>sq_nonneg ‖stripBase x‖
  have hE2:∀ i,0≤E2 i:=fun i=>integral_nonneg fun x=>sq_nonneg ‖partialIter i 2 stripBase x‖
  have hE:0≤E:=add_nonneg hE0 (sum_nonneg fun i _=>hE2 i)
  have hO:∀ ξ,((univ.filter fun i=>ξ-center i∈tsupport (⇑stripBase)).card:ℝ)≤R:=by
    intro ξ
    let U:=univ.filter fun i=>ξ-center i∈tsupport (⇑stripBase)
    let rr:=fun i=>r i/δ
    have Hsep:∀ i∈U,∀ j∈U,i≠j→b≤|rr i-rr j|:=by
      intro i hi j hj hne
      unfold rr;rw [←sub_div,abs_div,abs_of_pos hδ];exact (le_div_iff₀ hδ).mpr (hsep i j hne)
    have Hw:∀ i∈U,|rr i-ξ 0|≤5:=by
      intro i hi
      have H:=(stripBase_tsupport (ξ-center i) (mem_filter.mp hi).2).1
      change |ξ 0-r i/δ|≤5 at H
      rwa [abs_sub_comm] at H
    have H:=separated_window_card U rr hb (by norm_num:0≤(5:ℝ)) Hsep Hw
    exact (le_div_iff₀ hb).mpr (by linarith)
  have h0:E0≤E:=le_add_of_nonneg_right (sum_nonneg fun i _=>hE2 i)
  have h2:∀ i:Fin 2,E2 i≤E:=by
    intro i
    exact (single_le_sum (fun j _=>hE2 j) (mem_univ i)).trans (le_add_of_nonneg_left hE0)
  have H:=translated_packet_bessel (fun _:ι=>stripBase) (fun _=>stripBase_compact) center hE hO (fun _=>h0)
    (fun i _=>h2 i) (stripScale δ hδ) c hc
  exact ⟨H.1,H.2.trans (by unfold B;linarith)⟩

theorem actual_strip_square {b:ℝ} (hb:0<b):
    ∃ C:ℝ,0<C∧∀ {ι:Type} [Fintype ι] (δ:ℝ) (hδ:0<δ) (r l u:ι→ℝ)
      (s:Spectrum),(∀ i j,i≠j→b*δ≤|r i-r j|)→(∀ i,l i≤u i)→
      squareEnergy (fun i=>((s.apply (stripPacket δ hδ (r i)).symbol).apply (horizontalInterval (l i) (u i))).inverse)^2
      ≤C*(∫ x,‖s.inverse x‖^4):=by
  obtain ⟨B,hB,HB⟩:=actual_strip_kernel hb
  let R:ℝ:=1+(10+b)/b
  have hR:1≤R:=by
    unfold R
    exact le_add_of_nonneg_right (by positivity)
  let C:=256*(32*R^2*B^2)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro ι _ δ hδ r l u s hsep hlu
  let p:=fun (_:Unit) (i:ι)=>stripPacket δ hδ (r i)
  let X:=fun i=>s.apply (p () i).symbol
  let Y:=fun i=>(X i).apply (horizontalInterval (l i) (u i))
  have hSpec:∀ ξ,∑ i:Unit,∑ j:ι,‖p i j ξ‖^2≤R^2:=by
    intro ξ
    simp only [Fintype.sum_unique]
    let U:=univ.filter fun i:ι=>stripPacket δ hδ (r i) ξ≠0
    have H0:(∑ j:ι,‖p () j ξ‖^2)=∑ j∈U,‖p () j ξ‖^2:=by
      unfold U;rw [sum_filter];apply sum_congr rfl;intro j hj
      split_ifs with H <;> simp_all [p]
    rw [H0]
    have H1:(∑ j∈U,‖p () j ξ‖^2)≤(U.card:ℝ):=by
      calc _≤∑ _∈U,(1:ℝ):=sum_le_sum (fun j _=>by simpa using pow_le_pow_left₀ (norm_nonneg _) (stripPacket_norm_le δ hδ (r j) ξ) 2)
           _=_:=by simp
    refine H1.trans ?_
    have H2:=strip_overlap r hδ hb hsep ξ
    change (U.card:ℝ)≤(10+b)/b at H2
    have hR0:0≤R:=by linarith
    have H3:(10+b)/b≤R:=by unfold R;linarith
    exact H2.trans (H3.trans (le_self_pow₀ hR (by norm_num)))
  have hK:∀ i:Unit,∀ c:ι→ℂ,(∑ j,‖c j‖^2)≤1→Integrable (fun z=>∑ j,c j*(p i j).inverse z)∧(∫ z,‖∑ j,c j*(p i j).inverse z‖)≤B:=
    fun i c hc=>HB δ hδ r hsep c hc
  have H:=actual_mixed_packet_fourth p (A:=R) (B:=B) (by linarith) hB hSpec hK s.inverse s.inverse_continuous.measurable s.inverse_mem2
  simp only [Fintype.sum_unique] at H
  have hProf:∀ x,packetSq (p ()) s.inverse x^4=(squareProfile (fun i=>(X i).inverse) x)^2:=by
    intro x
    rw [show (4:ℕ)=2*2 by norm_num,pow_mul,packetSq_sq]
    unfold squareProfile X
    simp_rw [packetConv_spectrum]
  simp_rw [hProf] at H
  rw [lintegral_eq_ofReal_integral_nonneg (squareEnergy_integrable (fun i=>(X i).inverse_mem4)) (fun x=>sq_nonneg _),
    lintegral_eq_ofReal_integral_nonneg (square_norm_integrable s.inverse_mem4) (fun x=>pow_nonneg (norm_nonneg _) _),
    ←ENNReal.ofReal_mul (by positivity:0≤32*R^2*B^2)] at H
  have H1:= (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity:0≤32*R^2*B^2) (integral_nonneg fun x=>pow_nonneg (norm_nonneg (s.inverse x)) _))).mp H
  rw [←squareEnergy_sq] at H1
  have H2:=actual_interval_square X l u hlu
  have H3:=pow_le_pow_left₀ (show 0≤squareEnergy (fun i=>(Y i).inverse) from Real.sqrt_nonneg _) H2 2
  change squareEnergy (fun i=>(Y i).inverse)^2≤_ at H3 ⊢
  rw [mul_pow] at H3
  exact H3.trans ((mul_le_mul_of_nonneg_left H1 (by positivity)).trans_eq (by unfold C;ring))

end
end R210.Actual
