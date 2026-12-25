import R210.ActualEdgeNormalize
import R210.ActualNormalizedPackets
import R210.ActualKernelDecay
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000

def boundaryUBump : ContDiffBump (0:ℝ):=⟨168,169,by norm_num,by norm_num⟩
def boundaryVBump : ContDiffBump (0:ℝ):=⟨30000,30001,by norm_num,by norm_num⟩

def edgeParameters (δ a θ:ℝ):PacketParameter:=
  ![(1-a^2)/δ^2,0,-2*a,-1,0,-δ^2,
    a*Real.cos θ,-δ*Real.sin θ,δ^2*Real.cos θ,
    a*Real.sin θ,δ*Real.cos θ,δ^2*Real.sin θ]

lemma edgeParameters_bound {N:ℕ} (hN:128≤N) {δ θ:ℝ}
    (hδ:0<δ) (hδ1:δ≤1) (hd:1/(N:ℝ)≤δ):
    ∀ i,|edgeParameters δ (apothem N) θ i|≤16:=by
  have H:=apothem_deficit hN hd
  have hA:0≤apothem N:=(apothem_pos (by omega)).le
  have hA1:=apothem_le_one N
  have hs:|Real.sin θ|≤1:=abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩
  have hc:|Real.cos θ|≤1:=abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
  have hδsq:δ^2≤1:=pow_le_pow_left₀ hδ.le hδ1 2 |>.trans_eq (by norm_num)
  have H0:|(1-apothem N^2)/δ^2|≤16:=by rw [abs_of_nonneg (div_nonneg H.1 (sq_nonneg _))];exact (div_le_iff₀ (sq_pos_of_pos hδ)).mpr H.2
  have H1:|apothem N*Real.cos θ|≤1:=by rw [abs_mul,abs_of_nonneg hA];exact (mul_le_mul hA1 hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H2:|apothem N*Real.sin θ|≤1:=by rw [abs_mul,abs_of_nonneg hA];exact (mul_le_mul hA1 hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H3:|δ*Real.sin θ|≤1:=by rw [abs_mul,abs_of_pos hδ];exact (mul_le_mul hδ1 hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H4:|δ*Real.cos θ|≤1:=by rw [abs_mul,abs_of_pos hδ];exact (mul_le_mul hδ1 hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H5:|δ^2*Real.sin θ|≤1:=by rw [abs_mul,abs_of_nonneg (sq_nonneg _)];exact (mul_le_mul hδsq hs (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have H6:|δ^2*Real.cos θ|≤1:=by rw [abs_mul,abs_of_nonneg (sq_nonneg _)];exact (mul_le_mul hδsq hc (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  intro i
  fin_cases i <;> simp [edgeParameters,abs_mul,abs_of_nonneg hA,abs_of_pos hδ,abs_of_nonneg (sq_nonneg δ)] <;> try linarith [H0,H1,H2,H3,H4,H5,H6]
  all_goals nlinarith

lemma edgeAffine_eq (δ a θ:ℝ) (hδ:0<δ) (z:Plane):
    normalizedAffine (edgeParameters δ a θ) z=a•normal θ+edgeForward δ θ hδ z:=by
  rw [edgeForward_apply]
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalizedAffine,edgeParameters,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,normal,tangent] <;> ring

lemma edgePoly_eq (δ a θ:ℝ) (hδ:0<δ) (z:Plane):
    normalizedPoly (edgeParameters δ a θ) z=radialDeficit (a•normal θ+edgeForward δ θ hδ z)/δ^2:=by
  rw [edgeForward_apply]
  unfold normalizedPoly radialDeficit
  simp [edgeParameters,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,normal,tangent]
  field_simp [hδ.ne']
  linear_combination (a^2+2*a*δ^2*z 1+δ^4*(z 1)^2+δ^2*(z 0)^2)*(Real.cos_sq_add_sin_sq θ)

def edgeBase (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (δ a θ:ℝ):𝓢(Plane,ℂ):=
  normalizedPacketSchwartz boundaryProfile Q boundaryProfile_smooth hQ
    boundaryUBump boundaryVBump (edgeParameters δ a θ)

def edgePacket (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (δ a θ:ℝ) (hδ:0<δ):Spectrum:=
  (spectrumOfSchwartz (pullSchwartz (edgeNormalization δ θ hδ) (edgeBase Q hQ δ a θ))).translate (a•normal θ)

lemma edgePacket_apply (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (J:ℕ) (a θ:ℝ) (ξ:Plane):
    edgePacket Q hQ (coarseH J) a θ (coarseH_pos J) ξ =
      ↑(boundaryFn J ξ*Q ξ*
        boundaryUBump (tac θ (ξ-a•normal θ)/(coarseH J))*
        boundaryVBump (coord θ (ξ-a•normal θ)/(coarseH J)^2)):=by
  let δ:=coarseH J
  let hδ:=coarseH_pos J
  let z:=edgeNormalization δ θ hδ (ξ-a•normal θ)
  have he:edgeForward δ θ hδ z=ξ-a•normal θ:=LinearEquiv.apply_symm_apply _ _
  have hE:a•normal θ+edgeForward δ θ hδ z=ξ:=by rw [he];abel
  change normalizedPacketFamily boundaryProfile Q boundaryUBump boundaryVBump (edgeParameters δ a θ,z)=_
  unfold normalizedPacketFamily
  rw [edgeAffine_eq δ a θ hδ,edgePoly_eq δ a θ hδ,hE]
  have H:=edgeNormalization_apply δ θ hδ (ξ-a•normal θ)
  change z=!₂[tac θ (ξ-a•normal θ)/δ,coord θ (ξ-a•normal θ)/δ^2] at H
  rw [H]
  rfl

lemma edgePacket_support (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (J:ℕ) (a θ:ℝ) (ξ:Plane)
    (h:ξ-a•normal θ∉rectangle (coarseH J) ((coarseH J)^2) θ 30001):
    edgePacket Q hQ (coarseH J) a θ (coarseH_pos J) ξ=0:=by
  rw [edgePacket_apply]
  have hδ:=coarseH_pos J
  change ¬(|tac θ (ξ-a•normal θ)|≤30001*coarseH J∧|coord θ (ξ-a•normal θ)|≤30001*(coarseH J)^2) at h
  by_cases hU : |tac θ (ξ-a•normal θ)|≤30001*coarseH J
  · have hV : 30001*(coarseH J)^2 < |coord θ (ξ-a•normal θ)|:=lt_of_not_ge (fun hh=>h ⟨hU,hh⟩)
    have H:boundaryVBump (coord θ (ξ-a•normal θ)/(coarseH J)^2)=0:=by
      apply boundaryVBump.zero_of_le_dist
      change (30001:ℝ)≤dist _ 0
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos hδ)]
      exact ((le_div_iff₀ (sq_pos_of_pos hδ)).mpr hV.le)
    simp [H]
  · have hU' : 30001*coarseH J < |tac θ (ξ-a•normal θ)|:=lt_of_not_ge hU
    have H:boundaryUBump (tac θ (ξ-a•normal θ)/(coarseH J))=0:=by
      apply boundaryUBump.zero_of_le_dist
      change (169:ℝ)≤dist _ 0
      rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hδ]
      exact (le_div_iff₀ hδ).mpr (by linarith [hU',hδ])
    simp [H]

lemma edgePacket_cutoff_eq (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    {N:ℕ} (hN:128≤N) {α:ℝ} {j:ℤ} (hj:j∈upperEdges N α)
    {J:ℕ} (hd:coarseH J≤1/1024) (h1:1/(N:ℝ)≤coarseH J) (h2:coarseH J≤2/(N:ℝ))
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) {ξ:Plane}
    (hx:ξ 0∈Icc (edgeLeft N α j) (edgeRight N α j)):
    edgePacket Q hQ (coarseH J) (apothem N) (normalAngle N α j) (coarseH_pos J) ξ=↑(boundaryFn J ξ*Q ξ):=by
  by_cases hB:boundaryFn J ξ=0
  · rw [edgePacket_apply,hB];simp
  by_cases hQ0:Q ξ=0
  · rw [edgePacket_apply,hQ0];simp
  have H:=edge_local_coordinates hN hj hd h1 h2 (show ξ∈edgeArcCell N α J j from ⟨hx,hQsup ξ hQ0,hB⟩)
  have hδ:=coarseH_pos J
  have HU:boundaryUBump (tac (normalAngle N α j) (ξ-edgeCenter N α j)/coarseH J)=1:=by
    apply boundaryUBump.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos hδ]
    change _≤(168:ℝ)
    exact (div_le_iff₀ hδ).mpr H.1
  have HV:boundaryVBump (coord (normalAngle N α j) (ξ-edgeCenter N α j)/(coarseH J)^2)=1:=by
    apply boundaryVBump.one_of_mem_closedBall
    rw [mem_closedBall,dist_zero_right,Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos hδ)]
    change _≤(30000:ℝ)
    exact (div_le_iff₀ (sq_pos_of_pos hδ)).mpr H.2
  rw [edgePacket_apply]
  rw [←show edgeCenter N α j=apothem N•normal (normalAngle N α j) from rfl,HU,HV,mul_one,mul_one]

theorem actual_edge_kernel_uniform (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q):
    ∃ C:ℝ,0≤C∧∀ {N:ℕ} (hN:128≤N) (δ θ:ℝ) (hδ:0<δ),δ≤1→1/(N:ℝ)≤δ→∀ z,
      ‖(edgePacket Q hQ δ (apothem N) θ hδ).inverse z‖≤C*kernelP δ (δ^2) θ z:=by
  obtain ⟨B,hB,HB⟩:=normalizedPacket_uniform_energy boundaryProfile Q boundaryProfile_smooth hQ boundaryUBump boundaryVBump 16
  refine ⟨729*B,by positivity,?_⟩
  intro N hN δ θ hδ hd hd' z
  let a:=apothem N
  let A:=edgeNormalization δ θ hδ
  let p:=edgeParameters δ a θ
  let s:=edgeBase Q hQ δ a θ
  have hP:=edgeParameters_bound hN hδ hd hd' (θ:=θ)
  have H:=actual_kernel_decay s hB (by simpa [s,edgeBase,p,partialIter] using HB p hP 0 0 1 (by norm_num) (by norm_num) (by norm_num))
    (fun i=>by simpa [s,edgeBase,p] using HB p hP i 6 1 (by norm_num) (by norm_num) (by norm_num))
  unfold edgePacket
  rw [Spectrum.inverse_translate_norm,actual_linear_kernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (jacobian_pos A)]
  change jacobian A*‖(spectrumOfSchwartz s).inverse (LinearMap.adjoint A.symm.toLinearMap z)‖≤_
  rw [edgeNormalization_jacobian,edgeNormalization_adjoint]
  have HH:=mul_le_mul_of_nonneg_left (H (!₂[δ*tac θ z,δ^2*coord θ z])) (by positivity:0≤δ*δ^2)
  refine HH.trans_eq ?_
  unfold kernelP weight weightScale
  simp [abs_mul,abs_of_pos hδ,abs_of_nonneg (sq_nonneg δ)]
  ring

end
end R210.Actual
