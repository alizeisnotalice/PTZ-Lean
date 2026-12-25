import R210.ActualEdgePackets
import R210.ActualStripPackets
import R210.ActualCenteredHalfspace
import R210.ActualSumSpectrum
namespace R210.Actual
open MeasureTheory Set Filter Finset Complex Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2600000

def boundarySymbol (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1) (J:ℕ):Symbol:=
  ⟨fun ξ=>↑(boundaryFn J ξ*Q ξ),Complex.continuous_ofReal.measurable.comp
    (((boundaryProfile_smooth.continuous.comp (by unfold radialDeficit;fun_prop:
      Continuous (fun ξ:Plane=>radialDeficit ξ/(coarseH J)^2))).mul hQ).measurable),⟨1,fun ξ=>by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_mul]
      exact (mul_le_mul (boundaryProfile_bound _) (hQb ξ) (abs_nonneg _) (by norm_num)).trans_eq (by ring)⟩⟩

def boundarySpectrum (s:Spectrum) (Q:Plane→ℝ) (hQ:Continuous Q) (hQb:∀ ξ,|Q ξ|≤1)
    (N:ℕ) (α:ℝ) (J:ℕ):Spectrum:=(s.apply (boundarySymbol Q hQ hQb J)).apply (polygonSymbol N α)

lemma edgeInterval_unique {N:ℕ} (hN:128≤N) (α:ℝ) (x:ℝ)
    {i k:Fin (edgeCount N α+1)}
    (hi:x∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)))
    (hk:x∈Ioc (edgeLeft N α (edgeNumber hN α k)) (edgeRight N α (edgeNumber hN α k))):i=k:=by
  rcases lt_trichotomy i k with h|h|h
  · have H:=upperEdge_disjoint hN (edgeNumber_mem hN α i) (edgeNumber_mem hN α k) (edgeNumber_strictMono hN α h)
    exfalso;linarith [hi.1,hk.2,H]
  · exact h
  · have H:=upperEdge_disjoint hN (edgeNumber_mem hN α k) (edgeNumber_mem hN α i) (edgeNumber_strictMono hN α h)
    exfalso;linarith [hk.1,hi.2,H]

lemma leftEdges_ae {N:ℕ} (hN:128≤N) (α:ℝ):
    ∀ᵐ ξ ∂(volume:Measure Plane),∀ i:Fin (edgeCount N α+1),ξ 0≠edgeLeft N α (edgeNumber hN α i):=by
  rw [ae_all_iff]
  intro i
  let c:Plane:=!₂[edgeLeft N α (edgeNumber hN α i),0]
  filter_upwards [coord_translate_ne_zero_ae 0 c] with ξ h
  change coord 0 (c-ξ)≠0 at h
  unfold coord at h
  simp [PiLp.sub_apply,c,sub_ne_zero] at h
  exact Ne.symm h

lemma edgeInterval_coverage {N:ℕ} (hN:128≤N) (α:ℝ) {x:ℝ}
    (hx:|x|≤98/100) (hE:∀ i:Fin (edgeCount N α+1),x≠edgeLeft N α (edgeNumber hN α i)):
    ∃ i:Fin (edgeCount N α+1), x∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)):=by
  obtain ⟨j,hj,H⟩:=upperEdge_coverage hN α hx
  obtain ⟨i,hi⟩:=edgeNumber_surj hN α j hj
  rw [←hi] at H
  exact ⟨i,lt_of_le_of_ne H.1 (hE i).symm,H.2⟩

def boundaryX {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (s:Spectrum) (i:Fin (edgeCount N α+1)):Spectrum:=
  (s.apply (stripPacket (coarseH J) (coarseH_pos J) (edgeMid N α (edgeNumber hN α i))).symbol).apply
    (horizontalInterval (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)))

def boundaryA {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (i:Fin (edgeCount N α+1)):Spectrum:=
  edgePacket Q hQ (coarseH J) (apothem N) (edgeAngle hN α i) (coarseH_pos J)

def boundaryG {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (s:Spectrum) (i:Fin (edgeCount N α+1)):Spectrum:=
  ((boundaryX hN α J s i).apply (boundaryA hN α J Q hQ i).symbol).apply
    (centeredHalfspace (edgeAngle hN α i) (edgeCenter N α (edgeNumber hN α i)))

lemma boundaryX_apply {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane):
    boundaryX hN α J s i ξ=
      (if ξ 0∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)) then 1 else 0)*
      (stripPacket (coarseH J) (coarseH_pos J) (edgeMid N α (edgeNumber hN α i)) ξ*s ξ):=rfl

lemma boundaryG_apply {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane):
    boundaryG hN α J Q hQ s i ξ=
      (if coord (normalAngle N α (edgeNumber hN α i)) ξ≤apothem N then 1 else 0)*
      (boundaryA hN α J Q hQ i ξ*boundaryX hN α J s i ξ):=by
  change centeredHalfspace (edgeAngle hN α i) (edgeCenter N α (edgeNumber hN α i)) ξ*
    (boundaryA hN α J Q hQ i ξ*boundaryX hN α J s i ξ)=_
  rw [edgeAngle_fin]
  change (if coord (normalAngle N α (edgeNumber hN α i)) (ξ-edgeCenter N α (edgeNumber hN α i))≤0 then 1 else 0) * _=_
  simp only [coord_sub,edgeCenter_coord,sub_nonpos]

lemma boundaryG_support {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane)
    (h:boundaryG hN α J Q hQ s i ξ≠0):
    ξ∈edgeArcCell N α J (edgeNumber hN α i):=by
  rw [boundaryG_apply,boundaryX_apply] at h
  have H0:ξ 0∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i)):=by
    by_contra H;simp [H] at h
  have H1:boundaryA hN α J Q hQ i ξ≠0:=by intro hh;simp [hh] at h
  unfold boundaryA at H1
  rw [edgePacket_apply] at H1
  have H2:Q ξ≠0:=by intro hh;simp [hh] at H1
  have H3:boundaryFn J ξ≠0:=by intro hh;simp [hh] at H1
  exact ⟨⟨H0.1.le,H0.2⟩,hQsup ξ H2,H3⟩

lemma boundaryG_value {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (hd:coarseH J≤1/1024)
    (hd1:1/(N:ℝ)≤coarseH J) (hd2:coarseH J≤2/(N:ℝ))
    (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (s:Spectrum) (i:Fin (edgeCount N α+1)) (ξ:Plane)
    (hx:ξ 0∈Ioc (edgeLeft N α (edgeNumber hN α i)) (edgeRight N α (edgeNumber hN α i))):
    boundaryG hN α J Q hQ s i ξ=boundarySpectrum s Q hQ.continuous hQb N α J ξ:=by
  let j:=edgeNumber hN α i
  have hj:=edgeNumber_mem hN α i
  rw [boundaryG_apply,boundaryX_apply,if_pos hx]
  have HA:boundaryA hN α J Q hQ i ξ=↑(boundaryFn J ξ*Q ξ):=by
    unfold boundaryA
    rw [edgeAngle_fin]
    exact edgePacket_cutoff_eq Q hQ hN hj hd hd1 hd2 hQsup ⟨hx.1.le,hx.2⟩
  rw [HA]
  change _=polygonSymbol N α ξ*(↑(boundaryFn J ξ*Q ξ)*s ξ)
  by_cases H0:boundaryFn J ξ=0
  · simp [H0]
  by_cases HQ:Q ξ=0
  · simp [HQ]
  have hy:=hQsup ξ HQ
  have H:=boundary_support_geometry (show coarseH J≤1/128 by linarith) H0 hy
  have hcoord:|ξ 0|≤apothem N:=H.1.trans (apothem_large hN)
  have Hmem:=actual_edge_membership (by omega:3≤N) α j (upperEdge_sin_pos hN hj) ξ ⟨hx.1.le,hx.2⟩ hcoord H.2.1
  have HP:stripPacket (coarseH J) (coarseH_pos J) (edgeMid N α j) ξ=1:=by
    apply stripPacket_one
    · have HH:=upperEdge_horizontal_close hN hj hd1 hd2 (show ξ 0∈Set.Icc _ _ from ⟨hx.1.le,hx.2⟩)
      have HE:edgeCenter N α j 0=edgeMid N α j:=by rw [edgeMid_eq];rfl
      rwa [HE] at HH
    · have hN2:=H.2.2.1
      have hM:=norm_plane_sq ξ
      nlinarith [sq_abs (ξ 1),sq_nonneg (ξ 0),norm_nonneg ξ,abs_nonneg (ξ 1)]
  rw [HP,one_mul,one_mul]
  change (if coord (normalAngle N α j) ξ≤apothem N then 1 else 0)*_=_
  by_cases hP:ξ∈polygon N α
  · rw [if_pos (Hmem.mp hP)]
    simp [polygonSymbol,hP]
  · rw [if_neg (fun h=>hP (Hmem.mpr h))]
    simp [polygonSymbol,hP]

lemma boundary_inverse_sum {N:ℕ} (hN:128≤N) (α:ℝ) (J:ℕ) (hd:coarseH J≤1/1024)
    (hd1:1/(N:ℝ)≤coarseH J) (hd2:coarseH J≤2/(N:ℝ))
    (Q:Plane→ℝ) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q) (hQb:∀ ξ,|Q ξ|≤1)
    (hQsup:∀ ξ,Q ξ≠0→1/4<ξ 1) (s:Spectrum) (x:Plane):
    (boundarySpectrum s Q hQ.continuous hQb N α J).inverse x=∑ i,(boundaryG hN α J Q hQ s i).inverse x:=by
  rw [←sumSpectrum_inverse]
  apply congrFun (Spectrum.inverse_eq_ae _ _ ?_)
  filter_upwards [leftEdges_ae hN α] with ξ hE
  change boundarySpectrum s Q hQ.continuous hQb N α J ξ=∑ i,boundaryG hN α J Q hQ s i ξ
  by_cases H0:boundaryFn J ξ=0
  · have H:∀ i,boundaryG hN α J Q hQ s i ξ=0:=by
      intro i;by_contra h;exact (boundaryG_support hN α J Q hQ hQsup s i ξ h).2.2 H0
    simp [H,boundarySpectrum,Spectrum.apply,boundarySymbol,H0]
  by_cases HQ:Q ξ=0
  · have H:∀ i,boundaryA hN α J Q hQ i ξ=0:=by intro i;unfold boundaryA;rw [edgePacket_apply];simp [HQ]
    have H':∀ i,boundaryG hN α J Q hQ s i ξ=0:=by intro i;rw [boundaryG_apply,H];simp
    simp [H',boundarySpectrum,Spectrum.apply,boundarySymbol,HQ]
  have H:=boundary_support_geometry (show coarseH J≤1/128 by linarith) H0 (hQsup ξ HQ)
  obtain ⟨i,hi⟩:=edgeInterval_coverage hN α H.1 hE
  rw [Finset.sum_eq_single i]
  · exact (boundaryG_value hN α J hd hd1 hd2 Q hQ hQb hQsup s i ξ hi).symm
  · intro k hk hne
    have H:ξ 0∉Ioc (edgeLeft N α (edgeNumber hN α k)) (edgeRight N α (edgeNumber hN α k)):=fun h=>hne (edgeInterval_unique hN α (ξ 0) h hi)
    rw [boundaryG_apply,boundaryX_apply,if_neg H]
    simp
  · simp

end
end R210.Actual
