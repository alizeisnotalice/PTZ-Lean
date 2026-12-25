import R210.ActualTranslateSchwartz
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex Finset
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2600000

abbrev PacketParameter:=Fin 12→ℝ

def normalizedPoly (p:PacketParameter) (z:Plane):ℝ:=
  p 0+p 1*z 0+p 2*z 1+p 3*(z 0)^2+p 4*z 0*z 1+p 5*(z 1)^2

def normalizedAffine (p:PacketParameter) (z:Plane):Plane:=
  !₂[p 6+p 7*z 0+p 8*z 1,p 9+p 10*z 0+p 11*z 1]

def normalizedPacketFamily (F0:ℝ→ℝ) (Q:Plane→ℝ) (ω ν:ContDiffBump (0:ℝ))
    (p:PacketParameter×Plane):ℂ:=
  ↑(F0 (normalizedPoly p.1 p.2)*Q (normalizedAffine p.1 p.2)*ω (p.2 0)*ν (p.2 1))

def packetBox (ω ν:ContDiffBump (0:ℝ)):Set Plane:=
  {z| |z 0|≤ω.rOut∧|z 1|≤ν.rOut}

lemma packetBox_compact (ω ν:ContDiffBump (0:ℝ)):IsCompact (packetBox ω ν):=by
  apply (isCompact_closedBall (0:Plane) (ω.rOut+ν.rOut)).of_isClosed_subset
  · exact (isClosed_le (show Continuous (fun z:Plane=>|z 0|) by fun_prop) continuous_const).inter (isClosed_le (show Continuous (fun z:Plane=>|z 1|) by fun_prop) continuous_const)
  · intro x hx
    have H:=scale_ge_norm x
    change |x 0|≤ω.rOut∧|x 1|≤ν.rOut at hx
    rw [mem_closedBall,dist_zero_right]
    unfold weightScale at H
    linarith [hx.1,hx.2]

lemma normalizedPacket_smooth {F0:ℝ→ℝ} {Q:Plane→ℝ}
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)):
    ContDiff ℝ (↑(⊤:ℕ∞)) (normalizedPacketFamily F0 Q ω ν):=by
  have HP:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>normalizedPoly p.1 p.2):=by unfold normalizedPoly;fun_prop
  have HA:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>normalizedAffine p.1 p.2):=by
    unfold normalizedAffine
    apply contDiff_piLp'
    intro i;fin_cases i <;> simp <;> fun_prop
  have H1:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>ω (p.2 0)):=ω.contDiff.comp (by fun_prop)
  have H2:ContDiff ℝ (↑(⊤:ℕ∞)) (fun p:PacketParameter×Plane=>ν (p.2 1)):=ν.contDiff.comp (by fun_prop)
  unfold normalizedPacketFamily
  exact Complex.ofRealCLM.contDiff.comp (((hF.comp HP).mul (hQ.comp HA)).mul H1 |>.mul H2)

lemma normalizedPacket_support (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter) (z:Plane) (hz:z∉packetBox ω ν):
    normalizedPacketFamily F0 Q ω ν (p,z)=0:=by
  change ¬(|z 0|≤ω.rOut∧|z 1|≤ν.rOut) at hz
  by_cases h0:|z 0|≤ω.rOut
  · have h1:¬|z 1|≤ν.rOut:=fun h=>hz ⟨h0,h⟩
    have hV:ν (z 1)=0:=ν.zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact le_of_not_ge h1)
    simp [normalizedPacketFamily,hV]
  · have hV:ω (z 0)=0:=ω.zero_of_le_dist (by rw [Real.dist_eq,sub_zero];exact le_of_not_ge h0)
    simp [normalizedPacketFamily,hV]

def normalizedPacketSchwartz (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter):𝓢(Plane,ℂ):=
  parameterSlice (normalizedPacketFamily F0 Q ω ν) (normalizedPacket_smooth hF hQ ω ν)
    p (packetBox ω ν) (packetBox_compact ω ν) (normalizedPacket_support F0 Q ω ν p)

lemma normalizedPacketSchwartz_apply (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter) (z:Plane):
    normalizedPacketSchwartz F0 Q hF hQ ω ν p z=normalizedPacketFamily F0 Q ω ν (p,z):=rfl

lemma normalizedPacketSchwartz_tsupp (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter):
    tsupport (⇑(normalizedPacketSchwartz F0 Q hF hQ ω ν p))⊆packetBox ω ν:=by
  apply closure_minimal _ (packetBox_compact ω ν).isClosed
  intro z hz
  by_contra hh
  exact hz (normalizedPacket_support F0 Q ω ν p z hh)

lemma normalizedPacketSchwartz_compact (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (p:PacketParameter):
    HasCompactSupport (⇑(normalizedPacketSchwartz F0 Q hF hQ ω ν p)):=
  (packetBox_compact ω ν).of_isClosed_subset isClosed_closure (normalizedPacketSchwartz_tsupp F0 Q hF hQ ω ν p)

/-- Actual uniform derivative energies for the entire bounded polynomial
coefficient family, including the six-order and two-order kernels. -/
theorem normalizedPacket_uniform_energy (F0:ℝ→ℝ) (Q:Plane→ℝ)
    (hF:ContDiff ℝ (↑(⊤:ℕ∞)) F0) (hQ:ContDiff ℝ (↑(⊤:ℕ∞)) Q)
    (ω ν:ContDiffBump (0:ℝ)) (P:ℝ):
    ∃ B:ℝ,0≤B∧∀ p:PacketParameter,(∀ i,|p i|≤P)→∀ (i:Fin 2) (k l:ℕ),
      k≤6→1≤l→l≤2→
      (∫ x,‖partialIter i k (normalizedPacketSchwartz F0 Q hF hQ ω ν p) x‖^l)≤B:=by
  let U:=closedBall (0:PacketParameter) P
  have hU:IsCompact U:=isCompact_closedBall _ _
  have H (i:Fin 2) (k:Fin 7) (l:Fin 2):
      ∃ B:ℝ,0≤B∧∀ p∈U,(∫ x,‖partialIter i k.val (normalizedPacketSchwartz F0 Q hF hQ ω ν p) x‖^(l.val+1))≤B:=by
    exact uniform_derivative_energy (normalizedPacketFamily F0 Q ω ν) (normalizedPacket_smooth hF hQ ω ν)
      U hU (packetBox ω ν) (packetBox_compact ω ν) (fun p _=>normalizedPacket_support F0 Q ω ν p)
      i k (l.val+1) (by omega)
  choose B hB HB using H
  let C:=∑ i:Fin 2,∑ k:Fin 7,∑ l:Fin 2,B i k l
  refine ⟨C,Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun k _=>Finset.sum_nonneg (fun l _=>hB i k l))),?_⟩
  intro p hp i k l hk hl hl'
  have hP:p∈U:=by
    unfold U
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by linarith [hp 0,abs_nonneg (p 0)])).mpr (fun i=>by simpa [Real.norm_eq_abs] using hp i)
  let k':Fin 7:=⟨k,by omega⟩
  let l':Fin 2:=⟨l-1,by omega⟩
  have H0:=HB i k' l' p hP
  have hE:l'.val+1=l:=by unfold l';dsimp;omega
  rw [hE] at H0
  refine H0.trans ?_
  unfold C
  calc
    _≤∑ l:Fin 2,B i k' l:=Finset.single_le_sum (fun l _=>hB i k' l) (mem_univ l')
    _≤∑ k:Fin 7,∑ l:Fin 2,B i k l:=Finset.single_le_sum (fun k _=>sum_nonneg (fun l _=>hB i k l)) (mem_univ k')
    _≤_:=Finset.single_le_sum (fun i _=>sum_nonneg (fun k _=>sum_nonneg (fun l _=>hB i k l))) (mem_univ i)

end
end R210.Actual
