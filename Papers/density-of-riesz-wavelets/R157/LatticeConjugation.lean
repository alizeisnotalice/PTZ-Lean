import R157.RieszSynthesis
namespace R157
open Set Filter Real MeasureTheory
open scoped ENNReal Topology BigOperators lp
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}

def translateVectorAct (v:X (d+1)):FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  measureEmbedding_L2_equiv (translate_measurableEmbedding v) (measurePreserving_add_right volume v)
lemma translateVectorAct_ae (v:X (d+1))(f:FreqL2 (d+1)):
    translateVectorAct v f=ᵐ[volume] fun x=>f (x+v):=measureEmbedding_L2_equiv_apply _ _ _
def latticeAffine (A M:Aut (d+1))(j:ℤ)(k:ZVec (d+1)):FreqL2 (d+1)≃ₗᵢ[ℂ]FreqL2 (d+1):=
  (translateVectorAct (M (latticeVec k))).trans (normalizedLinearAct (A^j))
lemma latticeAffine_ae (A M:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:FreqL2 (d+1)):
    latticeAffine A M j k f=ᵐ[volume] (fun x=>(Real.sqrt ((detAbs A)^j):ℂ)*f ((A^j) x+M (latticeVec k))) :=by
  have h:=normalizedLinearAct_ae (A^j) (translateVectorAct (M (latticeVec k)) f)
  have hT:=(dilation_quasi (A^j)).ae_eq (translateVectorAct_ae (M (latticeVec k)) f)
  exact h.trans (hT.mono (fun x hx=>by
    simp only [Function.comp_apply] at hx
    change (Real.sqrt (detAbs (A^j)):ℂ)*translateVectorAct (M (latticeVec k)) f ((A^j) x)=_
    change _=(Real.sqrt ((detAbs A)^j):ℂ)*f ((A^j) x+M (latticeVec k))
    rw [detAbs_zpow,hx]))

def ActualLatticeRieszWavelet (A M:Aut (d+1))(g:FreqL2 (d+1)):Prop:=
  ∃ U:ℓ²(WaveIndex (d+1),ℂ)≃L[ℂ]FreqL2 (d+1),
    ∀v:WaveIndex (d+1),U (lp.single 2 v 1)=latticeAffine A M v.1 v.2 g
lemma expansive_similarity (A M:Aut (d+1))(hA:Expansive A):Expansive (M⁻¹*A*M):=by
  let U:(CX (d+1)→L[ℂ]CX (d+1))ˣ:=⟨complexify M,complexify M⁻¹,complexify_mul_inv M,complexify_inv_mul M⟩
  intro lam hlam
  rw [complexify_mul,complexify_mul] at hlam
  change lam∈spectrum ℂ ((U⁻¹: (CX (d+1)→L[ℂ]CX (d+1))ˣ)*complexify A*U) at hlam
  rw [spectrum.units_conjugate'] at hlam
  exact hA lam hlam
lemma similarity_zpow (A M:Aut (d+1))(j:ℤ):(M⁻¹*A*M)^j=M⁻¹*A^j*M:=by
  exact (conj_zpow (a:=M⁻¹) (b:=A) (i:=j)).trans (by rw [inv_inv])
lemma similarity_detAbs (A M:Aut (d+1)):detAbs (M⁻¹*A*M)=detAbs A:=by
  rw [detAbs_mul,detAbs_mul,detAbs_inv,mul_assoc,mul_comm (detAbs A),←mul_assoc,inv_mul_cancel₀ (detAbs_pos M).ne',one_mul]

theorem actual_lattice_conjugacy (A M:Aut (d+1))(j:ℤ)(k:ZVec (d+1))(f:FreqL2 (d+1)):
    normalizedLinearAct M (latticeAffine A M j k f)=
      actualSpatialAffine (M⁻¹*A*M) j k (normalizedLinearAct M f):=by
  apply Lp.ext
  have hL:=normalizedLinearAct_ae M (latticeAffine A M j k f)
  have hLa:=(dilation_quasi M).ae_eq (latticeAffine_ae A M j k f)
  let B:=M⁻¹*A*M
  have hR:=actualSpatialAffine_ae B j k (normalizedLinearAct M f)
  have hQuasi:QuasiMeasurePreserving (fun x:X (d+1)=>(B^j) x+latticeVec k) volume volume:=
    (measurePreserving_add_right volume (latticeVec k)).quasiMeasurePreserving.comp (dilation_quasi (B^j))
  have hRb:=hQuasi.ae_eq (normalizedLinearAct_ae M f)
  filter_upwards [hL,hLa,hR,hRb] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h2 h4
  change _ = actualSpatialAffine B j k (normalizedLinearAct M f) x
  rw [h1,h2,h3,h4]
  have hMat:M ((B^j) x+latticeVec k)=(A^j) (M x)+M (latticeVec k):=by
    rw [map_add,show B^j=M⁻¹*A^j*M by exact similarity_zpow A M j,←aut_mul_apply]
    congr 1
    have H:M*(M⁻¹*A^j*M)=A^j*M:=by group
    rw [H,aut_mul_apply]
  rw [hMat,show detAbs B=detAbs A from similarity_detAbs A M]
  ring

theorem actual_lattice_riesz_conjugacy (A M:Aut (d+1))(g:FreqL2 (d+1)):
    ActualLatticeRieszWavelet A M g↔ActualRieszWavelet (M⁻¹*A*M) (normalizedLinearAct M g):=by
  constructor
  · rintro ⟨U,hU⟩
    refine ⟨U.trans (normalizedLinearAct M).toContinuousLinearEquiv,?_⟩
    intro v
    change normalizedLinearAct M (U (lp.single 2 v 1))=_
    rw [hU,actual_lattice_conjugacy]
  · rintro ⟨U,hU⟩
    refine ⟨U.trans (normalizedLinearAct M).symm.toContinuousLinearEquiv,?_⟩
    intro v
    change (normalizedLinearAct M).symm (U (lp.single 2 v 1))=_
    rw [hU,←actual_lattice_conjugacy,(normalizedLinearAct M).symm_apply_apply]
end
end R157
