import R157.HardyConstantSynthesis
import R157.HardyChainAdjoint
namespace R157
open Set Filter Finset Function
open scoped Topology ENNReal lp InnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d m n s:ℕ}{A:Aut (d+1)}

def appendChannel (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m):
    VChannel (n+s)→L[ℂ]VChannel m:=
  finiteRankColumns (Fin.addCases (fun i=>B (channelBasis n i)) (fun j=>Q (channelBasis s j)))
lemma appendChannel_left (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m)(i:Fin n):
    appendChannel B Q (channelBasis (n+s) (i.castAdd s))=B (channelBasis n i):=by
  rw [appendChannel,finiteRankColumns_basis]
  simp
lemma appendChannel_right (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m)(j:Fin s):
    appendChannel B Q (channelBasis (n+s) (j.natAdd n))=Q (channelBasis s j):=by
  rw [appendChannel,finiteRankColumns_basis]
  simp
lemma appendChannel_energy (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m):
    (∑i:Fin (n+s),‖appendChannel B Q (channelBasis (n+s) i)‖^2)=
      (∑i:Fin n,‖B (channelBasis n i)‖^2)+(∑j:Fin s,‖Q (channelBasis s j)‖^2):=by
  rw [Fin.sum_univ_add]
  simp only [appendChannel_left,appendChannel_right]

def appendHardyData (P:HardyMatrixData m n)(Q:HardyMatrixData m s):HardyMatrixData m (n+s) where
  coeff j:=appendChannel (P.coeff j) (Q.coeff j)
  H2:=by
    simp only [appendChannel_energy]
    exact P.H2.add Q.H2

lemma channel_ext_of_basis (B Q:VChannel n→L[ℂ]VChannel m)
    (h:∀i,B (channelBasis n i)=Q (channelBasis n i)):B=Q:=by
  apply ContinuousLinearMap.ext
  intro v
  have H:∑i:Fin n,v i•channelBasis n i=v:=(EuclideanSpace.basisFun (Fin n) ℂ).sum_repr _
  rw [←H,map_sum,map_sum]
  simp_rw [map_smul,h]
lemma appendChannel_zero_iff (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m):
    appendChannel B Q=0↔B=0 ∧ Q=0:=by
  constructor
  · intro h
    constructor
    · apply channel_ext_of_basis
      intro i
      have H:=DFunLike.congr_fun h (channelBasis (n+s) (i.castAdd s))
      simpa [appendChannel_left] using H
    · apply channel_ext_of_basis
      intro j
      have H:=DFunLike.congr_fun h (channelBasis (n+s) (j.natAdd n))
      simpa [appendChannel_right] using H
  · rintro ⟨rfl,rfl⟩
    apply channel_ext_of_basis
    intro i
    refine Fin.addCases (fun j=>?_ ) (fun j=>?_) i
    · rw [appendChannel_left];rfl
    · rw [appendChannel_right];rfl
lemma channel_from_columns (B:VChannel n→L[ℂ]VChannel m):
    finiteRankColumns (fun i=>B (channelBasis n i))=B:=by
  apply channel_ext_of_basis
  intro i
  rw [finiteRankColumns_basis]
lemma appendChannel_gram (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m):
    (appendChannel B Q).comp (appendChannel B Q).adjoint=B.comp B.adjoint+Q.comp Q.adjoint:=by
  let u:Fin (n+s)→VChannel m:=Fin.addCases (fun i=>B (channelBasis n i)) (fun j=>Q (channelBasis s j))
  change (finiteRankColumns u).comp (finiteRankColumns u).adjoint=_
  rw [finiteRankColumns_gram,Fin.sum_univ_add]
  have hb:=finiteRankColumns_gram (fun i:Fin n=>B (channelBasis n i))
  have hq:=finiteRankColumns_gram (fun j:Fin s=>Q (channelBasis s j))
  rw [channel_from_columns] at hb hq
  simp only [u,Fin.addCases_left,Fin.addCases_right]
  exact congrArg₂ (·+·) hb.symm hq.symm

lemma appendChannel_adjoint_energy (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m)(v:VChannel m):
    ‖(appendChannel B Q).adjoint v‖^2=‖B.adjoint v‖^2+‖Q.adjoint v‖^2:=by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi
  · congr 1
    rw [←channelBasis_inner,←channelBasis_inner,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right,appendChannel_left]
  · congr 1
    rw [←channelBasis_inner,←channelBasis_inner,ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right,appendChannel_right]

def HardyConstant (P:HardyMatrixData m n):Prop:=∀j:ℕ,0<j→P.coeff j=0
lemma HardyMatrixData_coeff_ext (P Q:HardyMatrixData m n)(h:P.coeff=Q.coeff):P=Q:=by
  cases P
  cases Q
  cases h
  rfl
lemma hardy_constant_eq (P:HardyMatrixData m n)(h:HardyConstant P):
    P=constantHardyData (P.coeff 0):=by
  apply HardyMatrixData_coeff_ext
  funext j
  by_cases hj:j=0
  · subst j;rw [constantHardyData_coeff_zero]
  · rw [h j (Nat.pos_iff_ne_zero.mpr hj),constantHardyData_coeff_pos _ (Nat.pos_iff_ne_zero.mpr hj)]
lemma appendConstantHardyData (B:VChannel n→L[ℂ]VChannel m)(Q:VChannel s→L[ℂ]VChannel m):
    appendHardyData (constantHardyData B) (constantHardyData Q)=constantHardyData (appendChannel B Q):=by
  apply HardyMatrixData_coeff_ext
  funext j
  change appendChannel ((constantHardyData B).coeff j) ((constantHardyData Q).coeff j)=_
  by_cases hj:j=0
  · subst j;simp only [constantHardyData_coeff_zero]
  · rw [constantHardyData_coeff_pos _ (Nat.pos_iff_ne_zero.mpr hj),constantHardyData_coeff_pos _ (Nat.pos_iff_ne_zero.mpr hj),
      constantHardyData_coeff_pos _ (Nat.pos_iff_ne_zero.mpr hj)]
    exact (appendChannel_zero_iff _ _).2 ⟨rfl,rfl⟩

/-- Actual Parseval completion proposition on the fixed physical
reference and the literal appended Hardy generators. -/
def ActualHardyParseval (R:ReferenceMultiwavelet A m)(P:HardyMatrixData m n):Prop:=
    ∃S:ℓ²(MultiIndex (d+1) n,ℂ)→L[ℂ]FreqL2 (d+1),HardyPhysicalSynthesis R P S ∧ 
      ∀y:FreqL2 (d+1),‖S.adjoint y‖=‖y‖

variable (R:ReferenceMultiwavelet A m)(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
variable (hA:IntegerCompatible A M)(hexp:Expansive A)
include hA hexp

theorem actual_parseval_completion_necessary (P:HardyMatrixData m n)(Q:HardyMatrixData m s)
    (h:ActualHardyParseval R (appendHardyData P Q)):
    HardyConstant P ∧ HardyConstant Q ∧ 
      (P.coeff 0).comp (P.coeff 0).adjoint+(Q.coeff 0).comp (Q.coeff 0).adjoint=1:=by
  obtain ⟨S,hS,hIso⟩:=h
  obtain ⟨h0,hPos⟩:=actual_physical_Hardy_parseval_constant M R (appendHardyData P Q) hA hexp S hS hIso
  have hBoth:∀j:ℕ,0<j→P.coeff j=0 ∧ Q.coeff j=0:=by
    intro j hj
    exact (appendChannel_zero_iff (P.coeff j) (Q.coeff j)).1 (hPos j hj)
  refine ⟨fun j hj=>(hBoth j hj).1,fun j hj=>(hBoth j hj).2,?_⟩
  let B:=appendChannel (P.coeff 0) (Q.coeff 0)
  have hI:∀v:VChannel m,‖B.adjoint v‖=‖v‖:=h0
  have hEq:=(B.adjoint).norm_map_iff_adjoint_comp_self.1 hI
  rw [ContinuousLinearMap.adjoint_adjoint] at hEq
  exact (appendChannel_gram (P.coeff 0) (Q.coeff 0)).symm.trans hEq

omit hexp in
theorem actual_parseval_completion_from_constant (P:VChannel n→L[ℂ]VChannel m)
    (Q:VChannel s→L[ℂ]VChannel m)(h:P.comp P.adjoint+Q.comp Q.adjoint=1):
    ActualHardyParseval R (appendHardyData (constantHardyData P) (constantHardyData Q)):=by
  let B:=appendChannel P Q
  have hEq:B.comp B.adjoint=1:=(appendChannel_gram P Q).trans h
  have hIso:∀v:VChannel m,‖B.adjoint v‖=‖v‖:=by
    have hI:(B.adjoint).adjoint.comp B.adjoint=1:=by rw [ContinuousLinearMap.adjoint_adjoint,hEq]
    exact (B.adjoint).norm_map_iff_adjoint_comp_self.2 hI
  rw [appendConstantHardyData]
  exact ⟨constantPhysicalSynthesis R B,actual_constant_physical_synthesis R B M hA,
    actual_constant_physical_Parseval R B hIso⟩

/-- The original Prop. 6.3 Parseval part, including the exact
minimum number of appended columns, on the true physical frame
(not just a formal Hardy matrix model). -/
theorem actual_parseval_completion_exact (P:HardyMatrixData m n):
    ((∃s:ℕ,∃Q:HardyMatrixData m s,ActualHardyParseval R (appendHardyData P Q))↔
      HardyConstant P ∧ (∀v:VChannel m,‖(P.coeff 0).adjoint v‖ ≤ ‖v‖)) ∧ 
    (HardyConstant P→(∀v:VChannel m,‖(P.coeff 0).adjoint v‖ ≤ ‖v‖)→
      ∃Q:HardyMatrixData m (Module.finrank ℂ (1-(P.coeff 0).comp (P.coeff 0).adjoint).range),
        ActualHardyParseval R (appendHardyData P Q)) ∧ 
    (∀s:ℕ,∀Q:HardyMatrixData m s,ActualHardyParseval R (appendHardyData P Q)→
      Module.finrank ℂ (1-(P.coeff 0).comp (P.coeff 0).adjoint).range ≤ s):=by
  have hNec:∀s:ℕ,∀Q:HardyMatrixData m s,ActualHardyParseval R (appendHardyData P Q)→
    HardyConstant P ∧ (∀v:VChannel m,‖(P.coeff 0).adjoint v‖ ≤ ‖v‖) ∧ 
      Module.finrank ℂ (1-(P.coeff 0).comp (P.coeff 0).adjoint).range ≤ s:=by
    intro s Q h
    obtain ⟨hP,hQ,hGram⟩:=actual_parseval_completion_necessary R M hA hexp P Q h
    have hRow:∀v:VChannel m,‖(P.coeff 0).adjoint v‖ ≤ ‖v‖:=by
      intro v
      let B:=appendChannel (P.coeff 0) (Q.coeff 0)
      have hEq:B.comp B.adjoint=1:=(appendChannel_gram (P.coeff 0) (Q.coeff 0)).trans hGram
      have hIso:∀v:VChannel m,‖B.adjoint v‖=‖v‖:=by
        have H:(B.adjoint).adjoint.comp B.adjoint=1:=by rw [ContinuousLinearMap.adjoint_adjoint,hEq]
        exact (B.adjoint).norm_map_iff_adjoint_comp_self.2 H
      have H:=appendChannel_adjoint_energy (P.coeff 0) (Q.coeff 0) v
      change ‖B.adjoint v‖^2=_ at H
      rw [hIso] at H
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith [sq_nonneg (‖(Q.coeff 0).adjoint v‖)])
    exact ⟨hP,hRow,(actual_constant_parseval_completion (P.coeff 0) hRow).2 s (Q.coeff 0) hGram⟩
  have hSuf:HardyConstant P→(∀v:VChannel m,‖(P.coeff 0).adjoint v‖ ≤ ‖v‖)→
      ∃Q:HardyMatrixData m (Module.finrank ℂ (1-(P.coeff 0).comp (P.coeff 0).adjoint).range),
        ActualHardyParseval R (appendHardyData P Q):=by
    intro hP hRow
    obtain ⟨Q,hQ⟩:=(actual_constant_parseval_completion (P.coeff 0) hRow).1
    refine ⟨constantHardyData Q,?_⟩
    have H:=actual_parseval_completion_from_constant R M hA (P.coeff 0) Q hQ
    rwa [←hardy_constant_eq P hP] at H
  refine ⟨⟨?_ ,?_⟩,hSuf,fun s Q h=>(hNec s Q h).2.2⟩
  · rintro ⟨s,Q,h⟩
    exact ⟨(hNec s Q h).1,(hNec s Q h).2.1⟩
  · rintro ⟨hConst,hRow⟩
    obtain ⟨Q,hQ⟩:=hSuf hConst hRow
    exact ⟨_,Q,hQ⟩
end
end R157
