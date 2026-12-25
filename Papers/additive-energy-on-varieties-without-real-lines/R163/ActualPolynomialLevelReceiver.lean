import R163.ActualCoerciveLinearPerturb
import Mathlib.Analysis.Convex.Topology

/-! A real polynomial zero-set receiver with a single smooth perturbed
low-degree level. All prescribed labels survive on the actual original
cut complement, with controlled high-degree coercive objective. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_real_gate_in_open {n:ℕ} {G:CoordRing n} (hG:G≠0)
    (U:Set (RealCoords n)) (hU:IsOpen U) (hne:U.Nonempty):
    ∃ x∈U,MvPolynomial.eval (realEmbed x) G≠0:=by
  by_contra H
  push_neg at H
  exact hG (complexPoly_zero_of_real_open G U hU hne H)

theorem actual_map_real_poly_degree {n:ℕ} (F:MvPolynomial (Fin n) ℝ):
    (MvPolynomial.map Complex.ofRealHom F).totalDegree=F.totalDegree:=by
  unfold MvPolynomial.totalDegree
  rw [MvPolynomial.support_map_of_injective _ Complex.ofReal_injective]

theorem actual_map_real_poly_ne {n:ℕ} {F:MvPolynomial (Fin n) ℝ} (hF:F≠0):
    MvPolynomial.map Complex.ofRealHom F≠0:=fun h=> hF (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa using h))

theorem actual_real_polynomial_deriv_eval {n:ℕ} (F:MvPolynomial (Fin n) ℝ) (x:RealCoords n) (i:Fin n):
    MvPolynomial.eval (realEmbed x) (pderiv i (MvPolynomial.map Complex.ofRealHom F))=
      Complex.ofReal (MvPolynomial.eval x (pderiv i F)):=by
  rw [MvPolynomial.pderiv_map,actual_map_real_eval]

theorem continuous_linearPerturb_parameter {n:ℕ} (x:RealCoords n):
    Continuous (fun b:RealCoords n=> MvPolynomial.eval x (linearPerturb b)):=by
  simp only [linearPerturb_eval]
  exact continuous_finset_sum _ (fun i _=> (continuous_apply i).mul continuous_const)

theorem actual_polynomial_level_receiver {n:ℕ} {T:Type*} [Fintype T] [Nonempty T]
    (F P:MvPolynomial (Fin (n+1)) ℝ) (hF:F≠0)
    (x:T → RealCoords (n+1)) (hx:∀ i,x i∈polynomialComplement P)
    (hxF:∀ i,MvPolynomial.eval (x i) F=0):
    ∃ (H Q:MvPolynomial (Fin (n+1)) ℝ) (e:ℝ),
      H.totalDegree ≤ max 1 (2*F.totalDegree)  ∧  Q.totalDegree ≤ 2*P.totalDegree+2  ∧ 
      (∀ z:ComplexCoords (n+1),MvPolynomial.eval z (MvPolynomial.map Complex.ofRealHom H)=(e:ℂ) → 
        ∃ i,MvPolynomial.eval z (pderiv i (MvPolynomial.map Complex.ofRealHom H))≠0)  ∧ 
      (complexStationarySet (MvPolynomial.map Complex.ofRealHom H) (MvPolynomial.map Complex.ofRealHom Q) (e:ℂ)).Finite  ∧ 
      (∀ z,0 < MvPolynomial.eval z Q → z∈polynomialComplement P)  ∧ 
      (∃ R:ℝ,∀ z:RealCoords (n+1),R < ‖z‖ → MvPolynomial.eval z Q ≤ 0)  ∧ 
      ∀ i,∃ y∈connectedComponentIn (polynomialComplement P) (x i),
        MvPolynomial.eval y H=e  ∧  0 < MvPolynomial.eval y Q := by
  classical
  let U:=polynomialComplement P
  obtain ⟨δ,hδ,hxδ⟩:=actual_coercive_positive_at_finite P x hx
  let Q0:=coercivePoly P δ
  let Q1:=coercivePoly P (2*δ)
  let V (i:T):Set (RealCoords (n+1)):=connectedComponentIn U (x i)∩{z|0 < MvPolynomial.eval z Q1}
  have hV:∀ i,IsOpen (V i):=fun i=> (polynomialComplement_open P).connectedComponentIn.inter
    (isOpen_lt continuous_const (MvPolynomial.continuous_eval Q1))
  have hxV:∀ i,x i∈V i:=fun i=> ⟨mem_connectedComponentIn (hx i),hxδ i⟩
  have hboxes:∀ i,∃ r:ℝ,0 < r ∧ Metric.ball (x i) r⊆V i:=fun i=> 
    Metric.isOpen_iff.mp (hV i) (x i) (hxV i)
  choose r hr hrsub using hboxes
  let H0:=F^2
  let HC0:=MvPolynomial.map Complex.ofRealHom H0
  have hb0:∀ i,∃ y∈Metric.ball (x i) (r i),0 < MvPolynomial.eval y H0:=by
    intro i
    obtain ⟨y,hy,hyF⟩:=actual_real_gate_in_open (actual_map_real_poly_ne hF) _ Metric.isOpen_ball ⟨x i,Metric.mem_ball_self (hr i)⟩
    rw [actual_map_real_eval] at hyF
    refine ⟨y,hy,?_⟩
    rw [show H0=F^2 from rfl,map_pow]
    exact sq_pos_of_ne_zero (fun H=> hyF (by rw [H,Complex.ofReal_zero]))
  choose x1 hx1 hx1H using hb0
  have hx0:∀ i,MvPolynomial.eval (x i) H0=0:=fun i=> by simp [H0,hxF]
  obtain ⟨i0,hi0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset T) (fun i=> MvPolynomial.eval (x1 i) H0) Finset.univ_nonempty
  let lo:=MvPolynomial.eval (x1 i0) H0/4
  let hi:=MvPolynomial.eval (x1 i0) H0/2
  have hlo:0 < lo:=div_pos (hx1H i0) (by norm_num)
  have hhi:lo < hi:=by dsimp [lo,hi];linarith [hx1H i0]
  have hhi1:∀ i,hi < MvPolynomial.eval (x1 i) H0:=fun i=> 
    (half_lt_self (hx1H i0)).trans_le (hmin i (Finset.mem_univ _))
  let B: Set (RealCoords (n+1)):={b|∀ i,MvPolynomial.eval (x i) (H0+linearPerturb b) < lo ∧ 
    hi < MvPolynomial.eval (x1 i) (H0+linearPerturb b)}
  have hB:IsOpen B:=by
    have he:B=(⋂ i:T,{b:RealCoords (n+1)|MvPolynomial.eval (x i) (H0+linearPerturb b) < lo ∧ 
      hi < MvPolynomial.eval (x1 i) (H0+linearPerturb b)}):=by ext b; simp [B]
    rw [he]
    apply isOpen_iInter_of_finite
    intro i
    change IsOpen ({b:RealCoords (n+1)|MvPolynomial.eval (x i) (H0+linearPerturb b) < lo}∩
      {b:RealCoords (n+1)|hi < MvPolynomial.eval (x1 i) (H0+linearPerturb b)})
    simp only [map_add]
    exact (isOpen_lt (continuous_const.add (continuous_linearPerturb_parameter _)) continuous_const).inter
      (isOpen_lt continuous_const (continuous_const.add (continuous_linearPerturb_parameter _)))
  have hB0:(0:RealCoords (n+1))∈B:=by
    intro i
    simp only [map_add,linearPerturb_eval,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,hx0]
    exact ⟨hlo,hhi1 i⟩
  obtain ⟨G,hG,hGf⟩:=actual_regular_gradient_gate HC0
  obtain ⟨b,hb,hbG⟩:=actual_real_gate_in_open hG B hB ⟨0,hB0⟩
  let H:=H0+linearPerturb b
  let HC:=MvPolynomial.map Complex.ofRealHom H
  have hHC:HC=HC0+linearPerturb (realEmbed b):=by simp [HC,HC0,H,linearPerturb_map]
  have hsing:({z:ComplexCoords (n+1)|∀ i,MvPolynomial.eval z (pderiv i HC)=0}:Set (ComplexCoords (n+1))).Finite:=by
    rw [hHC]
    exact hGf (realEmbed b) hbG
  let Bad:= (fun z:ComplexCoords (n+1)=> MvPolynomial.eval z HC) '' {z|∀ i,MvPolynomial.eval z (pderiv i HC)=0}
  have hBad:Bad.Finite:=hsing.image _
  let BadR: Set ℝ:=Complex.ofReal ⁻¹' Bad
  have hBadR:BadR.Finite:=hBad.preimage Complex.ofReal_injective.injOn
  let I:=Ioo lo hi\BadR
  have hI:IsOpen I:=isOpen_Ioo.sdiff hBadR.isClosed
  obtain ⟨e0,he0,he0B⟩:∃ e:ℝ,e∈Ioo lo hi ∧ e∉BadR:=(Set.Ioo_infinite hhi).exists_notMem_finite hBadR
  let A:=δ/(2*(n+1:ℝ))
  have hA:0 < A:=by dsimp [A];positivity
  let O: Set (RealCoords (n+2)):={w|w 0∈I ∧ ‖Fin.tail w‖ < A}
  have hO:IsOpen O:=by
    change IsOpen ((fun w:RealCoords (n+2)=> w 0)⁻¹'I∩{w:RealCoords (n+2)|‖Fin.tail w‖ < A})
    have ht:Continuous (fun w:RealCoords (n+2)=> Fin.tail w):=continuous_pi (fun i=> continuous_apply i.succ)
    exact ((continuous_apply 0).isOpen_preimage I hI).inter (isOpen_lt ht.norm continuous_const)
  have hOne:O.Nonempty:=⟨Fin.cons (α:=fun _=>ℝ) e0 0,by
    change Fin.cons (α:=fun _=>ℝ) e0 (0:RealCoords (n+1)) 0∈I ∧ ‖Fin.tail (Fin.cons (α:=fun _=>ℝ) e0 (0:RealCoords (n+1)))‖ < A
    simp only [Fin.cons_zero,Fin.tail_cons,norm_zero]
    exact ⟨⟨he0,he0B⟩,hA⟩⟩
  let QC0:=MvPolynomial.map Complex.ofRealHom Q0
  obtain ⟨K,hK,hKf⟩:=actual_stationary_parameter_gate HC QC0
  obtain ⟨w,hw,hwK⟩:=actual_real_gate_in_open hK O hO hOne
  let e:=w 0
  let a:=Fin.tail w
  have hwe:w=Fin.cons e a:=(Fin.cons_self_tail w).symm
  have he: e∈I:=hw.1
  have ha:‖a‖ < A:=hw.2
  let Q:=Q0+linearPerturb a
  let QC:=MvPolynomial.map Complex.ofRealHom Q
  have hQC:QC=QC0+linearPerturb (realEmbed a):=by simp [QC,QC0,Q,linearPerturb_map]
  have hreg:∀ z:ComplexCoords (n+1),MvPolynomial.eval z HC=(e:ℂ)  → ∃ i,MvPolynomial.eval z (pderiv i HC)≠0:=by
    intro z hz
    by_contra Hbad
    push_neg at Hbad
    exact he.2 (show (e:ℂ)∈Bad from ⟨z,Hbad,hz⟩)
  have hfstat:(complexStationarySet HC QC (e:ℂ)).Finite:=by
    rw [hQC]
    apply hKf
    have heq:realEmbed w=Fin.cons (e:ℂ) (realEmbed a):=by funext i;cases i using Fin.cases  <;>  rfl
    rwa [heq] at hwK
  have hQpos:∀ z,0 < MvPolynomial.eval z Q → z∈U:=fun z hz=> 
    coercivePoly_pos_subset P (half_pos hδ) z (hz.trans_le (actual_coercive_linear_sandwich P δ hδ a ha z).2)
  obtain ⟨R,hR⟩:=coercivePoly_coercive P (half_pos hδ)
  have hQc:∀ z:RealCoords (n+1),R < ‖z‖ → MvPolynomial.eval z Q ≤ 0:=fun z hz=> 
    ((actual_coercive_linear_sandwich P δ hδ a ha z).2).trans (hR z hz)
  refine ⟨H,Q,e,?_,?_,hreg,hfstat,hQpos,⟨R,hQc⟩,?_⟩
  · apply (totalDegree_add _ _).trans
    exact max_le ((totalDegree_pow F 2).trans (by omega)) ((linearPerturb_degree b).trans (le_max_left _ _))
  · apply (totalDegree_add _ _).trans
    exact max_le (actual_coercivePoly_degree P δ) ((linearPerturb_degree a).trans (by omega))
  · intro i
    let l:ℝ → RealCoords (n+1):=fun t=> (1-t) • x i+t • x1 i
    have hl:Continuous l:=((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hstart:l 0=x i:=by simp [l]
    have hend:l 1=x1 i:=by simp [l]
    let f:ℝ → ℝ:=fun t=> MvPolynomial.eval (l t) H
    have hf:Continuous f:=(MvPolynomial.continuous_eval H).comp hl
    have hf0:f 0 < e:=by dsimp [f];rw [hstart];exact (hb i).1.trans he.1.1
    have hf1:e < f 1:=by dsimp [f];rw [hend];exact he.1.2.trans (hb i).2
    obtain ⟨t,ht,htf⟩:=intermediate_value_Icc (zero_le_one' ℝ) hf.continuousOn ⟨hf0.le,hf1.le⟩
    have htB:l t∈Metric.ball (x i) (r i):=by
      apply (convex_ball _ _).segment_subset (Metric.mem_ball_self (hr i)) (hx1 i)
      exact ⟨1-t,t,sub_nonneg.mpr ht.2,ht.1,by ring,rfl⟩
    have htV:=hrsub i htB
    exact ⟨l t,htV.1,htf,htV.2.trans_le (actual_coercive_linear_sandwich P δ hδ a ha (l t)).1⟩

end
end R163.Actual
