import R339.CSWZFurstRegularStep
import R339.CSWZFurstRecursiveScalar
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def RegularCommonAt (k m l:ℕ)(t γ u b:ℝ):Prop:=
    ∀P:Finset (Param (k+m)),RegularGridSupport l P t ((dyScale l)^(-b)) →
    ∀D:Finset (Lattice (k*m)),D.Nonempty→(∀g∈D,∀i,|gridCenter (dyScale l) g i|≤1)→
    directionGridSpread l D γ ((dyScale l)^(-b)) →
    ∀M:ℕ,0<M→(dyScale l)^b*(D.card:ℝ)≤M →
    ∀S:Param (k+m)→Finset (Lattice (k*m)),(∀p∈P,S p⊆D∧(S p).card=M)→
      (M:ℝ)*(dyScale l)^(-u)/2≤(affineGridFamily l P S).card

lemma regularGridSupport_mono {d j:ℕ}{P:Finset (Param d)}{t C C':ℝ}(h:C≤C')(H:RegularGridSupport j P t C):
    RegularGridSupport j P t C':=by
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),fun x r R hr hR=>
    (H.2.2.2.2 x r R hr hR).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (div_nonneg (((dyScale_pos j).le.trans hr).trans hR) ((dyScale_pos j).le.trans hr)) _))⟩

def stickyDirectionLoss (N:ℕ):ℕ:=16*furstLoss N*(N+1)
def stickyDirectionCap (k m l:ℕ):ℕ:=2^((l+2)*(k*m))
def stickyPathLoss (k m N:ℕ)(κ:ℝ):ℝ:=2*(furstProductLoss k m N:ℝ)*(stickyDirectionLoss N:ℝ)^κ
lemma stickyPathLoss_pos (k m N:ℕ)(κ:ℝ):0<stickyPathLoss k m N κ:=by unfold stickyPathLoss stickyDirectionLoss furstProductLoss furstLoss;positivity

def StickyPathWitness (k m j l h M N:ℕ)(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))(u κ:ℝ):Prop:=
  ∃p∈P,∃g:Lattice (k*m),∃Hz Mz:ℕ,0<Hz∧0<Mz∧Mz≤stickyDirectionCap k m l∧
    Hz≤((S p).filter fun v=>directionParent j l v=g).card∧
    M≤stickyDirectionLoss N*Hz*Mz∧
    (dyScale l)^(-u*(h:ℝ))*((Mz:ℝ)/(stickyDirectionCap k m l:ℝ))^κ ≤
      stickyPathLoss k m N κ^h*((affineGridFamily j P S).card:ℝ)/(M:ℝ)

lemma sticky_reserve_next {K C Cmax:ℝ}(hK:1≤K)(hC:1≤C)(h:ℕ)
    (hR:(K*C)^(2^(h+1))≤Cmax):
    K*C^2≤Cmax∧(K*(K*C^2))^(2^h)≤Cmax:=by
  have hK0:0≤K:=by linarith
  have hC0:0≤C:=by linarith
  have hKC:1≤K*C:=one_le_mul_of_one_le_of_one_le hK hC
  have H':(K*C)^2≤(K*C)^(2^(h+1)):=pow_le_pow_right₀ hKC (by
    rw [pow_succ]
    have H:0<(2:ℕ)^h:=by positivity
    omega)
  refine ⟨?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_right hK (by positivity:0≤K*C^2)
    rw [one_mul,show K*(K*C^2)=(K*C)^2 by ring] at H
    exact H.trans (H'.trans hR)
  · rw [show K*(K*C^2)=(K*C)^2 by ring,←pow_mul,show 2*2^h=2^(h+1) by rw [pow_succ,Nat.mul_comm]]
    exact hR

lemma actual_grid_configuration_bound {k m j J:ℕ}(hj:j≤J)(P:Finset (Param (k+m)))
    (hP:P.Nonempty)(hG:GridPoints (dyScale j) P)(hU:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M:ℕ)(hS:∀p∈P,(S p).card=M)
    (hDir:∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m)):
    P.card*M≤2^((J+2)*(k+m+k*m))∧M≤2^((J+2)*(k+m+k*m)):=by
  have hPc:=unit_grid_card_closed P hG hU
  obtain ⟨p0,hp0⟩:=hP
  have hMc:=signed_grid_card (S p0) (j:=j) (fun g hg i=>abs_le.mpr ⟨by linarith [(hDir p0 hp0 g hg i).1],(hDir p0 hp0 g hg i).2⟩)
  rw [hS p0 hp0] at hMc
  have hN:P.card*M≤2^((J+2)*(k+m+k*m)):= (Nat.mul_le_mul hPc hMc).trans (by rw [←pow_add];apply Nat.pow_le_pow_right (by norm_num);nlinarith only [hj,Nat.zero_le k,Nat.zero_le m,Nat.zero_le (k*m),Nat.mul_le_mul_right (k+m+k*m) (show j+2≤J+2 by omega)])
  exact ⟨hN,(Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨p0,hp0⟩)).trans hN⟩

/-- The split exposes an actual original incident point and child
multiplicity for the preceding block: the next induction step
never assumes independence of directions. -/
theorem regular_step_first_witness {k m j n l M N:ℕ}(hlE:j-n=l)
    {P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{t γ C:ℝ}
    (R:FurstRegularStep k m j n l M N P S t γ C)(q:Param (k+m))(hq:q∈R.split.Q):
    ∃p∈P,∃g:Lattice (k*m),0<R.split.Hz q∧0<R.split.Mz q∧R.split.Mz q≤stickyDirectionCap k m l∧
      R.split.Hz q≤((S p).filter fun v=>directionParent j l v=g).card∧M≤stickyDirectionLoss N*R.split.Hz q*R.split.Mz q:=by
  let D:=R.split
  obtain ⟨z,hz⟩:=(R.zoom_regular q hq).1
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
  have hpP:=R.P0_sub (Finset.mem_filter.mp (D.W_sub q hq hp)).1
  have hMz:=D.Mz_pos q hq
  have hHz:=D.Hz_pos q hq
  obtain ⟨g,hg⟩:=Finset.card_pos.mp (by rw [D.Z_card q hq p hp];exact hMz)
  have hCap:D.Mz q≤stickyDirectionCap k m l:=by
    have H:=signed_grid_card (D.Z q p) (j:=j-n) (fun g hg i=>abs_le.mpr ⟨by linarith [(R.zoom_dir q hq p hp g hg i).1],(R.zoom_dir q hq p hp g hg i).2⟩)
    rwa [D.Z_card q hq p hp,hlE] at H
  have hHz':D.Hz q≤((S p).filter fun v=>directionParent j l v=g).card:=by
    have H:=D.zoom_multiplicity q hq p hp g hg
    rw [hlE] at H
    exact H.trans (Finset.card_le_card (Finset.filter_subset_filter _ (D.fine_sub q hq p hp)))
  exact ⟨p,hpP,g,hHz,hMz,hCap,hHz',D.zoom_size q hq⟩

/-- Multiply the actual normalized split inequality and adjacent
gain, preserving the cardinality ratio as a telescoping potential. -/
lemma sticky_path_scalar_step {δ u κ m mn Dmax Fc Fz F0 Mc M P L:ℝ}{h:ℕ}
    (hδ:0 < δ)(hm:0 < m)(hmn:0 < mn)(hD:0 < Dmax)(hM:0 < M)(hMc:0 < Mc)(hP:0 < P)(hL:0 < L)
    (hF0:0 ≤ F0)(hFz:0 ≤ Fz)(hFc:0 ≤ Fc)(hκ:0 ≤ κ)
    (hProd:Fc*Fz*M≤P*F0*Mc*m)
    (hRec:δ^(-u*(h:ℝ))*(mn/Dmax)^κ≤(P*L)^h*(Fc/Mc))
    (hGain:δ^(-u)*(m/mn)^κ≤L*(Fz/m)):
    δ^(-u*((h+1:ℕ):ℝ))*(m/Dmax)^κ ≤(P*L)^(h+1)*(F0/M):=by
  have hRatio: (Fc/Mc)*(Fz/m) ≤ P*(F0/M):=by
    rw [div_mul_div_comm, ←mul_div_assoc]
    exact (div_le_div_iff₀ (mul_pos hMc hm) hM).2 (by convert hProd using 1 <;> ring)
  have H:=mul_le_mul hRec hGain (by positivity) (by positivity)
  have H1:((mn/Dmax)^κ)*((m/mn)^κ)=(m/Dmax)^κ:=by
    rw [←Real.mul_rpow (div_nonneg hmn.le hD.le) (div_nonneg hm.le hmn.le)]
    congr 1
    field_simp <;> ring
  have H2:δ^(-u*(h:ℝ))*(mn/Dmax)^κ*(δ^(-u)*(m/mn)^κ)=
      δ^(-u*((h+1:ℕ):ℝ))*(m/Dmax)^κ:=by
    rw [show δ^(-u*(h:ℝ))*(mn/Dmax)^κ*(δ^(-u)*(m/mn)^κ)=
      (δ^(-u*(h:ℝ))*δ^(-u))*((mn/Dmax)^κ*(m/mn)^κ) by ring,H1,←Real.rpow_add hδ]
    push_cast
    congr 2
    ring
  rw [H2] at H
  refine H.trans ?_
  calc
    _=(P*L)^h*L*((Fc/Mc)*(Fz/m)):=by ring
    _≤(P*L)^h*L*(P*(F0/M)):=mul_le_mul_of_nonneg_left hRatio (by positivity)
    _=_:=by rw [pow_succ];ring

end
end R339.CSWZ
