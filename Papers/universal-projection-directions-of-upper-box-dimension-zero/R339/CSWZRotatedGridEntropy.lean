import R339.CSWZFiniteLawConvolution
import R339.ActualSelectedGeometry
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d×Lattice d):=Classical.decEq _

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def orthGridCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ)(x:E):Lattice d:=
  fun i=>⌊(basisCoord b i x-a i)/h⌋
def orthGridEntropy {d:ℕ}(P:FinProbability E)(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ):ℝ:=
  partitionEntropy P.points P.weights (orthGridCode b a h)

lemma orthGrid_coordinate_bounds {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(x:E)(i:Fin d):
    a i+(orthGridCode b a h x i:ℝ)*h≤basisCoord b i x∧
      basisCoord b i x<a i+((orthGridCode b a h x i:ℝ)+1)*h:=by
  have H:=Int.floor_le ((basisCoord b i x-a i)/h)
  have H':=Int.lt_floor_add_one ((basisCoord b i x-a i)/h)
  exact ⟨by have :=(le_div_iff₀ hh).mp H;simpa [orthGridCode,add_comm] using (show a i+((⌊(basisCoord b i x-a i)/h⌋:ℤ):ℝ)*h≤basisCoord b i x by linarith),
    by have :=(div_lt_iff₀ hh).mp H';change basisCoord b i x<a i+((⌊(basisCoord b i x-a i)/h⌋:ℤ)+1)*h at *;linarith⟩

lemma orthGrid_same_cell_norm {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(x y:E)
    (he:orthGridCode b a h x=orthGridCode b a h y):‖x-y‖≤(d:ℝ)*h:=by
  refine (basis_norm_le_sum b (x-y)).trans ?_
  calc
    _≤∑_i:Fin d,h:=by
      apply Finset.sum_le_sum
      intro i _
      rw [map_sub,abs_le]
      have H1:=orthGrid_coordinate_bounds b a hh x i
      have H2:=orthGrid_coordinate_bounds b a hh y i
      rw [he] at H1
      exact ⟨by linarith [H1.1,H2.2],by linarith [H1.2,H2.1]⟩
    _=_:=by simp

lemma orthGrid_neighbor {d:ℕ}(b c:OrthonormalBasis (Fin d) ℝ E)(a a':Fin d→ℝ){h:ℝ}(hh:0<h)(x y:E)
    (he:orthGridCode b a h x=orthGridCode b a h y):
    orthGridCode c a' h y∈gridNeighbors ((d:ℤ)+1) (orthGridCode c a' h x):=by
  apply gridNeighbors_mem
  intro i
  have H:=orthGrid_same_cell_norm b a hh x y he
  have hCoord:|basisCoord c i x-basisCoord c i y|≤(d:ℝ)*h:=by
    rw [←map_sub]
    have hC:|basisCoord c i (x-y)|≤‖x-y‖:=by
      change |inner ℝ (c i) (x-y)|≤_
      simpa [c.orthonormal.1 i] using abs_real_inner_le_norm (c i) (x-y)
    exact hC.trans H
  have Hx:=orthGrid_coordinate_bounds c a' hh x i
  have Hy:=orthGrid_coordinate_bounds c a' hh y i
  rw [abs_le] at hCoord ⊢
  constructor
  · by_contra! H
    have H':((orthGridCode c a' h y i:ℤ):ℝ)+(d:ℝ)+2≤(orthGridCode c a' h x i:ℝ):=by exact_mod_cast (show orthGridCode c a' h y i+(d:ℤ)+2≤orthGridCode c a' h x i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hx.1,Hy.2,hCoord.2]
  · by_contra! H
    have H':((orthGridCode c a' h x i:ℤ):ℝ)+(d:ℝ)+2≤(orthGridCode c a' h y i:ℝ):=by exact_mod_cast (show orthGridCode c a' h x i+(d:ℤ)+2≤orthGridCode c a' h y i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hy.1,Hx.2,hCoord.1]

lemma orthGrid_joint_fiber_bound {d:ℕ}(P:Finset E)(b c:OrthonormalBasis (Fin d) ℝ E)(a a':Fin d→ℝ){h:ℝ}(hh:0<h)
    (z:Lattice d):
    ((P.image (fun x=>(orthGridCode b a h x,orthGridCode c a' h x))).filter (fun p=>p.1=z)).card≤(2*d+3)^d:=by
  let S:=(P.image (fun x=>(orthGridCode b a h x,orthGridCode c a' h x))).filter (fun p=>p.1=z)
  by_cases hS:S.Nonempty
  · obtain ⟨p,hp⟩:=hS
    obtain ⟨hxImg,hz⟩:=Finset.mem_filter.mp hp
    obtain ⟨x,hx,hex⟩:=Finset.mem_image.mp hxImg
    have hInj:Set.InjOn Prod.snd (S:Set (Lattice d×Lattice d)):=by
      intro p hp q hq H
      apply Prod.ext
      · exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      · exact H
    have hSub:S.image Prod.snd⊆gridNeighbors ((d:ℤ)+1) (orthGridCode c a' h x):=by
      intro v hv
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨qy,hqz⟩:=Finset.mem_filter.mp hq
      obtain ⟨y,hy,hey⟩:=Finset.mem_image.mp qy
      rw [←hey]
      exact orthGrid_neighbor b c a a' hh x y (by rw [show orthGridCode b a h x=p.1 from congrArg Prod.fst hex,show orthGridCode b a h y=q.1 from congrArg Prod.fst hey,hz,hqz])
    have H: S.card≤(gridNeighbors ((d:ℤ)+1) (orthGridCode c a' h x)).card:=by
      rw [←Finset.card_image_of_injOn hInj]
      exact Finset.card_le_card hSub
    rw [gridNeighbors_card (by positivity)] at H
    simpa using H
  · have h0:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    rw [show _=S.card from rfl,h0,Finset.card_empty]
    exact Nat.zero_le _

/-- Rotation/translation grid comparison on any actual finite
probability measure, at the same length. Each coarse cell has
a dimension-only bounded number of intersecting cells. -/
theorem orthGrid_entropy_oneway {d:ℕ}(P:FinProbability E)(b c:OrthonormalBasis (Fin d) ℝ E)
    (a a':Fin d→ℝ){h:ℝ}(hh:0<h):
    orthGridEntropy P c a' h≤orthGridEntropy P b a h+Real.log ((2*d+3)^d:ℕ):=by
  let f:=orthGridCode b a h
  let g:=orthGridCode c a' h
  let S:=P.points.image (fun x=>(f x,g x))
  let w:=pushWeight P.points P.weights (fun x=>(f x,g x))
  have hw:∀p∈S,0≤w p:=fun p hp=>pushWeight_nonneg _ _ _ P.nonneg p
  have hSum:∑p∈S,w p=1:=(pushWeight_sum P.points P.weights (fun x=>(f x,g x))).trans P.mass
  have hF:shannon (S.image Prod.fst) (pushWeight S w Prod.fst)=orthGridEntropy P b a h:=by
    have hwF:pushWeight S w Prod.fst=pushWeight P.points P.weights f:=funext (pushWeight_comp P.points P.weights (fun x=>(f x,g x)) Prod.fst)
    have hsF:S.image Prod.fst=P.points.image f:=by unfold S;rw [Finset.image_image];rfl
    rw [hwF,hsF]
    rfl
  have hG:shannon (S.image Prod.snd) (pushWeight S w Prod.snd)=orthGridEntropy P c a' h:=by
    have hwG:pushWeight S w Prod.snd=pushWeight P.points P.weights g:=funext (pushWeight_comp P.points P.weights (fun x=>(f x,g x)) Prod.snd)
    have hsG:S.image Prod.snd=P.points.image g:=by unfold S;rw [Finset.image_image];rfl
    rw [hwG,hsG]
    rfl
  have hUp:=shannon_bounded_refinement S w Prod.fst hw hSum (show 0<(2*d+3)^d by positivity)
    (fun z _=>by simpa [S,f,g] using orthGrid_joint_fiber_bound P.points b c a a' hh z)
  have hUp':shannon S w-orthGridEntropy P b a h≤Real.log ((2*d+3)^d:ℕ):=by simpa only [hF] using hUp
  have hLo:=shannon_push_le S w Prod.snd hw
  have hLo':orthGridEntropy P c a' h≤shannon S w:=by simpa only [hG] using hLo
  linarith

theorem orthGrid_entropy_comparison {d:ℕ}(P:FinProbability E)(b c:OrthonormalBasis (Fin d) ℝ E)
    (a a':Fin d→ℝ){h:ℝ}(hh:0<h):
    |orthGridEntropy P c a' h-orthGridEntropy P b a h|≤Real.log ((2*d+3)^d:ℕ):=by
  rw [abs_le]
  exact ⟨by linarith [orthGrid_entropy_oneway P c b a' a hh],by linarith [orthGrid_entropy_oneway P b c a a' hh]⟩

end
end R339.CSWZ
