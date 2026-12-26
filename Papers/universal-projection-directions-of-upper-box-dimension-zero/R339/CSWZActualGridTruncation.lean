import R339.CSWZFinitePartitionEntropy
import R339.CSWZRotatedGridEntropy
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority:=2000) {d:ℕ}:DecidableEq (Option (Lattice d)):=Classical.decEq _
local instance (priority:=2000) {d N:ℕ}:DecidableEq (Option (Fin d→Fin N)):=Classical.decEq _

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def codeGridParent {d:ℕ}(M:ℕ)(z:Lattice d):Lattice d:=fun i=>z i/(M:ℤ)
def codeGridInside {d:ℕ}(N:ℕ)(z:Lattice d):Prop:=∀i,0≤z i∧z i<N

lemma orthGrid_parent_code {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(M:ℕ)(hM:0<M)(x:E):
    orthGridCode b a h x=codeGridParent M (orthGridCode b a (h/M) x):=by
  funext i
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hMZ:0<(M:ℤ):=by exact_mod_cast hM
  let z:ℤ:=orthGridCode b a (h/M) x i
  let q:ℤ:=z/(M:ℤ)
  have hL:q*(M:ℤ)≤z:=Int.ediv_mul_le _ hMZ.ne'
  have hR:z+1≤(q+1)*(M:ℤ):=by
    have H:=Int.ediv_add_emod z (M:ℤ)
    have H':=Int.emod_lt_of_pos z hMZ
    change (M:ℤ)*q+z%(M:ℤ)=z at H
    rw [mul_comm (M:ℤ) q] at H
    rw [add_mul,one_mul]
    omega
  have HL:(q:ℝ)*(M:ℝ)≤(z:ℝ):=by exact_mod_cast hL
  have HR:(z:ℝ)+1≤((q:ℝ)+1)*(M:ℝ):=by exact_mod_cast hR
  have hFine:=orthGrid_coordinate_bounds b a (h:=h/M) (by positivity) x i
  change a i+(z:ℝ)*(h/M)≤basisCoord b i x∧basisCoord b i x<a i+((z:ℝ)+1)*(h/M) at hFine
  have hMul:(M:ℝ)*(h/M)=h:=by field_simp
  have H1:=mul_le_mul_of_nonneg_right HL (show 0≤h/M by positivity)
  have H2:=mul_le_mul_of_nonneg_right HR (show 0≤h/M by positivity)
  rw [mul_assoc,hMul] at H1 H2
  change ⌊(basisCoord b i x-a i)/h⌋=q
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr (by linarith [hFine.1]),(div_lt_iff₀ hh).mpr (by linarith [hFine.2])⟩

lemma code_inside_iff_box {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ)(x:E):
    codeGridInside N (orthGridCode b (fun _=>a) h x)↔x∈rectGridBox b a h N:=by
  constructor
  · intro H i
    have ⟨h0,hN⟩:=H i
    have h0':0≤(orthGridCode b (fun _=>a) h x i:ℝ):=by exact_mod_cast h0
    have hN':(orthGridCode b (fun _=>a) h x i:ℝ)+1≤N:=by exact_mod_cast (show orthGridCode b (fun _=>a) h x i+1≤(N:ℤ) by omega)
    have Hb:=orthGrid_coordinate_bounds b (fun _=>a) hh x i
    exact ⟨by linarith [mul_nonneg h0' hh.le,Hb.1],by linarith [mul_le_mul_of_nonneg_right hN' hh.le,Hb.2]⟩
  · intro H i
    have Hb:=orthGrid_coordinate_bounds b (fun _=>a) hh x i
    have hi:=H i
    constructor
    · by_contra! hneg
      have H':(orthGridCode b (fun _=>a) h x i:ℝ)+1≤0:=by exact_mod_cast (show orthGridCode b (fun _=>a) h x i+1≤(0:ℤ) by omega)
      linarith [mul_nonpos_of_nonpos_of_nonneg H' hh.le,Hb.2,hi.1]
    · by_contra! hneg
      have H':(N:ℝ)≤(orthGridCode b (fun _=>a) h x i:ℝ):=by exact_mod_cast hneg
      linarith [mul_le_mul_of_nonneg_right H' hh.le,Hb.1,hi.2]

def finiteGridLabel {d:ℕ}(N:ℕ)(z:Lattice d):Option (Fin d→Fin N):=
  if H:codeGridInside N z then some (fun i=>⟨(z i).toNat,by
    have hi:=H i
    have he:((z i).toNat:ℤ)=z i:=Int.toNat_of_nonneg hi.1
    exact_mod_cast (show ((z i).toNat:ℤ)<(N:ℤ) by rw [he];exact hi.2)⟩)
  else none

def finiteGridEmbed {d N:ℕ}:Option (Fin d→Fin N)→Option (Lattice d):=
  Option.map fun i j=>(i j).val

lemma finiteGridEmbed_inj {d N:ℕ}:Function.Injective (finiteGridEmbed (d:=d) (N:=N)):=by
  intro x y H
  cases x <;> cases y <;> simp [finiteGridEmbed] at H ⊢
  funext i
  apply Fin.ext
  exact_mod_cast congrFun H i

lemma finiteGridEmbed_truncation {d:ℕ}(N:ℕ)(z:Lattice d):
    finiteGridEmbed (finiteGridLabel N z)=truncationLabel (codeGridInside N) z:=by
  unfold finiteGridLabel truncationLabel
  by_cases H:codeGridInside N z
  · simp only [H,dif_pos,if_true,finiteGridEmbed,Option.map_some]
    congr 1
    funext i
    exact Int.toNat_of_nonneg (H i).1
  · simp [H,finiteGridEmbed]

lemma gridCode_iff_finiteCell {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(x:E)(i:Fin d→Fin N):
    x∈rectGridCell b a h i↔orthGridCode b (fun _=>a) h x=(fun j=>(i j).val: Lattice d):=by
  constructor
  · intro H
    funext j
    have hi:=H j
    change a+((i j).val:ℝ)*h≤basisCoord b j x∧basisCoord b j x<a+((i j).val+1:ℝ)*h at hi
    change ⌊(basisCoord b j x-a)/h⌋=(i j).val
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨(le_div_iff₀ hh).mpr (by linarith [hi.1]),(div_lt_iff₀ hh).mpr (by linarith [hi.2])⟩
  · intro H j
    have Hb:=orthGrid_coordinate_bounds b (fun _=>a) hh x j
    rw [H] at Hb
    simpa [lineGridCell] using Hb

lemma finiteGridLabel_cell {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ)(x:E)
    (i:Option (Fin d→Fin N)):
    x∈(rectGridPartition b a hh N).cell i↔finiteGridLabel N (orthGridCode b (fun _=>a) h x)=i:=by
  let z:=orthGridCode b (fun _=>a) h x
  cases i with
  |none=>
    change x∉rectGridBox b a h N↔finiteGridLabel N z=none
    rw [←code_inside_iff_box b a hh N]
    unfold finiteGridLabel
    by_cases H:codeGridInside N z <;> simp [H,z]
  |some i=>
    change x∈rectGridCell b a h i↔finiteGridLabel N z=some i
    rw [gridCode_iff_finiteCell b a hh x i]
    constructor
    · intro H
      have H':codeGridInside N z:=by
        unfold z
        rw [H]
        intro j
        exact ⟨by positivity,by change ((i j).val:ℤ)<(N:ℤ);exact_mod_cast (i j).isLt⟩
      unfold finiteGridLabel
      rw [dif_pos H']
      congr 1
      funext j
      apply Fin.ext
      change (z j).toNat=(i j).val
      simp [z,H]
    · intro H
      have H':codeGridInside N z:=by
        by_contra hn
        rw [finiteGridLabel,dif_neg hn] at H
        cases H
      have he:=congrArg finiteGridEmbed H
      rw [finiteGridEmbed_truncation,show truncationLabel (codeGridInside N) z=some z from if_pos H'] at he
      exact Option.some.inj he

lemma finite_grid_entropy_as_truncation {d:ℕ}(P:FinProbability E)(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    cellEntropy P.law (rectGridPartition b a hh N)=
      partitionEntropy P.points P.weights (truncationLabel (codeGridInside N)∘orthGridCode b (fun _=>a) h):=by
  rw [finiteLaw_cellEntropy P (rectGridPartition b a hh N) (finiteGridLabel N∘orthGridCode b (fun _=>a) h)
    (fun x _ i=>finiteGridLabel_cell b a hh N x i)]
  rw [←partitionEntropy_inj _ _ _ finiteGridEmbed finiteGridEmbed_inj]
  congr 1
  funext x
  exact finiteGridEmbed_truncation N _

lemma partitionEntropy_compose {U V W:Type*}(S:Finset U)(w:U→ℝ)(f:U→V)(g:V→W):
    partitionEntropy (S.image f) (pushWeight S w f) g=partitionEntropy S w (g∘f):=by
  unfold partitionEntropy
  rw [Finset.image_image,show pushWeight (S.image f) (pushWeight S w f) g=pushWeight S w (g∘f) from funext (pushWeight_comp S w f g)]

/-- Actual full-grid entropy increment dominates the aligned
bounded-grid increment, with no tail-entropy loss on the
unbounded outside cell. -/
theorem orthGrid_trunc_increment {d:ℕ}(P:FinProbability E)(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N M:ℕ)(hM:0<M):
    cellEntropy P.law (rectGridPartition b a (h:=h/M) (by positivity) (N*M))-
      cellEntropy P.law (rectGridPartition b a hh N)≤
      orthGridEntropy P b (fun _=>a) (h/M)-orthGridEntropy P b (fun _=>a) h:=by
  let f:=orthGridCode b (fun _=>a) (h/M)
  let g:=codeGridParent (d:=d) M
  let T:=P.points.image f
  let w:=pushWeight P.points P.weights f
  have hg:g∘f=orthGridCode b (fun _=>a) h:=funext fun x=>(orthGrid_parent_code b (fun _=>a) hh M hM x).symm
  have hPQ:∀z∈T,codeGridInside (N*M) z↔codeGridInside N (g z):=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    change codeGridInside (N*M) (orthGridCode b (fun _=>a) (h/M) x)↔codeGridInside N ((g∘f) x)
    rw [hg,code_inside_iff_box b a (by positivity),code_inside_iff_box b a hh]
    have he:((N*M:ℕ):ℝ)*(h/M)=N*h:=by push_cast;field_simp;ring
    have he':rectGridBox b a (h/M) (N*M)=rectGridBox b a h N:=by unfold rectGridBox;rw [he]
    rw [he']
  have H:=shannon_truncated_increment_le T w g (fun z hz=>pushWeight_nonneg _ _ _ P.nonneg z)
    (codeGridInside (N*M)) (codeGridInside N) hPQ
  rw [finite_grid_entropy_as_truncation P b a (by positivity),finite_grid_entropy_as_truncation P b a hh]
  change partitionEntropy T w (truncationLabel (codeGridInside (N*M)))-
    partitionEntropy (T.image g) (pushWeight T w g) (truncationLabel (codeGridInside N))≤
    shannon T w-partitionEntropy T w g at H
  rw [partitionEntropy_compose T w g (truncationLabel (codeGridInside N))] at H
  unfold T w at H
  rw [partitionEntropy_compose,partitionEntropy_compose,partitionEntropy_compose,Function.comp_assoc,hg] at H
  exact H

end
end R339.CSWZ
