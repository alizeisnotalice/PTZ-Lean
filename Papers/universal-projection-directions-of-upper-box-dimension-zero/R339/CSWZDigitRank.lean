import R339.CSWZTubePacking
import R339.CSWZLabelUniformTree
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def framePoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ):E:=b.repr.symm x
lemma framePoint_coord {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:Fin d→ℝ)(i:Fin d):
    basisCoord b i (framePoint b x)=x i:=by rw [basisCoord_repr,framePoint,b.repr.apply_symm_apply]
lemma framePoint_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):Function.Injective (framePoint b):=by
  intro x y h
  funext i
  rw [←framePoint_coord b x i,←framePoint_coord b y i,h]
lemma framePoint_add {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x y:Fin d→ℝ):
    framePoint b (x+y)=framePoint b x+framePoint b y:=by
  change b.repr.symm ((x+y):EuclideanSpace ℝ (Fin d))=_
  have he:((x+y):EuclideanSpace ℝ (Fin d))=(x:EuclideanSpace ℝ (Fin d))+(y:EuclideanSpace ℝ (Fin d)):=rfl
  rw [he,map_add]
  rfl
lemma framePoint_smul {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(t:ℝ)(x:Fin d→ℝ):
    framePoint b (t•x)=t•framePoint b x:=by
  change b.repr.symm ((t•x):EuclideanSpace ℝ (Fin d))=_
  have he:((t•x):EuclideanSpace ℝ (Fin d))=t•(x:EuclideanSpace ℝ (Fin d)):=rfl
  rw [he,map_smul]
  rfl

def digitPoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d):E:=
  framePoint b (fun i=>(x i).val*dyScale L)

lemma digitCoord {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d)(i:Fin d):
    basisCoord b i (digitPoint b L x)=((x i).val:ℝ)*dyScale L:=framePoint_coord b _ i

lemma digitPoint_coord_half {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d)(i:Fin d):
    0≤basisCoord b i (digitPoint b L x)∧basisCoord b i (digitPoint b L x)<1:=by
  rw [digitCoord]
  have H:((x i).val:ℝ)<(2:ℝ)^L:=by exact_mod_cast (x i).isLt
  have he:(2:ℝ)^L*dyScale L=1:=by unfold dyScale;rw [←mul_pow];norm_num
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (dyScale_pos L).le,(mul_lt_mul_of_pos_right H (dyScale_pos L)).trans_eq he⟩
lemma digitPoint_gridCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x:CubeAlphabet L d):
    orthGridCode b (fun _=>0) (dyScale L) (digitPoint b L x)=fun i=>((x i).val:ℤ):=by
  funext i
  unfold orthGridCode
  rw [digitCoord,sub_zero,mul_div_cancel_right₀ _ (dyScale_pos L).ne',Int.floor_natCast]
lemma digitPoint_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ):Function.Injective (digitPoint b L):=by
  intro x y h
  funext i
  apply Fin.ext
  have H:=congrArg (fun z=>orthGridCode b (fun _=>0) (dyScale L) z i) h
  change orthGridCode b (fun _=>0) (dyScale L) (digitPoint b L x) i=orthGridCode b (fun _=>0) (dyScale L) (digitPoint b L y) i at H
  rw [digitPoint_gridCode,digitPoint_gridCode] at H
  change ((x i).val:ℤ)=((y i).val:ℤ) at H
  exact_mod_cast H
lemma digitPoint_diameter {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(x y:CubeAlphabet L d):
    ‖digitPoint b L x-digitPoint b L y‖≤(d:ℝ):=by
  refine (basis_norm_le_sum b _).trans ?_
  have H:∀i:Fin d,|basisCoord b i (digitPoint b L x-digitPoint b L y)|≤1:=by
    intro i
    rw [map_sub,abs_le]
    have hx:=digitPoint_coord_half b L x i
    have hy:=digitPoint_coord_half b L y i
    constructor <;> linarith
  calc
    _≤∑i:Fin d,(1:ℝ):=Finset.sum_le_sum (fun i _=>H i)
    _=_:=by simp

def digitTube {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d))(r:ℕ):Prop:=
  ∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧∃c:E,∀x∈S,∃z:W,
    ‖digitPoint b L x-(c+(z:E))‖≤((2*d+1:ℕ):ℝ)*dyScale L

lemma digitTube_full {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):
    digitTube b L S d:=by
  refine ⟨⊤,by simp [hd],0,?_⟩
  intro x hx
  exact ⟨⟨digitPoint b L x,Submodule.mem_top⟩,by simp;exact mul_nonneg (by positivity) (dyScale_pos L).le⟩

def digitRank {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):ℕ:=
  Nat.find (show ∃r,digitTube b L S r from ⟨d,digitTube_full hd b L S⟩)
lemma digitRank_le {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):
    digitRank hd b L S≤d:=Nat.find_min' _ (digitTube_full hd b L S)
lemma digitRank_tube {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d)):
    digitTube b L S (digitRank hd b L S):=Nat.find_spec _
lemma digitRank_far {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(S:Finset (CubeAlphabet L d))
    (W:Submodule ℝ E)(hW:Module.finrank ℝ W<digitRank hd b L S)(c:E):
    ∃x∈S,∀z:W,((2*d+1:ℕ):ℝ)*dyScale L<‖digitPoint b L x-(c+(z:E))‖:=by
  by_contra! H
  have hTube:digitTube b L S (Module.finrank ℝ W):=⟨W,le_rfl,c,H⟩
  have hMin:digitRank hd b L S≤Module.finrank ℝ W:=Nat.find_min' _ hTube
  omega

def digitRankLabel {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)
    (_:ℕ)(S:Finset (CubeAlphabet L d)):Fin (d+1):=
  ⟨digitRank hd b L S,Nat.lt_succ_of_le (digitRank_le hd b L S)⟩

def digitRankConstant (d:ℕ):ℕ:=(2*d+4*(2*d+1)+3)^d*(2*(2*(2*d+1)+d)+3)^d

/-- Rank upper count for an actual digit set. The constant is
independent of the block length. -/
theorem digitRank_card_upper {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)
    (S:Finset (CubeAlphabet L d)):
    S.card≤digitRankConstant d*(2^L)^(digitRank hd b L S):=by
  obtain ⟨W,hW,c,hTube⟩:=digitRank_tube hd b L S
  let M:ℕ:=2^L
  let T:ℕ:=2*d+1
  let r:=Module.finrank ℝ W
  let P:=S.image (digitPoint b L)
  have hR:r≤digitRank hd b L S:=hW
  have hRd:r≤d:=hR.trans (digitRank_le hd b L S)
  have hPdiam:∀x∈P,∀y∈P,‖x-y‖≤((d*M:ℕ):ℝ)*dyScale L:=by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
    have he:(M:ℝ)*dyScale L=1:=by unfold M;push_cast;unfold dyScale;rw [←mul_pow];norm_num
    push_cast
    rw [mul_assoc,he,mul_one]
    exact digitPoint_diameter b L u v
  have hPT:∀x∈P,∃z:W,‖x-(c+(z:E))‖≤(T:ℝ)*dyScale L:=by
    intro x hx
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
    exact hTube u hu
  have H:=orthGrid_tube_bound b (fun _=>0) (dyScale_pos L) P (d*M) T hPdiam W c hPT
  have hCard:(P.image (orthGridCode b (fun _=>0) (dyScale L))).card=S.card:=by
    unfold P
    rw [Finset.image_image,Finset.card_image_of_injective]
    intro x y h
    funext i
    apply Fin.ext
    have H:=congrFun h i
    simp only [Function.comp_def,digitPoint_gridCode] at H
    exact_mod_cast H
  rw [hCard] at H
  have hM:1≤M:=Nat.succ_le_of_lt (by unfold M;positivity)
  have hBase:2*(d*M+2*T)+3≤(2*d+4*T+3)*M:=by
    have H:=Nat.mul_le_mul_left (4*T+3) hM
    simp only [Nat.mul_one] at H
    nlinarith
  have hA: (2*(d*M+2*T)+3)^r≤(2*d+4*T+3)^d*M^(digitRank hd b L S):=by
    calc
      _≤((2*d+4*T+3)*M)^r:=Nat.pow_le_pow_left hBase _
      _=(2*d+4*T+3)^r*M^r:=mul_pow .. 
      _≤_:=Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) hRd) (Nat.pow_le_pow_right (by positivity) hR)
  have hB:(2*(2*T+r)+3)^d≤(2*(2*T+d)+3)^d:=Nat.pow_le_pow_left (by omega) _
  change S.card≤digitRankConstant d*M^(digitRank hd b L S)
  calc
    _≤_:=H
    _≤_:=Nat.mul_le_mul hA hB
    _=_:=by unfold digitRankConstant T;ring

end
end R339.CSWZ
