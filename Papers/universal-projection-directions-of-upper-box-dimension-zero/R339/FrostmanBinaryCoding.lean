import R339.FrostmanFlow
import R339.ActualMassBins
namespace R339.Frostman
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def bitR (b:Bool):ℝ:=if b then 1 else 0
def bitZ (b:Bool):ℤ:=if b then 1 else 0
lemma bitR_bounds (b:Bool):0≤bitR b∧bitR b≤1:=by cases b <;> norm_num [bitR]
lemma bitR_eq_cast (b:Bool):bitR b=(bitZ b:ℝ):=by cases b <;> norm_num [bitR,bitZ]
lemma bitZ_bounds (b:Bool):0≤bitZ b∧bitZ b≤1:=by cases b <;> norm_num [bitZ]
lemma bitZ_inj:Function.Injective bitZ:=by intro a b h;cases a <;> cases b <;> norm_num [bitZ] at h ⊢

def binaryTerm {D:ℕ}(ω:Paths D)(i:Fin D)(n:ℕ):ℝ:=bitR (ω n i)*dyScale (n+1)
def binaryPoint {D:ℕ}(ω:Paths D):Param D:=fun i=>∑'n,binaryTerm ω i n
def binaryPrefix {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):ℝ:=∑n∈Finset.range N,binaryTerm ω i n
def binaryTail {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):ℝ:=∑'n,binaryTerm ω i (N+n)
lemma dyScale_summable : Summable (fun n:ℕ=>dyScale (n+1)):=by
  simp only [dyScale,pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).mul_right _
lemma dyScale_tsum : ∑'n:ℕ,dyScale (n+1)=1:=by
  simp only [dyScale,pow_succ]
  rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)]
  norm_num
lemma binaryTerm_bounds {D:ℕ}(ω:Paths D)(i:Fin D)(n:ℕ):0≤binaryTerm ω i n∧binaryTerm ω i n≤dyScale (n+1):=
  ⟨mul_nonneg (bitR_bounds _).1 (dyScale_pos _).le,mul_le_of_le_one_left (dyScale_pos _).le (bitR_bounds _).2⟩
lemma binaryTerm_summable {D:ℕ}(ω:Paths D)(i:Fin D):Summable (binaryTerm ω i):=
  Summable.of_nonneg_of_le (fun n=>(binaryTerm_bounds ω i n).1) (fun n=>(binaryTerm_bounds ω i n).2) dyScale_summable
lemma binaryPoint_continuous {D:ℕ}:Continuous (binaryPoint (D:=D)):=by
  apply continuous_pi
  intro i
  change Continuous (fun ω:Paths D=>∑'n,binaryTerm ω i n)
  have hCont:∀n:ℕ,Continuous (fun ω:Paths D=>binaryTerm ω i n):=by
    intro n
    unfold binaryTerm
    exact ((continuous_of_discreteTopology : Continuous bitR).comp ((continuous_apply i).comp (continuous_apply n))).mul continuous_const
  apply continuous_tsum hCont dyScale_summable
  intro n ω
  rw [Real.norm_eq_abs,abs_of_nonneg (binaryTerm_bounds ω i n).1]
  exact (binaryTerm_bounds ω i n).2
lemma binaryPoint_split {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):binaryPoint ω i=binaryPrefix ω i N+binaryTail ω i N:=by
  simpa [binaryPoint,binaryPrefix,binaryTail,Nat.add_comm] using ((binaryTerm_summable ω i).sum_add_tsum_nat_add N).symm
lemma binaryTail_bounds {D:ℕ}(ω:Paths D)(i:Fin D)(N:ℕ):0≤binaryTail ω i N∧binaryTail ω i N≤dyScale N:=by
  unfold binaryTail
  constructor
  · exact tsum_nonneg fun n=>(binaryTerm_bounds ω i (N+n)).1
  · have hs:Summable (fun n=>binaryTerm ω i (N+n)):=(binaryTerm_summable ω i).comp_injective (fun _ _ h=>Nat.add_left_cancel h)
    have hU:Summable (fun n:ℕ=>dyScale N *dyScale (n+1)):=dyScale_summable.mul_left _
    calc
      _≤∑'n:ℕ,dyScale N*dyScale (n+1):= hs.tsum_le_tsum (fun n=>by rw [←dyScale_mul,←Nat.add_assoc];exact (binaryTerm_bounds ω i _).2) hU
      _=dyScale N:=by rw [tsum_mul_left,dyScale_tsum,mul_one]
lemma binaryPoint_cube {D:ℕ}(ω:Paths D):binaryPoint ω∈unitCube D:=by
  intro i
  rw [binaryPoint_split ω i 0]
  simpa [binaryPrefix,dyScale] using binaryTail_bounds ω i 0

def binaryResidual (x:ℝ):ℕ→ℝ
  | 0 =>x
  | n+1 =>if 1/2≤binaryResidual x n then 2*binaryResidual x n-1 else 2*binaryResidual x n
lemma residual_bounds {x:ℝ}(hx:0≤x∧x≤1)(n:ℕ):0≤binaryResidual x n∧binaryResidual x n≤1:=by
  induction n with
  |zero=>exact hx
  |succ n ih=>
    rw [binaryResidual]
    split <;> constructor <;> linarith [ih.1,ih.2]
def greedyPath {D:ℕ}(x:Param D):Paths D:=fun n i=>decide (1/2≤binaryResidual (x i) n)
lemma greedyPrefix_split {D:ℕ}(x:Param D)(i:Fin D)(N:ℕ):
    x i=binaryPrefix (greedyPath x) i N+dyScale N*binaryResidual (x i) N:=by
  induction N with
  |zero=>simp [binaryPrefix,dyScale,binaryResidual]
  |succ N ih=>
    rw [binaryPrefix,Finset.sum_range_succ,binaryTerm,greedyPath,binaryResidual]
    have h0:dyScale N=2*dyScale (N+1):=dyScale_succ_eq N
    change _=binaryPrefix (greedyPath x) i N+_+_
    by_cases h:1/2≤binaryResidual (x i) N
    · simp only [h,if_true,decide_true,bitR]
      calc
        _=binaryPrefix (greedyPath x) i N+dyScale N*binaryResidual (x i) N:=ih
        _=_:=by rw [h0];ring
    · simp only [h,if_false,decide_false,bitR,Bool.false_eq_true,ite_false]
      calc
        _=binaryPrefix (greedyPath x) i N+dyScale N*binaryResidual (x i) N:=ih
        _=_:=by rw [h0];ring
lemma binaryPoint_surj {D:ℕ}{x:Param D}(hx:x∈unitCube D):∃ω:Paths D,binaryPoint ω=x:=by
  refine ⟨greedyPath x,funext fun i=>?_⟩
  have H:∀N:ℕ,|binaryPoint (greedyPath x) i-x i|≤dyScale N:=by
    intro N
    have h1:=binaryPoint_split (greedyPath x) i N
    have h2:=greedyPrefix_split x i N
    have h3:=binaryTail_bounds (greedyPath x) i N
    have h4:=residual_bounds (hx i) N
    rw [h1,h2]
    apply abs_le.mpr
    constructor <;> nlinarith [mul_nonneg (dyScale_pos N).le h4.1,mul_le_mul_of_nonneg_left h4.2 (dyScale_pos N).le]
  have ht:Tendsto dyScale atTop (𝓝 0):=tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hZ:=ge_of_tendsto ht (Eventually.of_forall H)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hZ)

def levelCode {D:ℕ}: (n:ℕ)→(Fin n→Word D)→Lattice D
  | 0, _ =>0
  | n+1, w =>fun i=>2*levelCode n (Fin.init w) i+bitZ (w (Fin.last n) i)
def binaryCode {D:ℕ}(v:Node D):Lattice D:=levelCode v.1 v.2
lemma levelCode_injective {D:ℕ}(n:ℕ):Function.Injective (levelCode (D:=D) n):=by
  induction n with
  |zero=>intro w z h;exact Subsingleton.elim w z
  |succ n ih=>
    intro w z h
    have H:∀i,2*levelCode n (Fin.init w) i+bitZ (w (Fin.last n) i)=2*levelCode n (Fin.init z) i+bitZ (z (Fin.last n) i):=congrFun h
    have hLast:w (Fin.last n)=z (Fin.last n):=by
      funext i
      apply bitZ_inj
      have hW:=bitZ_bounds (w (Fin.last n) i)
      have hZ:=bitZ_bounds (z (Fin.last n) i)
      have he:=H i
      omega
    have hInit:Fin.init w=Fin.init z:=ih (funext fun i=>by rw [hLast] at H;have he:=H i;omega)
    rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,hInit,hLast]
lemma levelCode_prefix {D:ℕ}(ω:Paths D)(N:ℕ)(i:Fin D):
    binaryPrefix ω i N=(levelCode N (fun j:Fin N=>ω j.val) i:ℝ)*dyScale N:=by
  induction N with
  |zero=>simp [binaryPrefix,levelCode]
  |succ N ih=>
    rw [binaryPrefix,Finset.sum_range_succ]
    change binaryPrefix ω i N+binaryTerm ω i N=_
    rw [ih,levelCode,binaryTerm,bitR_eq_cast]
    have he:Fin.init (fun j:Fin (N+1)=>ω j.val)=(fun j:Fin N=>ω j.val):=rfl
    rw [he]
    simp only [Fin.val_last,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
    rw [dyScale_succ_eq N]
    ring
lemma binaryPoint_cell {D:ℕ}{ω:Paths D}{v:Node D}(hω:ω∈nodeCylinder v)(i:Fin D):
    0≤binaryPoint ω i-gridCenter (dyScale v.1) (binaryCode v) i ∧
    binaryPoint ω i-gridCenter (dyScale v.1) (binaryCode v) i≤dyScale v.1:=by
  have he:(fun j:Fin v.1=>ω j.val)=v.2:=funext hω
  rw [binaryPoint_split ω i v.1,levelCode_prefix,he]
  simpa [gridCenter,binaryCode] using binaryTail_bounds ω i v.1
lemma binaryPoint_dist_center {D:ℕ}{ω:Paths D}{v:Node D}(hω:ω∈nodeCylinder v):
    dist (binaryPoint ω) (gridCenter (dyScale v.1) (binaryCode v))≤dyScale v.1:=by
  apply (dist_pi_le_iff (dyScale_pos _).le).mpr
  intro i
  rw [Real.dist_eq,abs_of_nonneg (binaryPoint_cell hω i).1]
  exact (binaryPoint_cell hω i).2
lemma binaryCylinder_diam {D:ℕ}(v:Node D):EMetric.diam (binaryPoint '' nodeCylinder v)≤ENNReal.ofReal (dyScale v.1):=by
  apply EMetric.diam_le_iff.mpr
  rintro _ ⟨ω,hω,rfl⟩ _ ⟨ξ,hξ,rfl⟩
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  apply (dist_pi_le_iff (dyScale_pos _).le).mpr
  intro i
  rw [Real.dist_eq]
  have h1:=binaryPoint_cell hω i
  have h2:=binaryPoint_cell hξ i
  exact abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
end
end R339.Frostman
