import R339.CSWZUniformTree
import R339.CSWZSnapGeometry
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

abbrev CubeAlphabet (B d:ℕ):=Fin d→Fin (2^B)
def cubeAddress {B d:ℕ}:(n:ℕ)→TreeWords (CubeAlphabet B d) n→Fin d→ℕ
  | 0,_ => 0
  | n+1,w => fun i=>2^B*cubeAddress n (Fin.init w) i+(w (Fin.last n) i).val
lemma cubeAddress_lt {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n)(i:Fin d):cubeAddress n w i<(2^B)^n:=by
  induction n with
  |zero=>simp [cubeAddress,Pi.zero_apply]
  |succ n ih=>
    rw [cubeAddress,pow_succ]
    change 2^B*cubeAddress n (Fin.init w) i+(w (Fin.last n) i).val<(2^B)^n*2^B
    have h1:=ih (Fin.init w)
    have h2: (w (Fin.last n) i).val<2^B:=(w (Fin.last n) i).isLt
    have h3:cubeAddress n (Fin.init w) i+1≤(2^B)^n:=Nat.succ_le_of_lt h1
    calc
      _<2^B*(cubeAddress n (Fin.init w) i+1):=by rw [Nat.mul_add,Nat.mul_one];omega
      _≤_:=by rw [Nat.mul_comm ((2:ℕ)^B)];exact Nat.mul_le_mul_right _ h3
lemma cubeAddress_inj {B d:ℕ}(n:ℕ):Function.Injective (cubeAddress (B:=B) (d:=d) n):=by
  induction n with
  |zero=>intro w z h;exact Subsingleton.elim w z
  |succ n ih=>
    intro w z h
    have H:∀i:Fin d,2^B*cubeAddress n (Fin.init w) i+(w (Fin.last n) i).val=2^B*cubeAddress n (Fin.init z) i+(z (Fin.last n) i).val:=congrFun h
    have hLast:w (Fin.last n)=z (Fin.last n):=by
      funext i
      apply Fin.ext
      have he:=congrArg (fun q:ℕ=>q % 2^B) (H i)
      simpa [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt (w (Fin.last n) i).isLt,Nat.mod_eq_of_lt (z (Fin.last n) i).isLt] using he
    have hInit:Fin.init w=Fin.init z:=ih (funext fun i=>by
      have he:=H i
      rw [hLast] at he
      exact Nat.eq_of_mul_eq_mul_left (by positivity:0<2^B) (Nat.add_right_cancel he))
    rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,hInit,hLast]
lemma cubeAddress_surj {B d:ℕ}(n:ℕ)(u:Fin d→ℕ)(hu:∀i,u i<(2^B)^n):
    ∃w:TreeWords (CubeAlphabet B d) n,cubeAddress n w=u:=by
  induction n generalizing u with
  |zero=>
    refine ⟨Fin.elim0,funext fun i=>?_⟩
    have H:=hu i
    simpa [cubeAddress,Pi.zero_apply] using (show 0=u i by simp at H;omega)
  |succ n ih=>
    let v:Fin d→ℕ:=fun i=>u i/2^B
    have hv:∀i,v i<(2^B)^n:=fun i=> (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [pow_succ] using hu i)
    obtain ⟨w,hw⟩:=ih v hv
    let a:CubeAlphabet B d:=fun i=>⟨u i % 2^B,Nat.mod_lt _ (by positivity)⟩
    refine ⟨Fin.snoc w a,funext fun i=>?_⟩
    rw [cubeAddress,Fin.init_snoc,Fin.snoc_last,hw]
    change 2^B*(u i/2^B)+u i%2^B=u i
    rw [Nat.add_comm]
    exact Nat.mod_add_div _ _

def cubePoint {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n):Param d:=fun i=>(cubeAddress n w i:ℝ)*baseScale B n
lemma cubePoint_inj {B d:ℕ}(n:ℕ):Function.Injective (cubePoint (B:=B) (d:=d) n):=by
  intro w z h
  apply cubeAddress_inj n
  funext i
  have hi:=congrFun h i
  change (cubeAddress n w i:ℝ)*baseScale B n=(cubeAddress n z i:ℝ)*baseScale B n at hi
  exact_mod_cast mul_right_cancel₀ (baseScale_pos B n).ne' hi
lemma baseScale_succ_mul (B n:ℕ):(2:ℝ)^B*baseScale B (n+1)=baseScale B n:=by
  rw [baseScale_eq_pow,baseScale_eq_pow,pow_succ]
  have H:(2:ℝ)^B*dyScale B=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  calc
    _=(dyScale B)^n*((2:ℝ)^B*dyScale B):=by ring
    _=_:=by rw [H,mul_one]
lemma baseScale_product (B n:ℕ):((2:ℝ)^B)^n*baseScale B n=1:=by
  rw [baseScale_eq_pow,←mul_pow]
  have H:(2:ℝ)^B*dyScale B=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  rw [H,one_pow]
lemma cubePoint_grid_parent {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) (n+1)):
    snap (baseScale B n) (cubePoint (B:=B) (d:=d) (n+1) w)=cubePoint n (Fin.init w):=by
  let u:Lattice d:=fun i=>cubeAddress n (Fin.init w) i
  have hCell:cubePoint (n+1) w∈gridCell (baseScale B n) u:=by
    intro i
    change ((cubeAddress n (Fin.init w) i:ℕ):ℝ)*baseScale B n≤(cubeAddress (n+1) w i:ℝ)*baseScale B (n+1)∧
      (cubeAddress (n+1) w i:ℝ)*baseScale B (n+1)<((cubeAddress n (Fin.init w) i:ℝ)+1)*baseScale B n
    rw [cubeAddress]
    push_cast
    have H:=baseScale_succ_mul B n
    have hD:=baseScale_pos B (n+1)
    have hDigit:((w (Fin.last n) i).val:ℝ)<(2:ℝ)^B:=by exact_mod_cast (w (Fin.last n) i).isLt
    have hDigit0:0≤((w (Fin.last n) i).val:ℝ):=by positivity
    rw [←H]
    constructor
    · nlinarith [mul_nonneg hDigit0 hD.le]
    · nlinarith [mul_lt_mul_of_pos_right hDigit hD]
  rw [snap,(gridCell_iff (baseScale_pos B n) _ _).mp hCell]
  rfl
lemma cubePoint_grid {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n):
    ∃u:Lattice d,cubePoint n w=gridCenter (baseScale B n) u:=⟨fun i=>cubeAddress n w i,rfl⟩
lemma cubePoint_half {B d:ℕ}(n:ℕ)(w:TreeWords (CubeAlphabet B d) n):∀i,0≤cubePoint n w i∧cubePoint n w i<1:=by
  intro i
  have H:((cubeAddress n w i:ℕ):ℝ)<((2:ℝ)^B)^n:=by exact_mod_cast cubeAddress_lt n w i
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (baseScale_pos B n).le,?_⟩
  change (cubeAddress n w i:ℝ)*baseScale B n<1
  exact (mul_lt_mul_of_pos_right H (baseScale_pos B n)).trans_eq (baseScale_product B n)
lemma cubePoint_surj {B d:ℕ}(n:ℕ)(x:Param d)(hx:∃u:Lattice d,x=gridCenter (baseScale B n) u)
    (hHalf:∀i,0≤x i∧x i<1):∃w:TreeWords (CubeAlphabet B d) n,cubePoint n w=x:=by
  obtain ⟨u,rfl⟩:=hx
  let v:Fin d→ℕ:=fun i=>(u i).toNat
  have hu0:∀i,0≤u i:=fun i=>by
    have H:0≤(u i:ℝ)*baseScale B n:=(hHalf i).1
    exact_mod_cast (nonneg_of_mul_nonneg_left H (baseScale_pos B n))
  have hv:∀i,v i<(2^B)^n:=by
    intro i
    have H: (u i:ℝ)*baseScale B n<1:=(hHalf i).2
    rw [←baseScale_product B n] at H
    have H':(u i:ℝ)<((2:ℝ)^B)^n:=lt_of_mul_lt_mul_right H (baseScale_pos B n).le
    have hNat:(u i:ℝ)=(v i:ℝ):=by dsimp [v];exact_mod_cast (Int.toNat_of_nonneg (hu0 i)).symm
    rw [hNat] at H'
    exact_mod_cast H'
  obtain ⟨w,hw⟩:=cubeAddress_surj n v hv
  refine ⟨w,funext fun i=>?_⟩
  rw [cubePoint,hw,gridCenter]
  have he:((v i:ℕ):ℝ)=(u i:ℝ):=by dsimp [v];exact_mod_cast Int.toNat_of_nonneg (hu0 i)
  rw [he]
end
end R339.CSWZ
