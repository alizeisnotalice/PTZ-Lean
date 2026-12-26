import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact unreduced fractions with positive denominator. The arithmetic
reflection is entirely kernel-checked. A raw calculation avoids repeated
GCD normalization; every operation has a proof of its rational meaning. -/
namespace AcuteSets.Certificate

structure Raw where
  n : ℤ
  d : ℤ
  hd : 0<d

namespace Raw

def val (x : Raw) : ℚ := (x.n:ℚ)/(x.d:ℚ)

def ofN (n : ℕ) : Raw := ⟨n,1,by decide⟩
instance (n : ℕ) : OfNat Raw n := ⟨ofN n⟩

def add (a b : Raw) : Raw := ⟨a.n*b.d+b.n*a.d,a.d*b.d,mul_pos a.hd b.hd⟩
instance : Add Raw := ⟨add⟩

def neg (a : Raw) : Raw := ⟨-a.n,a.d,a.hd⟩
instance : Neg Raw := ⟨neg⟩
instance : Sub Raw := ⟨fun a b => a + -b⟩

def mul (a b : Raw) : Raw := ⟨a.n*b.n,a.d*b.d,mul_pos a.hd b.hd⟩
instance : Mul Raw := ⟨mul⟩

def inv (a : Raw) : Raw :=
  if h : a.n=0 then 0 else
    if hp : 0<a.n then ⟨a.d,a.n,hp⟩ else ⟨-a.d,-a.n,by omega⟩
instance : Inv Raw := ⟨inv⟩
instance : Div Raw := ⟨fun a b => a*b⁻¹⟩

def npow (a : Raw) : ℕ → Raw
  | 0 => 1
  | n+1 => npow a n*a
instance : Pow Raw ℕ := ⟨npow⟩

def maxR (a b : Raw) : Raw := if a.n*b.d≤b.n*a.d then b else a

def floor (a : Raw) : ℤ := a.n/a.d

theorem den_ne_zero (a : Raw) : (a.d:ℚ)≠0 := by exact_mod_cast a.hd.ne'
theorem den_pos (a : Raw) : 0<(a.d:ℚ) := by exact_mod_cast a.hd

@[simp] theorem val_ofN (n : ℕ) : val (ofN n) = n := by simp [val,ofN]

@[simp] theorem val_num (n : ℕ) : val (OfNat.ofNat n : Raw) = n := by
  change (n:ℚ)/(1:ℚ)=n
  simp

@[simp] theorem val_0 : val (0:Raw) = (0:ℚ) := by
  change val (ofN 0)=(0:ℚ)
  simp

@[simp] theorem val_1 : val (1:Raw) = (1:ℚ) := by
  change val (ofN 1)=(1:ℚ)
  simp

@[simp] theorem val_2 : val (2:Raw) = (2:ℚ) := by
  change val (ofN 2)=(2:ℚ)
  simp

@[simp] theorem val_3 : val (3:Raw) = (3:ℚ) := by
  change val (ofN 3)=(3:ℚ)
  simp

@[simp] theorem val_4 : val (4:Raw) = (4:ℚ) := by
  change val (ofN 4)=(4:ℚ)
  simp

@[simp] theorem val_5 : val (5:Raw) = (5:ℚ) := by
  change val (ofN 5)=(5:ℚ)
  simp

@[simp] theorem val_6 : val (6:Raw) = (6:ℚ) := by
  change val (ofN 6)=(6:ℚ)
  simp

@[simp] theorem val_7 : val (7:Raw) = (7:ℚ) := by
  change val (ofN 7)=(7:ℚ)
  simp

@[simp] theorem val_8 : val (8:Raw) = (8:ℚ) := by
  change val (ofN 8)=(8:ℚ)
  simp

@[simp] theorem val_10 : val (10:Raw) = (10:ℚ) := by
  change val (ofN 10)=(10:ℚ)
  simp

@[simp] theorem val_19 : val (19:Raw) = (19:ℚ) := by
  change val (ofN 19)=(19:ℚ)
  simp

@[simp] theorem val_40 : val (40:Raw) = (40:ℚ) := by
  change val (ofN 40)=(40:ℚ)
  simp

@[simp] theorem val_50 : val (50:Raw) = (50:ℚ) := by
  change val (ofN 50)=(50:ℚ)
  simp

@[simp] theorem val_100 : val (100:Raw) = (100:ℚ) := by
  change val (ofN 100)=(100:ℚ)
  simp

@[simp] theorem val_373 : val (373:Raw) = (373:ℚ) := by
  change val (ofN 373)=(373:ℚ)
  simp

@[simp] theorem val_500 : val (500:Raw) = (500:ℚ) := by
  change val (ofN 500)=(500:ℚ)
  simp

@[simp] theorem val_611 : val (611:Raw) = (611:ℚ) := by
  change val (ofN 611)=(611:ℚ)
  simp

@[simp] theorem val_1000 : val (1000:Raw) = (1000:ℚ) := by
  change val (ofN 1000)=(1000:ℚ)
  simp

@[simp] theorem val_2000 : val (2000:Raw) = (2000:ℚ) := by
  change val (ofN 2000)=(2000:ℚ)
  simp

@[simp] theorem val_2403 : val (2403:Raw) = (2403:ℚ) := by
  change val (ofN 2403)=(2403:ℚ)
  simp

@[simp] theorem val_3815 : val (3815:Raw) = (3815:ℚ) := by
  change val (ofN 3815)=(3815:ℚ)
  simp

@[simp] theorem val_3819 : val (3819:Raw) = (3819:ℚ) := by
  change val (ofN 3819)=(3819:ℚ)
  simp

@[simp] theorem val_10000 : val (10000:Raw) = (10000:ℚ) := by
  change val (ofN 10000)=(10000:ℚ)
  simp

@[simp] theorem n_zero : (0:Raw).n=0 := rfl

@[simp] theorem val_add (a b : Raw) : val (a+b)=val a+val b := by
  change ((a.n*b.d+b.n*a.d:ℤ):ℚ)/((a.d*b.d:ℤ):ℚ)=val a+val b
  simp only [val,Int.cast_add,Int.cast_mul]
  field_simp [den_ne_zero a,den_ne_zero b]
  <;> ring

@[simp] theorem val_neg (a : Raw) : val (-a)=-val a := by
  change ((-a.n:ℤ):ℚ)/(a.d:ℚ) = -val a
  simpa only [Int.cast_neg,val] using (neg_div (a.d:ℚ) (a.n:ℚ))

@[simp] theorem val_sub (a b : Raw) : val (a-b)=val a-val b := by
  change val (a + -b)=val a-val b
  rw [val_add,val_neg,sub_eq_add_neg]

@[simp] theorem val_mul (a b : Raw) : val (a*b)=val a*val b := by
  change ((a.n*b.n:ℤ):ℚ)/((a.d*b.d:ℤ):ℚ)=val a*val b
  simp only [val,Int.cast_mul]
  field_simp [den_ne_zero a,den_ne_zero b]

@[simp] theorem val_inv (a : Raw) : val (a⁻¹)= (val a)⁻¹ := by
  change val (inv a)= (val a)⁻¹
  unfold inv
  split
  · rename_i h
    change val (ofN 0)=((a.n:ℚ)/(a.d:ℚ))⁻¹
    simp [val,ofN,h]
  · rename_i hn
    split
    · change (a.d:ℚ)/(a.n:ℚ)= ((a.n:ℚ)/(a.d:ℚ))⁻¹
      rw [inv_div]
    · change ((-a.d:ℤ):ℚ)/((-a.n:ℤ):ℚ)= ((a.n:ℚ)/(a.d:ℚ))⁻¹
      simp only [Int.cast_neg,neg_div_neg_eq,inv_div]

@[simp] theorem val_div (a b : Raw) : val (a/b)=val a/val b := by
  change val (a*b⁻¹)=val a/val b
  rw [val_mul,val_inv,div_eq_mul_inv]

@[simp] theorem val_pow (a : Raw) (n : ℕ) : val (a^n)=val a^n := by
  induction n with
  | zero => change val (ofN 1)=_; simp [val,ofN]
  | succ n ih =>
    change val (a^n*a)=val a^(n+1)
    rw [val_mul,ih,pow_succ]

@[simp] theorem val_maxR (a b : Raw) : val (maxR a b)=max (val a) (val b) := by
  unfold maxR
  split
  · rename_i h
    have hq : (a.n:ℚ)*(b.d:ℚ)≤(b.n:ℚ)*(a.d:ℚ) := by exact_mod_cast h
    have hv : val a≤val b := (div_le_div_iff₀ (den_pos a) (den_pos b)).mpr hq
    rw [max_eq_right hv]
  · rename_i h
    have hq : (b.n:ℚ)*(a.d:ℚ)≤(a.n:ℚ)*(b.d:ℚ) := by exact_mod_cast le_of_not_ge h
    have hv : val b≤val a := (div_le_div_iff₀ (den_pos b) (den_pos a)).mpr hq
    rw [max_eq_left hv]

@[simp] theorem val_eq_zero_iff (a : Raw) : val a=0 ↔ a.n=0 := by
  simp [val,div_eq_zero_iff,a.hd.ne']

@[simp] theorem val_floor (a : Raw) : Rat.floor (val a)=floor a := by
  have hd : (a.d.toNat:ℤ)=a.d := Int.toNat_of_nonneg a.hd.le
  have hq : (a.d.toNat:ℚ)=(a.d:ℚ) := by exact_mod_cast hd
  unfold val floor
  rw [←hq]
  change ⌊((a.n:ℚ)/(a.d.toNat:ℚ))⌋=a.n/a.d
  rw [Rat.floor_intCast_div_natCast,hd]

end Raw
end AcuteSets.Certificate
