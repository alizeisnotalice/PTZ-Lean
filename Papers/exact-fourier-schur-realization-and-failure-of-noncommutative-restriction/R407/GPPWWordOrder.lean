import R407.GPPWFreeWords
namespace R407
open FreeGroup Finset
noncomputable section
open Classical
set_option maxHeartbeats 1800000

/-- Encode the four letters in 1,...,4; 0 is reserved for termination. -/
def gppwLetterCode (a:Letter):ℕ:=1+2*a.1.val+(if a.2 then 1 else 0)

lemma gppwLetterCode_pos (a:Letter):0<gppwLetterCode a:=by unfold gppwLetterCode;omega

lemma gppwLetterCode_le (a:Letter):gppwLetterCode a≤4:=by
  rcases a with ⟨a,b⟩
  have ha:=a.isLt
  cases b <;> simp [gppwLetterCode] <;> omega

lemma gppwLetterCode_inj : Function.Injective gppwLetterCode:=by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  cases b <;> cases d <;> simp [gppwLetterCode] at h ⊢ <;> omega

def gppwReverseDigit (rev:Bool) (d:ℕ):ℕ:=if rev then 4-d else d

/-- Explicit termination digit makes prefix comparisons reverse as well,
rather than neglecting the ancestor-descendant case. -/
def gppwCodeWord (toggle:Bool) (rev:Bool):List Letter→List ℕ
  | []=>[gppwReverseDigit rev 0]
  | a::as=>gppwReverseDigit rev (gppwLetterCode a)::gppwCodeWord toggle (if toggle then !rev else rev) as

lemma gppw_listSign_head_lt {a b:ℕ} (ha:a<b) (u v:List ℕ):
    gppwOrderSign (a::u) (b::v)=1:=gppwOrderSign_lt (List.Lex.rel ha)

lemma gppw_listSign_head_gt {a b:ℕ} (ha:b<a) (u v:List ℕ):
    gppwOrderSign (a::u) (b::v)=(-1:ℂ):=gppwOrderSign_gt (List.Lex.rel ha)

lemma gppw_listSign_equal_head (a:ℕ) (u v:List ℕ):
    gppwOrderSign (a::u) (a::v)=gppwOrderSign u v:=by
  rcases lt_trichotomy u v with h|rfl|h
  · rw [gppwOrderSign_lt h,gppwOrderSign_lt (List.Lex.cons h)]
  · simp
  · rw [gppwOrderSign_gt h,gppwOrderSign_gt (List.Lex.cons h)]

lemma gppwListCode_reverse_comparison {a b:ℕ} (ha:a≤4) (hb:b≤4) (hne:a≠b) (u v w z:List ℕ):
    gppwOrderSign (a::u) (b::v)*gppwOrderSign ((4-a)::w) ((4-b)::z)=(-1:ℂ):=by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [gppw_listSign_head_lt h,gppw_listSign_head_gt (by omega)]
    simp
  · rw [gppw_listSign_head_gt h,gppw_listSign_head_lt (by omega)]
    simp

lemma gppwListCode_same_comparison {a b:ℕ} (hne:a≠b) (u v w z:List ℕ):
    gppwOrderSign (a::u) (b::v)*gppwOrderSign (a::w) (b::z)=1:=by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [gppw_listSign_head_lt h,gppw_listSign_head_lt h];norm_num
  · rw [gppw_listSign_head_gt h,gppw_listSign_head_gt h];norm_num

theorem gppwCodeWord_sign_product (u v:List Letter) (rev:Bool):
    gppwOrderSign (gppwCodeWord false false u) (gppwCodeWord false false v)*
      gppwOrderSign (gppwCodeWord true rev u) (gppwCodeWord true rev v)=
      if u=v then 0 else (if rev then -1 else 1)*(-1:ℂ)^gppwLcp u v:=by
  induction u generalizing v rev with
  | nil =>
    cases v with
    | nil=>simp [gppwCodeWord]
    | cons b bs=>
      have hpos:=gppwLetterCode_pos b
      have hle:=gppwLetterCode_le b
      cases rev
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,gppwLcp,pow_zero,
          reduceCtorEq,one_mul,if_true]
        exact gppwListCode_same_comparison hpos.ne _ _ _ _
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,Bool.not_true,
          gppwLcp,pow_zero,reduceCtorEq,mul_one]
        simpa using gppwListCode_reverse_comparison (a:=0) (b:=gppwLetterCode b) (by omega) hle hpos.ne [] _ [] _
  | cons a as ih=>
    cases v with
    | nil=>
      have hpos:=gppwLetterCode_pos a
      have hle:=gppwLetterCode_le a
      cases rev
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,Bool.not_false,
          gppwLcp,pow_zero,List.cons_ne_nil,one_mul]
        exact gppwListCode_same_comparison hpos.ne' _ _ _ _
      · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,Bool.not_true,
          gppwLcp,pow_zero,List.cons_ne_nil,mul_one]
        simpa using gppwListCode_reverse_comparison (a:=gppwLetterCode a) (b:=0) hle (by omega) hpos.ne' _ [] _ []
    | cons b bs=>
      by_cases hab:a=b
      · subst b
        simp only [gppwCodeWord,Bool.false_eq_true,if_false,if_true,gppw_listSign_equal_head,gppwLcp,if_pos rfl,List.cons.injEq,true_and]
        rw [ih bs (!rev)]
        by_cases ht:as=bs
        · simp [ht]
        · cases rev <;> simp [ht,pow_add] <;> ring
      · have hne:gppwLetterCode a≠gppwLetterCode b:=fun h=>hab (gppwLetterCode_inj h)
        have ha:=gppwLetterCode_le a
        have hb:=gppwLetterCode_le b
        cases rev
        · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,
            Bool.not_false,gppwLcp,hab,List.cons.injEq,false_and,pow_zero,one_mul]
          exact gppwListCode_same_comparison hne _ _ _ _
        · simp only [gppwCodeWord,gppwReverseDigit,Bool.false_eq_true,if_false,if_true,
            Bool.not_true,gppwLcp,hab,List.cons.injEq,false_and,pow_zero,mul_one]
          exact gppwListCode_reverse_comparison ha hb hne _ _ _ _

lemma gppwCodeWord_distinct (u v:List Letter) (h:u≠v) (rev:Bool):
    gppwCodeWord true rev u≠gppwCodeWord true rev v:=by
  intro he
  have hprod:=gppwCodeWord_sign_product u v rev
  rw [he,gppwOrderSign_self,mul_zero,if_neg h] at hprod
  have hn:((if rev then -1 else 1):ℂ)≠0:=by cases rev <;> norm_num
  exact (mul_ne_zero hn (pow_ne_zero _ (by norm_num))) hprod.symm

lemma gppwCodeWord_base_distinct (u v:List Letter) (h:u≠v):
    gppwCodeWord false false u≠gppwCodeWord false false v:=by
  intro he
  have hprod:=gppwCodeWord_sign_product u v false
  rw [he,gppwOrderSign_self,zero_mul,if_neg h] at hprod
  exact (mul_ne_zero (by norm_num : (if false then -1 else 1:ℂ)≠0) (pow_ne_zero _ (by norm_num))) hprod.symm

#print axioms gppwCodeWord_sign_product
end
end R407
