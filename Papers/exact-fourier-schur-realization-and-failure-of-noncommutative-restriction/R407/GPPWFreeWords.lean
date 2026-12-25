import R407.ActualTree
import R407.GPPWTriangular
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Lex
namespace R407
open FreeGroup Finset
noncomputable section
open Classical
set_option maxHeartbeats 1800000

/-- Reduced words have no adjacent inverse letters. -/
def gppwClean (w:List Letter):Prop:=w.Chain' (fun a b=>b≠flipLetter a)

lemma gppw_reduce_clean (w:List Letter):gppwClean (FreeGroup.reduce w):=by
  apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
  intro a b l₁ l₂ h hab
  subst b
  rcases a with ⟨a,e⟩
  exact FreeGroup.reduce.not (by simpa [flipLetter] using h)

lemma gppw_clean_reduce (w:List Letter) (hw:gppwClean w):FreeGroup.reduce w=w:=by
  induction w with
  | nil=>rfl
  | cons a as ih =>
    have ha:=show as.Chain' (fun a b=>b≠flipLetter a) from hw.tail
    rw [FreeGroup.reduce.cons,ih ha]
    cases as with
    | nil=>rfl
    | cons b bs =>
      have hn:b≠flipLetter a:=(List.chain'_cons.mp hw).1
      rcases a with ⟨a,e⟩
      rcases b with ⟨b,f⟩
      cases e <;> cases f <;> by_cases h:a=b <;> simp_all [flipLetter]

lemma gppw_toWord_clean (g:FreeRankTwo):gppwClean g.toWord:=by
  rw [←FreeGroup.reduce_toWord g]
  exact gppw_reduce_clean _

lemma gppw_clean_invRev (w:List Letter) (hw:gppwClean w):gppwClean (FreeGroup.invRev w):=by
  have h:FreeGroup.reduce (FreeGroup.invRev w)=FreeGroup.invRev w:=by rw [FreeGroup.reduce_invRev,gppw_clean_reduce w hw]
  rw [←h]
  exact gppw_reduce_clean _

def gppwLcp : List Letter→List Letter→ℕ
  | a::as,b::bs=>if a=b then 1+gppwLcp as bs else 0
  | _,_=>0

lemma gppwLcp_le_left (a b:List Letter):gppwLcp a b≤a.length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [gppwLcp]
  | cons a as ih =>
    cases b with
    | nil=>simp [gppwLcp]
    | cons b bs =>
      by_cases h:a=b
      · have hi:=ih bs
        simp [gppwLcp,h]
        omega
      · simp [gppwLcp,h]

lemma gppwLcp_le_right (a b:List Letter):gppwLcp a b≤b.length:=by
  induction a generalizing b with
  | nil=>cases b <;> simp [gppwLcp]
  | cons a as ih =>
    cases b with
    | nil=>simp [gppwLcp]
    | cons b bs =>
      by_cases h:a=b
      · have hi:=ih bs
        simp [gppwLcp,h]
        omega
      · simp [gppwLcp,h]

lemma gppwLcp_self (w:List Letter):gppwLcp w w=w.length:=by
  induction w with
  | nil=>rfl
  | cons a as ih=>simp [gppwLcp,ih,Nat.add_comm]

/-- Exact cancellation length for two true reduced words: remove twice
their common initial length. -/
theorem gppw_reduce_length_lcp (a b:List Letter) (ha:gppwClean a) (hb:gppwClean b):
    (FreeGroup.reduce (FreeGroup.invRev a++b)).length=a.length+b.length-2*gppwLcp a b:=by
  induction a generalizing b with
  | nil =>
    simp [gppwLcp,gppw_clean_reduce b hb]
  | cons a as ih =>
    cases b with
    | nil =>
      rw [List.append_nil,gppw_clean_reduce _ (gppw_clean_invRev _ ha)]
      simp [gppwLcp]
    | cons b bs =>
      by_cases he:a=b
      · subst b
        have hstep:FreeGroup.Red.Step (FreeGroup.invRev (a::as)++a::bs) (FreeGroup.invRev as++bs):=by
          rw [FreeGroup.invRev_cons,List.append_assoc]
          rcases a with ⟨a,e⟩
          exact FreeGroup.Red.Step.cons_not_rev.append_left
        rw [FreeGroup.reduce.Step.eq hstep, ih bs ha.tail hb.tail]
        simp [gppwLcp]
        have h1:=gppwLcp_le_left as bs
        have h2:=gppwLcp_le_right as bs
        omega
      · have hclean:gppwClean (FreeGroup.invRev (a::as)++b::bs):=by
          apply List.Chain'.append (gppw_clean_invRev _ ha) hb
          intro x hx y hy
          rw [FreeGroup.invRev_cons] at hx
          have hx':x=flipLetter a:=by
            have hrev:FreeGroup.invRev [a]=[flipLetter a]:=by rcases a with ⟨a,e⟩;rfl
            rw [hrev,List.getLast?_append_cons] at hx
            exact (by simpa using hx : flipLetter a=x).symm
          have hy':y=b:=by exact (by simpa using hy : b=y).symm
          subst x;subst y
          rw [flipLetter_flip]
          exact Ne.symm he
        rw [gppw_clean_reduce _ hclean]
        simp [gppwLcp,he]

/-- The actual group distance |ts⁻¹| comes from the longest common prefix of
the inverse reduced words. -/
theorem gppw_norm_lcp (t s:FreeRankTwo):
    FreeGroup.norm (t*s⁻¹)=FreeGroup.norm t+FreeGroup.norm s-
      2*gppwLcp t⁻¹.toWord s⁻¹.toWord:=by
  have h:=gppw_reduce_length_lcp t⁻¹.toWord s⁻¹.toWord (gppw_toWord_clean t⁻¹) (gppw_toWord_clean s⁻¹)
  rw [←FreeGroup.toWord_inv,inv_inv,←FreeGroup.toWord_mul] at h
  simpa [FreeGroup.norm] using h

lemma gppw_i_phase (t s:FreeRankTwo):
    freePhaseSymbol Complex.I (t*s⁻¹)=
      Complex.I^(FreeGroup.norm t)*Complex.I^(FreeGroup.norm s)*(-1:ℂ)^gppwLcp t⁻¹.toWord s⁻¹.toWord:=by
  let n:=FreeGroup.norm t+FreeGroup.norm s
  let k:=gppwLcp t⁻¹.toWord s⁻¹.toWord
  have hk1:k≤FreeGroup.norm t:=by simpa [k,FreeGroup.norm] using gppwLcp_le_left t⁻¹.toWord s⁻¹.toWord
  have hk2:k≤FreeGroup.norm s:=by simpa [k,FreeGroup.norm] using gppwLcp_le_right t⁻¹.toWord s⁻¹.toWord
  have hk:2*k≤n:=by dsimp[n];omega
  rw [freePhaseSymbol,gppw_norm_lcp,←pow_add]
  change Complex.I^(n-2*k)=Complex.I^n*(-1:ℂ)^k
  have hpow:Complex.I^(2*k)=(-1:ℂ)^k:=by rw [pow_mul,Complex.I_sq]
  have hh:Complex.I^(n-2*k)*(-1:ℂ)^k=Complex.I^n:=by rw [←hpow,←pow_add,Nat.sub_add_cancel hk]
  have hs:(-1:ℂ)^k*(-1:ℂ)^k=1:=by rw [←mul_pow];norm_num
  calc
    _=Complex.I^(n-2*k)*((-1:ℂ)^k*(-1:ℂ)^k):=by rw [hs,mul_one]
    _=_:=by rw [←mul_assoc,hh]

#print axioms gppw_norm_lcp
#print axioms gppw_i_phase
end
end R407
