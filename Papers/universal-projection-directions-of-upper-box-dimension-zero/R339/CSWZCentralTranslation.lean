import R339.CSWZCubeHierarchy
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def centralAt {d:ℕ}(L i:ℕ)(x:Param d):Prop:=
  ∀a:Fin d,(1:ℝ)/4≤Int.fract (x a/baseScale L i)∧Int.fract (x a/baseScale L i)<3/4

lemma quarter_move (x:ℝ):∃k:Fin 4,(1:ℝ)/4≤Int.fract (x+(k.val:ℝ)/4)∧Int.fract (x+(k.val:ℝ)/4)<3/4:=by
  let f:=Int.fract x
  have hf0:0≤f:=Int.fract_nonneg x
  have hf1:f<1:=Int.fract_lt_one x
  have he:∀t:ℝ,Int.fract (x+t)=Int.fract (f+t):=by
    intro t
    have H:f+(⌊x⌋:ℝ)=x:=Int.fract_add_floor x
    rw [←H,add_assoc,add_comm (⌊x⌋:ℝ),←add_assoc,Int.fract_add_intCast]
  by_cases h1:f<1/4
  · refine ⟨1,?_⟩
    norm_num only [Fin.val_one,Nat.cast_one]
    rw [he,Int.fract_eq_self.mpr (by constructor <;> linarith)]
    constructor <;> linarith
  · by_cases h2:f<3/4
    · refine ⟨0,?_⟩
      simp only [Fin.val_zero,Nat.cast_zero,zero_div,add_zero]
      exact ⟨le_of_not_gt h1,h2⟩
    · refine ⟨2,?_⟩
      change (1:ℝ)/4≤Int.fract (x+2/4)∧Int.fract (x+2/4)<3/4
      rw [he,show f+(2:ℝ)/4=(f-1/2)+1 by ring,Int.fract_add_one,
        Int.fract_eq_self.mpr (by constructor <;> linarith)]
      constructor <;> linarith

def quarterShift {d:ℕ}(L i:ℕ)(v:Fin d→Fin 4):Param d:=
  fun a=>(v a).val*baseScale L i/4

lemma quarterShift_range {d:ℕ}(L i:ℕ)(v:Fin d→Fin 4)(a:Fin d):
    0≤quarterShift L i v a∧quarterShift L i v a≤(3/4:ℝ)*baseScale L i:=by
  have hv:((v a).val:ℝ)≤3:=by exact_mod_cast (show (v a).val≤3 by omega)
  unfold quarterShift
  exact ⟨by have :=baseScale_pos L i;positivity,by nlinarith [mul_le_mul_of_nonneg_right hv (baseScale_pos L i).le]⟩

lemma quarterShift_central {d:ℕ}(L i:ℕ)(x:Param d):
    ∃v:Fin d→Fin 4,centralAt L i (x+quarterShift L i v):=by
  choose v hv using fun a:Fin d=>quarter_move (x a/baseScale L i)
  refine ⟨v,?_⟩
  intro a
  have h:baseScale L i≠0:=(baseScale_pos L i).ne'
  have he:(x+quarterShift L i v) a/baseScale L i=x a/baseScale L i+((v a).val:ℝ)/4:=by
    change (x a+((v a).val:ℝ)*baseScale L i/4)/baseScale L i=_
    field_simp [h] <;> (try ring) <;> (try simp)
  rw [he]
  exact hv a

lemma quarterShift_lattice {d L i j:ℕ}(hL:2≤L)(hij:i<j)(v:Fin d→Fin 4):
    ∃u:Lattice d,quarterShift L i v=gridCenter (baseScale L j) u:=by
  have Hdiff:2≤L*j-L*i:=by
    have H: L*(i+1)≤L*j:=Nat.mul_le_mul_left L (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at H
    omega
  let K:=2^(L*j-L*i-2)
  refine ⟨fun a=>(v a).val*K,?_⟩
  funext a
  have hRatio:=dyScale_ratio (show L*i≤L*j from Nat.mul_le_mul_left L hij.le)
  have hExp:L*j-L*i=(L*j-L*i-2)+2:=by omega
  have hPow:((2:ℝ)^(L*j-L*i))=4*(K:ℝ):=by
    unfold K
    push_cast
    conv_lhs=>rw [hExp,pow_add]
    ring
  unfold quarterShift gridCenter baseScale
  rw [hRatio,hPow]
  push_cast
  ring

lemma centralAt_shift_lattice {d L i:ℕ}(x t:Param d)
    (ht:∃u:Lattice d,t=gridCenter (baseScale L i) u)(h:centralAt L i x):
    centralAt L i (x+t):=by
  obtain ⟨u,rfl⟩:=ht
  intro a
  have he:(x+gridCenter (baseScale L i) u) a/baseScale L i=x a/baseScale L i+(u a:ℝ):=by
    change (x a+(u a:ℝ)*baseScale L i)/baseScale L i=_
    field_simp [(baseScale_pos L i).ne']
  rw [he,Int.fract_add_intCast]
  exact h a

lemma gridCenter_add {d:ℕ}(h:ℝ)(u v:Lattice d):
    gridCenter h u+gridCenter h v=gridCenter h (u+v):=by
  funext i
  unfold gridCenter
  simp only [Pi.add_apply,Int.cast_add]
  ring

/-- Centralize one scale by selecting from only 4^d quarter
translations, retaining at least that inverse fraction of
actual points. -/
theorem quarterShift_heavy {d:ℕ}(L i:ℕ)(P:Finset (Param d))(hP:P.Nonempty)(t:Param d):
    ∃v:Fin d→Fin 4,∃Q⊆P,Q.Nonempty∧P.card≤(4:ℕ)^d*Q.card∧
      ∀x∈Q,centralAt L i (x+t+quarterShift L i v):=by
  choose a ha using fun x:Param d=>quarterShift_central L i (x+t)
  let F:=fun v:Fin d→Fin 4=>P.filter fun x=>a x=v
  obtain ⟨v,hv,hMax⟩:=Finset.exists_max_image Finset.univ (fun v=>(F v).card) Finset.univ_nonempty
  have hC:P.card≤(4:ℕ)^d*(F v).card:=by
    rw [Finset.card_eq_sum_card_fiberwise (t:=Finset.univ) (fun x hx=>Finset.mem_univ (a x))]
    calc
      _≤∑u:Fin d→Fin 4,(F v).card:=Finset.sum_le_sum fun u hu=>hMax u hu
      _=_:=by simp [Fintype.card_fun]
  have hF:(F v).Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,mul_zero] at hC
    exact hP.card_pos.not_le hC
  refine ⟨v,F v,Finset.filter_subset _ _,hF,hC,?_⟩
  intro x hx
  rw [←(Finset.mem_filter.mp hx).2]
  exact ha x

/-- Backwards centralization, preserving every previously
established finer native grid property by an exact lattice
translation. Translation stays at most one current cell width. -/
theorem centralize_fine_levels {d L n:ℕ}(hL:2≤L)(P:Finset (Param d))(hP:P.Nonempty):
    ∀m≤n,∃Q⊆P,∃t:Param d,Q.Nonempty∧P.card≤((4:ℕ)^d)^m*Q.card∧
      (∃u:Lattice d,t=gridCenter (baseScale L n) u)∧
      (∀a,0≤t a∧t a≤baseScale L (n-m))∧
      ∀x∈Q,∀i:ℕ, n-m ≤ i → i < n → centralAt L i (x+t):=by
  intro m hm
  induction m with
  |zero=>
    refine ⟨P,Finset.Subset.refl _,0,hP,by simp,⟨0,?_⟩,?_,?_⟩
    · funext i;simp [gridCenter]
    · intro a;exact ⟨le_rfl,(baseScale_pos L _).le⟩
    · intro x hx i hi hi';omega
  |succ m ih=>
    obtain ⟨U,hU,t,hUn,hLoss,ht,htB,hCent⟩:=ih (by omega:m≤n)
    let j:=n-(m+1)
    have hj:j<n:=by unfold j;omega
    have hj1:j+1=n-m:=by unfold j;omega
    obtain ⟨v,Q,hQ,hQn,hQLoss,hQCent⟩:=quarterShift_heavy L j U hUn t
    let t':=t+quarterShift L j v
    have hδ:=quarterShift_lattice hL hj v
    obtain ⟨u,hu⟩:=ht
    obtain ⟨w,hw⟩:=hδ
    have ht':∃w:Lattice d,t'=gridCenter (baseScale L n) w:=⟨u+w,by rw [show t'=t+quarterShift L j v from rfl,hu,hw,gridCenter_add]⟩
    have hRound:baseScale L (j+1)≤(1/4:ℝ)*baseScale L j:=by
      have he:baseScale L (j+1)=baseScale L j*dyScale L:=by unfold baseScale;rw [Nat.mul_succ,dyScale_mul]
      rw [he]
      have H:dyScale L≤(1/4:ℝ):=(dyScale_le 2 L hL).trans (by norm_num [dyScale])
      nlinarith [mul_le_mul_of_nonneg_left H (baseScale_pos L j).le]
    have ht'B:∀a,0≤t' a∧t' a≤baseScale L j:=by
      intro a
      have H:=htB a
      rw [←hj1] at H
      have hV:=quarterShift_range L j v a
      exact ⟨add_nonneg H.1 hV.1,by change t a+quarterShift L j v a≤_;linarith [H.2,hV.2,hRound]⟩
    refine ⟨Q,hQ.trans hU,t',hQn,?_,ht',ht'B,?_⟩
    · rw [pow_succ]
      exact hLoss.trans (by nlinarith [Nat.mul_le_mul_left (((4:ℕ)^d)^m) hQLoss])
    · intro x hx i hi hi'
      by_cases he:i=j
      · subst i
        simpa [t',add_assoc] using hQCent x hx
      · have hji : j < i := by omega
        have H:=centralAt_shift_lattice (x+t) (quarterShift L j v) (quarterShift_lattice hL hji v)
          (hCent x (hQ hx) i (by omega) (by assumption))
        simpa [t',add_assoc] using H

theorem centralize_unit_interior {d L n:ℕ}(hL:4≤L)(hn:0<n)
    (P:Finset (Param d))(hP:P.Nonempty)(hHalf:∀x∈P,∀a,(1:ℝ)/3≤x a∧x a≤2/3):
    ∃Q⊆P,∃t:Param d,Q.Nonempty∧P.card≤((4:ℕ)^d)^n*Q.card∧
      (∃u:Lattice d,t=gridCenter (baseScale L n) u)∧
      (∀x∈Q,∀a,0≤(x+t) a∧(x+t) a<1)∧
      ∀x∈Q,∀i<n,centralAt L i (x+t):=by
  obtain ⟨Q,hQ,t,hQn,hLoss,ht,htB,hCent⟩:=centralize_fine_levels (by omega:2≤L) P hP (n-1) (Nat.sub_le _ _)
  have hj:n-(n-1)=1:=by omega
  have hδ:baseScale L 1≤1/16:=by simpa [baseScale] using (dyScale_le 4 L hL).trans (by norm_num [dyScale] : dyScale 4≤1/16)
  have hT:∀x∈Q,∀a,1/4≤(x+t) a∧(x+t) a<3/4:=by
    intro x hx a
    have H:=hHalf x (hQ hx) a
    have H':=htB a
    rw [hj] at H'
    change 1/4≤x a+t a∧x a+t a<3/4
    constructor <;> linarith
  refine ⟨Q,hQ,t,hQn,hLoss.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.sub_le n 1))),ht,
    fun x hx a=>⟨by linarith [(hT x hx a).1],by linarith [(hT x hx a).2]⟩,?_⟩
  intro x hx i hi
  by_cases h0:i=0
  · subst i
    intro a
    have hS:baseScale L 0=1:=by simp [baseScale,dyScale]
    rw [hS,div_one,Int.fract_eq_self.mpr ⟨by linarith [(hT x hx a).1],by linarith [(hT x hx a).2]⟩]
    exact hT x hx a
  · exact hCent x hx i (by omega) hi

end
end R339.CSWZ
