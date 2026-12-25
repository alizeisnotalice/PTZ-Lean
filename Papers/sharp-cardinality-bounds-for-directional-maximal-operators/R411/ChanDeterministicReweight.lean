import Mathlib
namespace R411
universe u
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

/-- A local weighted receiver records the true number of new crossings
of each hyperplane and the actual parent it belongs to. It is an
abstract combinatorial interface for the cutting lemma, not an asserted
existence of geometric cuts. -/
structure ChanLocalWeightedReceiver (H I : Type) [Fintype H] (b k : ℕ)
    (cross : I→H→Bool) (d : ℕ) (A : ℝ) where
  Result : I→Type u
  crossings : ∀ i,Result i→H→ℕ
  X : I→(H→ℝ)→ℝ
  hX : ∀ i w,0≤X i w
  hXsum : ∀ (s : Finset I) (w : H→ℝ), (∀ h,0<w h)→
    (∑ i∈s,X i w)≤(∑ h,w h)^d
  hResult : ∀ i (w : H→ℝ), (∀ h,0<w h)→
    ∃ t : Result i,
      (∀ h,cross i h=false→crossings i t h=0) ∧
      (∑ h,w h*((1+(b:ℝ)⁻¹)^(crossings i t h)-1))≤
        A*(X i w)^((d:ℝ)⁻¹)+
        ((1+(b:ℝ)⁻¹)^k-1)*(∑ h,w h*(if cross i h then 1 else 0))

def chanGrowth (b k : ℕ) (hit : Bool) (ell : ℕ) : ℝ :=
  (1+(b:ℝ)⁻¹)^ell * if hit then ((1+(b:ℝ)⁻¹)^k)⁻¹ else 1

lemma chanGrowth_pos (b k : ℕ) (hb : 0<b) (hit : Bool) (ell : ℕ) : 0<chanGrowth b k hit ell := by
  unfold chanGrowth
  split_ifs <;> positivity

/-- Exact penalty cancellation: the entire weighted parent-crossing
mass disappears from the potential increment. This is a deterministic
replacement for the random permutation and Chernoff bound. -/
theorem chanPenalty_cancel {H : Type} [Fintype H] {b k : ℕ} (hb : 0<b)
    (w : H→ℝ) (hit : H→Bool) (ell : H→ℕ) (M : ℝ)
    (hM : 0≤M) (h0 : ∀ h,hit h=false→ell h=0)
    (h : (∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1))≤
      M+((1+(b:ℝ)⁻¹)^k-1)*(∑ h,w h*(if hit h then 1 else 0))) :
    (∑ h,w h*chanGrowth b k (hit h) (ell h))≤(∑ h,w h)+M := by
  let ρ := (1+(b:ℝ)⁻¹)^k
  have hn : 0≤(b:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg b)
  have hρ : 1≤ρ := one_le_pow₀ (by linarith)
  have hρ0 : 0<ρ := lt_of_lt_of_le zero_lt_one hρ
  have E (h : H) : w h*chanGrowth b k (hit h) (ell h)=
      w h+ρ⁻¹*(w h*((1+(b:ℝ)⁻¹)^ell h-1)-(ρ-1)*(w h*(if hit h then 1 else 0))) := by
    cases H : hit h
    · simp [chanGrowth,H,h0 h H]
    · simp only [chanGrowth,H,if_true,mul_one]
      have hh : ρ⁻¹*ρ=1 := inv_mul_cancel₀ hρ0.ne'
      change w h*((1+(b:ℝ)⁻¹)^ell h*ρ⁻¹)=w h+ρ⁻¹*(w h*((1+(b:ℝ)⁻¹)^ell h-1)-(ρ-1)*w h)
      linarith only [congrArg (fun z : ℝ=>w h*z) hh]
  simp_rw [E]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  have HH : (∑ h,w h*((1+(b:ℝ)⁻¹)^ell h-1))-(ρ-1)*(∑ h,w h*(if hit h then 1 else 0))≤M := by
    exact sub_le_iff_le_add.2 (by simpa [ρ] using h)
  have hρinv : ρ⁻¹≤1 := inv_le_one_of_one_le₀ hρ
  exact add_le_add_left ((mul_le_mul_of_nonneg_left HH (inv_nonneg.mpr hρ0.le)).trans
    (mul_le_of_le_one_left hM hρinv)) _

/-- Greedily choose the remaining parent with the smallest actual local
weighted vertex count. Its cost is at most W/(number parents)^(1/d). -/
lemma chanMinVertexCost {H I : Type} [Fintype H] {b k d : ℕ} {A : ℝ}
    (cross : I→H→Bool) (R : ChanLocalWeightedReceiver H I b k cross d A)
    (hd : 0<d) (s : Finset I) (hs : s.Nonempty) (w : H→ℝ) (hw : ∀ h,0<w h)
    (hW : 0<∑ h,w h) :
    ∃ i∈s,(R.X i w)^((d:ℝ)⁻¹)≤(∑ h,w h)/(s.card:ℝ)^((d:ℝ)⁻¹) := by
  obtain ⟨i,hi,hmin⟩:=s.exists_min_image (fun i=>R.X i w) hs
  have H : (s.card:ℝ)*R.X i w≤(∑ h,w h)^d := by
    calc
      _=∑ j∈s,R.X i w := by simp [nsmul_eq_mul]
      _≤∑ j∈s,R.X j w := Finset.sum_le_sum (fun j hj=>hmin j hj)
      _≤_ := R.hXsum s w hw
  have hs0 : (0:ℝ)<s.card := by exact_mod_cast hs.card_pos
  have hh : R.X i w≤(∑ h,w h)^d/(s.card:ℝ) := (le_div_iff₀ hs0).2 (by convert H using 1; ring)
  refine ⟨i,hi,?_⟩
  have HH := Real.rpow_le_rpow (R.hX i w) hh (inv_nonneg.mpr (by positivity : (0:ℝ)≤d))
  rw [Real.div_rpow (by positivity) hs0.le,← Real.rpow_natCast,← Real.rpow_mul hW.le,
     mul_inv_cancel₀ (by exact_mod_cast hd.ne' : (d:ℝ)≠0),Real.rpow_one] at HH
  exact HH

/-- A complete deterministic finite weighted refinement budget given the
local X-sensitive cutting receiver. The choices are genuine individual
parent outputs, and every parent is processed once. -/
theorem chanDeterministicWeightedRefinement {H I : Type} [Fintype H] [Nonempty H] {b k d : ℕ} {A : ℝ}
    (cross : I→H→Bool) (R : ChanLocalWeightedReceiver H I b k cross d A)
    (hb : 0<b) (hd : 0<d) (hA : 0≤A) (s : Finset I)
    (w : H→ℝ) (hw : ∀ h,0<w h) :
    ∃ t : ∀ i : s,R.Result i.val,
      (∀ (i : s) h,cross i.val h=false→R.crossings i.val (t i) h=0) ∧
      (∑ h,w h*∏ i : s,chanGrowth b k (cross i.val h) (R.crossings i.val (t i) h))≤
        (∑ h,w h)*∏ j∈Finset.range s.card,(1+A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)) := by
  classical
  induction s using Finset.strongInductionOn generalizing w
  rename_i s IH
  by_cases hs : s.Nonempty
  · have hW : 0<∑ h,w h := Finset.sum_pos (fun h _=>hw h) Finset.univ_nonempty
    obtain ⟨i,hi,hMin⟩:=chanMinVertexCost cross R hd s hs w hw hW
    obtain ⟨t,h0,hRes⟩:=R.hResult i w hw
    let w' (h : H) := w h*chanGrowth b k (cross i h) (R.crossings i t h)
    have hw' : ∀ h,0<w' h := fun h=>mul_pos (hw h) (chanGrowth_pos b k hb _ _)
    have hUpdate : (∑ h,w' h)≤(∑ h,w h)*(1+A/(s.card:ℝ)^((d:ℝ)⁻¹)) := by
      have H := chanPenalty_cancel hb w (cross i) (R.crossings i t) (A*(R.X i w)^((d:ℝ)⁻¹))
        (mul_nonneg hA (Real.rpow_nonneg (R.hX i w) _)) h0 hRes
      refine H.trans ?_
      rw [mul_add,mul_one]
      apply add_le_add_left
      exact (mul_le_mul_of_nonneg_left hMin hA).trans_eq (by ring)
    let u := s.erase i
    have hu : u⊂s := Finset.erase_ssubset hi
    obtain ⟨z,hz,hRec⟩:=IH u hu w' hw'
    let Z (l : s) : R.Result l.val := if h : l.val=i then h.symm ▸ t else
      z ⟨l.val,Finset.mem_erase.mpr ⟨h,l.property⟩⟩
    refine ⟨Z,?_,?_⟩
    · intro l h hhit
      unfold Z
      split_ifs with hli
      · subst hli
        exact h0 _ hhit
      · exact hz ⟨l.val,Finset.mem_erase.mpr ⟨hli,l.property⟩⟩ h hhit
    have hProd (h : H) :
        (∏ l : s,chanGrowth b k (cross l.val h) (R.crossings l.val (Z l) h)) =
        chanGrowth b k (cross i h) (R.crossings i t h)*
          ∏ l : u,chanGrowth b k (cross l.val h) (R.crossings l.val (z l) h) := by
      let x : s := ⟨i,hi⟩
      let f (l : s) := chanGrowth b k (cross l.val h) (R.crossings l.val (Z l) h)
      have hx : x∈(Finset.univ : Finset s) := Finset.mem_univ x
      rw [← Finset.mul_prod_erase _ _ hx]
      have hF : f x=chanGrowth b k (cross i h) (R.crossings i t h) := by simp [f,Z,x]
      change f x * (∏ l∈Finset.univ.erase x,f l)=_
      rw [hF]
      congr 1
      apply Finset.prod_bij (fun l hl=>⟨l.val,Finset.mem_erase.mpr
        ⟨fun he=> (Finset.mem_erase.mp hl).1 (Subtype.ext he),l.property⟩⟩)
      · intro l hl
        exact Finset.mem_univ _
      · intro l₁ l₂ h₁ h₂ he
        exact Subtype.ext (congrArg (fun q : ↥u=>q.val) he)
      · intro l hl
        refine ⟨⟨l.val,(Finset.mem_erase.mp l.property).2⟩,?_,rfl⟩
        exact Finset.mem_erase.mpr ⟨fun he=>(Finset.mem_erase.mp l.property).1 (congrArg Subtype.val he),Finset.mem_univ _⟩
      · intro l hl
        have hne : l.val≠i := fun he=>(Finset.mem_erase.mp hl).1 (Subtype.ext he)
        simp only [f,Z,dif_neg hne]
    have hE : (∑ h,w h*∏ l : s,chanGrowth b k (cross l.val h) (R.crossings l.val (Z l) h)) =
      ∑ h,w' h*∏ l : u,chanGrowth b k (cross l.val h) (R.crossings l.val (z l) h) := by
      simp_rw [hProd,← mul_assoc]
      rfl
    rw [hE]
    refine hRec.trans ?_
    have hPos : 0≤∏ j∈Finset.range u.card,(1+A/((j+1:ℕ):ℝ)^((d:ℝ)⁻¹)) :=
      Finset.prod_nonneg (fun j hj=>by positivity)
    refine (mul_le_mul_of_nonneg_right hUpdate hPos).trans_eq ?_
    have hcard : u.card+1=s.card := Finset.card_erase_add_one hi
    conv_rhs => rw [← hcard,Finset.prod_range_succ]
    have H : (u.card+1:ℕ)=s.card := hcard
    simp only [H]
    ring
  · have he := Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    letI : IsEmpty (↑(∅ : Finset I)) := inferInstance
    exact ⟨fun i=>isEmptyElim i,fun i=>isEmptyElim i,by simp⟩

end
end R411
