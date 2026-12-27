import R256.ActualBinaryCosh

/-! Exact full finite binary probability (each independent fair bit has
probability 1/2), actual predictable Hilbert increments and actual
squared-increment clock. A norm crossing while the spent clock does
not exceed B has Gaussian tail by backward induction. No Brownian
construction, Ito theorem, conditional tail or stopping estimate is
assumed. -/
namespace R256.Actual
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def binaryAverage : ℕ → (List Bool→ℝ) → ℝ
  | 0, F => F []
  | n+1, F => (binaryAverage n (fun p=>F (false::p))+binaryAverage n (fun p=>F (true::p)))/2

theorem binaryAverage_const (n:ℕ) (c:ℝ) :
    binaryAverage n (fun _=>c)=c := by
  induction n with
  |zero => rfl
  |succ n ih => simp only [binaryAverage,ih]; ring

theorem binaryAverage_congr (n:ℕ) (F G : List Bool→ℝ)
    (h: ∀ p,p.length=n→F p=G p) : binaryAverage n F=binaryAverage n G := by
  induction n generalizing F G with
  |zero => exact h [] rfl
  |succ n ih =>
    simp only [binaryAverage]
    rw [ih (fun p=>F (false::p)) (fun p=>G (false::p)) (fun p hp=>h _ (by simp [hp])),
      ih (fun p=>F (true::p)) (fun p=>G (true::p)) (fun p hp=>h _ (by simp [hp]))]

theorem binaryAverage_mono (n:ℕ) (F G : List Bool→ℝ)
    (h: ∀ p,p.length=n→F p≤G p) : binaryAverage n F≤binaryAverage n G := by
  induction n generalizing F G with
  |zero => exact h [] rfl
  |succ n ih =>
    simp only [binaryAverage]
    have h0 := ih (fun p=>F (false::p)) (fun p=>G (false::p)) (fun p hp=>h _ (by simp [hp]))
    have h1 := ih (fun p=>F (true::p)) (fun p=>G (true::p)) (fun p hp=>h _ (by simp [hp]))
    linarith

def binaryProbability (n:ℕ) (E : List Bool→Prop) : ℝ :=
  binaryAverage n (fun p=>if E p then 1 else 0)

theorem binaryProbability_nonneg (n:ℕ) (E : List Bool→Prop) :
    0≤binaryProbability n E := by
  unfold binaryProbability
  apply (le_of_eq (binaryAverage_const n 0).symm).trans
  apply binaryAverage_mono
  intro p hp
  split <;> norm_num

theorem binaryProbability_le_one (n:ℕ) (E : List Bool→Prop) :
    binaryProbability n E≤1 := by
  unfold binaryProbability
  apply le_trans ?_ (le_of_eq (binaryAverage_const n 1))
  apply binaryAverage_mono
  intro p hp
  split <;> norm_num

theorem binaryProbability_congr (n:ℕ) (E F : List Bool→Prop)
    (h: ∀ p, p.length=n→(E p↔F p)) :
    binaryProbability n E=binaryProbability n F := by
  apply binaryAverage_congr
  intro p hp
  rw [propext (h p hp)]

theorem binaryProbability_const (n:ℕ) (P:Prop) :
    binaryProbability n (fun _=>P)=if P then 1 else 0 := binaryAverage_const _ _

theorem binaryProbability_succ (n:ℕ) (E:List Bool→Prop) :
    binaryProbability (n+1) E=(binaryProbability n (fun p=>E (false::p))+
      binaryProbability n (fun p=>E (true::p)))/2 := rfl

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def binaryStep (v:H) (b:Bool) : H := if b then v else -v

def binaryWalk (v : List Bool→H) (w:List Bool) (x:H) : List Bool→H
  | [] => x
  | b::p => binaryWalk v (w++[b]) (x+binaryStep (v w) b) p

def binaryEnergy (v : List Bool→H) (w:List Bool) : List Bool→ℝ
  | [] => 0
  | b::p => ‖v w‖^2+binaryEnergy v (w++[b]) p

theorem binaryEnergy_nonneg (v : List Bool→H) (w p:List Bool) :
    0≤binaryEnergy v w p := by
  induction p generalizing w with
  |nil => simp [binaryEnergy]
  |cons b p ih =>
    simp only [binaryEnergy]
    exact add_nonneg (sq_nonneg _) (ih _)

def binaryHits (v : List Bool→H) (r : ℝ) (w:List Bool) (x:H) (B:ℝ) :
    List Bool→Prop
  | [] => r≤‖x‖
  | b::p => r≤‖x‖ ∨ (‖v w‖^2≤B ∧
      binaryHits v r (w++[b]) (x+binaryStep (v w) b) (B-‖v w‖^2) p)

theorem binaryHits_iff (v:List Bool→H) (r:ℝ) (w:List Bool) (x:H)
    {B:ℝ} (hB:0≤B) (p:List Bool) :
    binaryHits v r w x B p ↔ ∃ a b:List Bool,p=a++b ∧
        binaryEnergy v w a≤B ∧ r≤‖binaryWalk v w x a‖ := by
  induction p generalizing w x B with
  |nil =>
    constructor
    · intro h
      exact ⟨[],[],rfl,hB,h⟩
    · rintro ⟨a,b,hab,_,he⟩
      have ha : a=[] := by
        have hh := (List.append_eq_nil_iff.mp hab.symm).1
        exact hh
      subst a
      exact he
  |cons c p ih =>
    constructor
    · intro h
      rcases h with h|⟨h,h'⟩
      · exact ⟨[],c::p,rfl,hB,h⟩
      · obtain ⟨a,b,hab,hen,hhit⟩ := (ih _ _ (sub_nonneg.mpr h)).mp h'
        exact ⟨c::a,b,by simp [hab], by simp only [binaryEnergy]; linarith,hhit⟩
    · rintro ⟨a,b,hab,hen,hhit⟩
      cases a with
      |nil => exact Or.inl hhit
      |cons d a =>
        obtain ⟨hcd,hp⟩ := List.cons.inj hab
        subst d
        have H : ‖v w‖^2≤B := by
          simp only [binaryEnergy] at hen
          linarith [binaryEnergy_nonneg v (w++[c]) a]
        refine Or.inr ⟨H,(ih _ _ (sub_nonneg.mpr H)).mpr ⟨a,b,hp,?_,hhit⟩⟩
        simp only [binaryEnergy] at hen
        linarith

theorem binaryHitsProbability_of_hit (n:ℕ) (v:List Bool→H) (r B:ℝ)
    (w:List Bool) (x:H) (h:r≤‖x‖) :
    binaryProbability n (binaryHits v r w x B)=1 := by
  have H : ∀ p,binaryHits v r w x B p := by
    intro p
    cases p <;> simp [binaryHits,h]
  rw [binaryProbability_congr n _ (fun _=>True) (fun p hp=>iff_true_intro (H p))]
  simp [binaryProbability_const]

theorem binaryHitsProbability_zero (v:List Bool→H) (r B:ℝ) (w:List Bool) (x:H)
    (h:¬r≤‖x‖) : binaryProbability 0 (binaryHits v r w x B)=0 := by
  simp [binaryProbability,binaryAverage,binaryHits,h]

theorem binaryHitsProbability_succ_of_budget (n:ℕ) (v:List Bool→H)
    (r B:ℝ) (w:List Bool) (x:H) (hn:¬r≤‖x‖) (hB:‖v w‖^2≤B) :
    binaryProbability (n+1) (binaryHits v r w x B)=
     (binaryProbability n (binaryHits v r (w++[false]) (x-v w) (B-‖v w‖^2))+
      binaryProbability n (binaryHits v r (w++[true]) (x+v w) (B-‖v w‖^2)))/2 := by
  rw [binaryProbability_succ]
  congr 1 <;> congr 1
  · apply binaryProbability_congr
    intro p hp
    simp [binaryHits,binaryStep,hn,hB,sub_eq_add_neg]
  · apply binaryProbability_congr
    intro p hp
    simp [binaryHits,binaryStep,hn,hB]

theorem binaryHitsProbability_succ_over_budget (n:ℕ) (v:List Bool→H)
    (r B:ℝ) (w:List Bool) (x:H) (hn:¬r≤‖x‖) (hB:¬‖v w‖^2≤B) :
    binaryProbability (n+1) (binaryHits v r w x B)=0 := by
  rw [binaryProbability_succ]
  have h (b:Bool) : binaryProbability n (fun p=>binaryHits v r w x B (b::p))=0 := by
    rw [binaryProbability_congr n _ (fun _=>False) (fun p hp=>by simp [binaryHits,hn,hB])]
    simp [binaryProbability_const]
  rw [h false,h true]
  norm_num

private def binaryPotential (r l B:ℝ) (x:H) : ℝ :=
  2*Real.exp (-l*r+l^2*B/2)*Real.cosh (l*‖x‖)

private theorem binaryPotential_nonneg (r l B:ℝ) (x:H) :
    0≤binaryPotential r l B x := by unfold binaryPotential; positivity

private theorem binaryPotential_cross (r l B:ℝ) (x:H)
    (hl:0≤l) (hB:0≤B) (h:r≤‖x‖) : 1≤binaryPotential r l B x := by
  have hc : Real.exp (l*‖x‖)≤2*Real.cosh (l*‖x‖) := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(l*‖x‖))]
  have hh : 0≤-l*r+l^2*B/2+l*‖x‖ := by nlinarith [mul_nonneg hl (sub_nonneg.mpr h),mul_nonneg (sq_nonneg l) hB]
  calc
    1≤Real.exp (-l*r+l^2*B/2+l*‖x‖) := by simpa using Real.exp_le_exp.mpr hh
    _=Real.exp (-l*r+l^2*B/2)*Real.exp (l*‖x‖) := Real.exp_add _ _
    _≤Real.exp (-l*r+l^2*B/2)*(2*Real.cosh (l*‖x‖)) := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
    _=binaryPotential r l B x := by unfold binaryPotential; ring

theorem actual_binary_cosh_hitting (n:ℕ) (v:List Bool→H)
    (r l B:ℝ) (w:List Bool) (x:H) (hl:0≤l) (hB:0≤B) :
    binaryProbability n (binaryHits v r w x B)≤binaryPotential r l B x := by
  induction n generalizing w x B with
  |zero =>
    by_cases h:r≤‖x‖
    · rw [binaryHitsProbability_of_hit _ _ _ _ _ _ h]
      exact binaryPotential_cross _ _ _ _ hl hB h
    · rw [binaryHitsProbability_zero _ _ _ _ _ h]
      exact binaryPotential_nonneg _ _ _ _
  |succ n ih =>
    by_cases h:r≤‖x‖
    · rw [binaryHitsProbability_of_hit _ _ _ _ _ _ h]
      exact binaryPotential_cross _ _ _ _ hl hB h
    by_cases hh:‖v w‖^2≤B
    · rw [binaryHitsProbability_succ_of_budget _ _ _ _ _ _ h hh]
      have h0 := ih (B:=B-‖v w‖^2) (w:=w++[false]) (x:=x-v w) (sub_nonneg.mpr hh)
      have h1 := ih (B:=B-‖v w‖^2) (w:=w++[true]) (x:=x+v w) (sub_nonneg.mpr hh)
      calc
        _≤(binaryPotential r l (B-‖v w‖^2) (x-v w)+
            binaryPotential r l (B-‖v w‖^2) (x+v w))/2 := by linarith
        _=2*Real.exp (-l*r+l^2*(B-‖v w‖^2)/2)*
            ((Real.cosh (l*‖x+v w‖)+Real.cosh (l*‖x-v w‖))/2) := by unfold binaryPotential; ring
        _≤2*Real.exp (-l*r+l^2*(B-‖v w‖^2)/2)*
            (Real.cosh (l*‖x‖)*Real.exp (l^2*‖v w‖^2/2)) :=
          mul_le_mul_of_nonneg_left (actual_hilbert_cosh_binary x (v w) hl) (by positivity)
        _=binaryPotential r l B x := by
          unfold binaryPotential
          have he : -l*r+l^2*(B-‖v w‖^2)/2+l^2*‖v w‖^2/2=-l*r+l^2*B/2 := by ring
          calc
            _=2*(Real.exp (-l*r+l^2*(B-‖v w‖^2)/2)*Real.exp (l^2*‖v w‖^2/2))*Real.cosh (l*‖x‖) := by ring
            _=_ := by rw [←Real.exp_add,he]
    · rw [binaryHitsProbability_succ_over_budget _ _ _ _ _ _ h hh]
      exact binaryPotential_nonneg _ _ _ _

theorem actual_binary_clock_tail (n:ℕ) (v:List Bool→H) {r B:ℝ}
    (w:List Bool) (hr:0≤r) (hB:0<B) :
    binaryProbability n (fun p=>∃ a b:List Bool,p=a++b ∧
        binaryEnergy v w a≤B ∧ r≤‖binaryWalk v w 0 a‖)
      ≤2*Real.exp (-r^2/(2*B)) := by
  rw [binaryProbability_congr n _ (binaryHits v r w 0 B) (fun p hp=>(binaryHits_iff v r w 0 hB.le p).symm)]
  refine (actual_binary_cosh_hitting n v r (r/B) B w 0 (by positivity) hB.le).trans_eq ?_
  unfold binaryPotential
  simp only [norm_zero,mul_zero,Real.cosh_zero,mul_one]
  congr 2
  field_simp [hB.ne'] <;> ring

end
end R256.Actual
