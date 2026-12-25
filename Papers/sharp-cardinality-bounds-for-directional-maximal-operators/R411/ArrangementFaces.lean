import R411.GeometrySimplexCover
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ)

def value (j:Fin F)(x:DVec d):ℝ := c j+inner ℝ (a j) x

/-- Encode the three possible strict signs. None means equality. -/
def sign (x:ℝ):Option Bool := if 0<x then some true else if x<0 then some false else none

lemma sign_none {x:ℝ}:sign x=none ↔ x=0 := by unfold sign;split_ifs with h h' <;> simp_all <;> linarith
lemma sign_pos {x:ℝ}:sign x=some true ↔ 0<x := by unfold sign;split_ifs <;> simp_all
lemma sign_neg {x:ℝ}:sign x=some false ↔ x<0 := by unfold sign;split_ifs <;> simp_all <;> linarith

def signVector (x:DVec d):Fin F→Option Bool := fun j=>sign (value a c j x)

def exactFace (σ:Fin F→Option Bool):Set (DVec d) := {x | signVector a c x = σ}

def weakSign (σ:Option Bool)(x:ℝ):Prop :=
  match σ with
  | none => x=0
  | some true=>0≤x
  | some false=>x≤0

def closedFace (σ:Fin F→Option Bool):Set (DVec d):={x|∀ j,weakSign (σ j) (value a c j x)}

def below (τ σ:Fin F→Option Bool):Prop := ∀ j,τ j=none ∨ τ j=σ j
def strictBelow (τ σ:Fin F→Option Bool):Prop := below τ σ ∧ τ≠σ

lemma value_mix (j:Fin F)(x y:DVec d)(r s:ℝ)(h:r+s=1):
    value a c j (r•x+s•y)=r*value a c j x+s*value a c j y := by
  unfold value
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  have H:=congrArg (fun u:ℝ=>u*c j) h
  dsimp at H
  nlinarith only [H]
lemma value_ray (j:Fin F)(x y:DVec d)(t:ℝ):
    value a c j (x+t•(y-x))=value a c j x+t*(value a c j y-value a c j x) := by
  unfold value
  rw [inner_add_right,real_inner_smul_right,inner_sub_right]
  ring

lemma weakSign_iff {x:ℝ}{σ:Option Bool}:weakSign σ x↔sign x=none ∨ sign x=σ := by
  cases σ with
  | none=>simp [weakSign,sign_none]
  | some b=>
      cases b <;> simp only [weakSign,sign_none,sign_pos,sign_neg]
      · exact le_iff_eq_or_lt
      · constructor
        · intro h;rcases eq_or_lt_of_le h with h|h;exact Or.inl h.symm;exact Or.inr h
        · rintro (rfl|h) <;> linarith

lemma mem_closedFace {σ:Fin F→Option Bool}{x:DVec d}:
    x∈closedFace a c σ↔below (signVector a c x) σ:=by
  exact forall_congr' fun _=>weakSign_iff

lemma exact_mem_closed {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ):x∈closedFace a c σ:=by
  apply (mem_closedFace a c).2
  intro j;exact Or.inr (congrFun hx j)

lemma below_refl (σ:Fin F→Option Bool):below σ σ:=fun _=>Or.inr rfl
lemma below_trans {ρ τ σ:Fin F→Option Bool}(h:below ρ τ)(h':below τ σ):below ρ σ:=by
  intro j
  rcases h j with h0|h1
  · exact Or.inl h0
  · rw [h1];exact h' j

lemma closedFace_subset {τ σ:Fin F→Option Bool}(h:below τ σ):closedFace a c τ⊆closedFace a c σ:=by
  intro x hx;apply (mem_closedFace a c).2
  exact below_trans ((mem_closedFace a c).1 hx) h

lemma strictBelow_exists {τ σ:Fin F→Option Bool}(h:strictBelow τ σ):
    ∃ j,τ j=none ∧ σ j≠none:=by
  by_contra! H
  apply h.2
  funext j
  rcases h.1 j with e|e
  · exact e.trans (H j e).symm
  · exact e

lemma exactFace_zero {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ)(j:Fin F):
    value a c j x=0↔σ j=none:=by
  rw [←sign_none,←show signVector a c x=σ from hx]
  rfl
lemma exactFace_pos {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ)(j:Fin F):
    0<value a c j x↔σ j=some true :=by
  rw [←sign_pos,←show signVector a c x=σ from hx]
  rfl
lemma exactFace_neg {σ:Fin F→Option Bool}{x:DVec d}(hx:x∈exactFace a c σ)(j:Fin F):
    value a c j x<0↔σ j=some false :=by
  rw [←sign_neg,←show signVector a c x=σ from hx]
  rfl

lemma closedFace_closed (σ:Fin F→Option Bool):IsClosed (closedFace a c σ):=by
  rw [show closedFace a c σ= ⋂ j,{x:DVec d|weakSign (σ j) (value a c j x)} from by ext x; simp [closedFace]]
  apply isClosed_iInter
  intro j
  have H:Continuous (value a c j):=continuous_const.add (continuous_const.inner continuous_id)
  cases eq:σ j with
  | none=>simpa [weakSign,eq] using (isClosed_eq H continuous_const : IsClosed {x|value a c j x=(0:ℝ)})
  | some b=>cases b
            · simpa [weakSign,eq] using (isClosed_le H continuous_const : IsClosed {x|value a c j x≤(0:ℝ)})
            · simpa [weakSign,eq] using (isClosed_le continuous_const H : IsClosed {x|(0:ℝ)≤value a c j x})

lemma closedFace_convex (σ:Fin F→Option Bool):Convex ℝ (closedFace a c σ):=by
  rw [convex_iff_add_mem]
  intro x hx y hy r s r0 s0 rs j
  rw [value_mix a c j x y r s rs]
  have X:=hx j; have Y:=hy j
  cases e:σ j with
  | none=>simp [e,weakSign] at X Y ⊢;simp [X,Y]
  | some b=>cases b
            · simp [e,weakSign] at X Y ⊢;exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos r0 X) (mul_nonpos_of_nonneg_of_nonpos s0 Y)
            · simp [e,weakSign] at X Y ⊢;exact add_nonneg (mul_nonneg r0 X) (mul_nonneg s0 Y)

/-- An actual interior-in-the-face point plus a closed-face point is
strictly sign-compatible when the former has positive barycentric weight. -/
lemma mix_exact {σ:Fin F→Option Bool}{x y:DVec d}(hx:x∈exactFace a c σ)
    (hy:y∈closedFace a c σ){r s:ℝ}(r0:0<r)(s0:0≤s)(rs:r+s=1):
    r•x+s•y∈exactFace a c σ:=by
  change signVector a c _=σ
  funext j
  unfold signVector
  rw [value_mix a c j x y r s rs]
  have Y:=hy j
  cases e:σ j with
  | none=>rw [sign_none];have X:=(exactFace_zero a c hx j).2 e;simp [weakSign,e] at Y;simp [X,Y]
  | some b=>cases b
            · rw [sign_neg];have X:=(exactFace_neg a c hx j).2 e;simp [weakSign,e] at Y
              exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg r0 X) (mul_nonpos_of_nonneg_of_nonpos s0 Y)
            · rw [sign_pos];have X:=(exactFace_pos a c hx j).2 e;simp [weakSign,e] at Y
              exact add_pos_of_pos_of_nonneg (mul_pos r0 X) (mul_nonneg s0 Y)

end
end R411.Arrangement
