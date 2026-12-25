import Gilbert.Antipodes
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.EqualLadder
/-- A sufficient condition is phrased entirely in terms of finite signed sums of
transverse vectors. The conclusion constructs a true optimal free network. -/
theorem realized {q : ℕ} {α : Type*} [Fintype α] (W : α→Space q) (unit:∀ i,‖W i‖=1)
    (inj : Function.Injective W) (zero : ∑ i,W i=0) (hk : 2≤Fintype.card α)
    {p : ℝ} (hp : 0<p) (hp' : p<1)
    (cut : ∀ I : Finset α, let t := (I.card:ℝ); let b := ((Fintype.card α:ℕ):ℝ)^(p-1)
      (1-b^2)*‖∑ i∈I,W i‖^2 ≤ t^(2*p)-t^2*b^2) :
    Fintype.card α∈equalMassCounts (q+1) p := by
  classical
  let n := Fintype.card α
  let N := (n:ℝ)
  have n1: (1:ℝ)<N := by change 1<(n:ℝ); exact_mod_cast (show 1<n from by omega)
  have np : 0<N := by linarith
  let b:=N^(p-1)
  have b0:0<b := Real.rpow_pos_of_pos np _
  have b1:b<1 := Real.rpow_lt_one_of_one_lt_of_neg n1 (by linarith)
  have hs:0<1-b^2 := by nlinarith [mul_pos (sub_pos.mpr b1) (show 0<1+b by linarith)]
  let u := cat 1 (0:Space q)
  have un : ‖u‖=1 := by
    have eq := cat_norm 1 (0:Space q)
    simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),one_pow,add_zero] at eq
    change ‖cat 1 (0:Space q)‖=1; nlinarith [norm_nonneg (cat 1 (0:Space q))]
  let Z : α→Space (q+1) := fun i => latitude b (W i)
  have zu (i:α) : ‖Z i‖=1 := latitude_norm hs.le (unit _)
  have zi : Function.Injective Z := by
    intro i j eq
    exact inj (smul_right_injective _ (Real.sqrt_pos.mpr hs).ne' (cat_injective_right b eq))
  have sep i : Z i ≠ -u := by
    intro eq
    have H := congrArg (fun z:Space (q+1) => z 0) eq
    change b= -1 at H; linarith
  have bal : ∑ i,Z i=N^p • u := by
    change (∑ i,latitude b (W i))=_
    rw [latitude_sum,zero,smul_zero,Finset.card_univ,show N^p • u=cat (N^p) (0:Space q) from by
      dsimp only [u]; rw [cat_smul,mul_one,smul_zero]]
    apply congrArg (fun r:ℝ=>cat r (0:Space q)); change N*(N^(p-1))=N^p
    rw [←Real.rpow_one_add' np.le (by linarith : 1+(p-1) ≠ 0),show 1+(p-1)=p by ring]
  have test (I:Finset α) : ‖∑ i∈I,Z i‖ ≤ (I.card:ℝ)^p := by
    have T:= cut I
    change (1-b^2)*‖∑ i∈I,W i‖^2 ≤ (I.card:ℝ)^(2*p)-(I.card:ℝ)^2*b^2 at T
    have Y := latitude_budget W hs.le I
    have sq : ((I.card:ℝ)^p)^2=(I.card:ℝ)^(2*p) := by
      rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]; congr 1; push_cast; ring
    have P := Real.rpow_nonneg (Nat.cast_nonneg I.card) p
    change ‖∑ i∈I,latitude b (W i)‖ ≤ _
    apply le_of_not_gt; intro bad
    have G := mul_self_lt_mul_self P bad
    nlinarith only [G,T,Y,sq]
  let f := (Fintype.equivFin α).symm
  apply equal_mass_of_vectors (fun i => Z (f i)) u hk (fun i => zu _) (zi.comp f.injective) un (fun i => sep _) hp hp'
  · rw [f.sum_comp Z]; exact bal
  · intro I
    simpa [Finset.sum_map] using test (I.map f.toEmbedding)
end GS.EqualLadder
