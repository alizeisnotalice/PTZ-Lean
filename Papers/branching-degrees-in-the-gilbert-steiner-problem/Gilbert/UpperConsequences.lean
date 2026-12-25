import Gilbert.Restricted
import Gilbert.Statements
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS

theorem block_constant {p : ℝ} (hp : 1/2 < p) :
    2*blockK p = (2:ℝ)^(2*p+1)*(2*p+1)/(2*p-1) := by
  have h : 2*p-1≠0 := by linarith
  have hp2 : ((2:ℝ)^p)^2=(2:ℝ)^(2*p) := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤2)]; norm_num; congr 1; ring
  rw [blockK,hp2,Real.rpow_add_one (by norm_num : (2:ℝ)≠0)]
  field_simp; ring

/-- The absolute constants are allowed to depend on p, but not on d. -/
theorem log_spacing {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    ∃ C:ℝ, 0<C ∧ ∀ d:ℕ, 2≤d → (spacing d p:ℝ) ≤ C*Real.log d := by
  let a := 1-p
  let b := Real.log 2
  have ha : 0<a := by dsimp [a];linarith
  have hb : 0<b := Real.log_pos (by norm_num)
  have P : 0<2*p := by linarith
  let C := 2/b + 2/(a*b)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro d hd
  have D : (2:ℝ)≤d := by exact_mod_cast hd
  have D' : (0:ℝ)<d := by linarith
  have blog : b ≤ Real.log d := Real.log_le_log (by norm_num) D
  have xlog : Real.log (2*p) ≤ b := Real.log_le_log P (by linarith)
  have harg : 0≤Real.logb 2 (2*p*d)/a := by
    apply div_nonneg _ ha.le
    apply Real.logb_nonneg (by norm_num)
    nlinarith
  have ceil := (Nat.ceil_lt_add_one harg).le
  have rwl : Real.logb 2 (2*p*d) = (Real.log (2*p)+Real.log d)/b := by
    rw [Real.logb,Real.log_mul P.ne' D'.ne']
  rw [rwl] at ceil
  simp only [spacing, Nat.cast_add, Nat.cast_one]
  change 1+⌈Real.logb 2 (2*p*d)/a⌉₊ ≤ C*Real.log d
  have calc0 : 1 + (⌈Real.logb 2 (2*p*d)/a⌉₊:ℝ) ≤ 2+(Real.log (2*p)+Real.log d)/b/a := by
    rw [rwl]; linarith
  apply calc0.trans
  dsimp only [C]
  rw [add_mul]
  apply add_le_add
  · calc 2 = (2/b)*b := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left blog (by positivity)
  · calc
       _ ≤ (2*Real.log d)/b/a := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hb.le) ha.le
       _ = _ := by ring

theorem unrestricted_fixed_upper {p : ℝ} (hp : 1/2<p) (hp' : p<1) :
    ∃ C:ℝ, 0<C ∧ ∀ d:ℕ, 2≤d → ∀ G:Network d, ∀ v:Space d, G.IsOptimal p →
    (G.degree v:ℝ) ≤ C*(d:ℝ)^(1/(2*(1-p)))*Real.log d := by
  obtain ⟨C,hC,hc⟩ := log_spacing hp hp'
  let A := (2*blockK p)^(1/(2*(1-p)))
  have K := blockK_pos hp
  have Apos : 0<A := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C*A, mul_pos hC Apos,?_⟩
  intro d hd G v opt
  have D : 0<d := by omega
  have eqcap : oneClassCap d p = A*(d:ℝ)^(1/(2*(1-p))) := by
    exact Real.mul_rpow (by positivity) (Nat.cast_nonneg _)
  have h := G.degree_upper v hp hp' D opt
  rw [eqcap] at h
  apply h.trans
  convert mul_le_mul_of_nonneg_right (hc d hd)
    (mul_nonneg Apos.le (Real.rpow_nonneg (Nat.cast_nonneg d) (1/(2*(1-p))))) using 1
  ring

namespace Network
variable {d : ℕ} (G : Network d)
theorem star_outgoing_degree {z v : Space d} (star : G.IsSingleSourceStar z v) :
    G.degree v = ((Finset.univ.filter fun j => G.tail j=v).card)+1 := by
  classical
  obtain ⟨_,_,hne,⟨j,ht,hh⟩,all⟩ := star
  let s := Finset.univ.filter (fun j => G.tail j=v)
  have dis : j ∉ s := by
    intro hj; exact hne (ht.symm.trans (Finset.mem_filter.mp hj).2)
  have eq : (Finset.univ.filter fun k => G.tail k=v ∨ G.head k=v) = insert j s := by
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,s]
    constructor
    · intro _
      rcases all k with H|H
      · exact Or.inl (G.simple k j (Or.inl ⟨H.1.trans ht.symm,H.2.trans hh.symm⟩))
      · exact Or.inr H.1
    · rintro (rfl|h)
      · exact Or.inr hh
      · exact Or.inl h
  rw [degree,eq,Finset.card_insert_of_notMem dis]

end Network
theorem restricted_star_count_upper {d : ℕ} {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    {H : ℕ} {R : ℝ} (hR : 1≤R) {n : ℕ} (hn : n ∈ starSinkCounts d p (some H) (some R)) :
    (n:ℝ) ≤ (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p := by
  obtain ⟨G,z,v,opt,star,restr,num⟩ := hn
  have eq := G.star_outgoing_degree star
  have s : (Finset.univ.filter fun j => G.tail j=v).card = n := by omega
  simpa only [s] using G.outgoing_count_limits hp hp' hd opt v hR restr
end GS
