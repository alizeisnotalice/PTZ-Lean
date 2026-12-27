import Caloric.ActualSpatialSeparation

/-! The published counting bound for one arbitrary actual point per
Cantor group. This uses the first varying digit, not a uniform grid
surrogate. The small-rho assumption is weaker than both paper rows. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real Finset

lemma card_common_prefix {k n:ℕ} (hn:n≤k) (S:Finset (Fin k→Bool))
    (h:∀ e∈S,∀ f∈S,∀ j:Fin k,(j:ℕ)<n→e j=f j) :
    S.card≤2^(k-n) := by
  classical
  let F (e:S) (j:Fin (k-n)) : Bool := e.val ⟨n+j.val,by omega⟩
  have hF : Function.Injective F := by
    intro e f hef
    apply Subtype.ext
    funext j
    by_cases hj:(j:ℕ)<n
    · exact h e.val e.property f.val f.property j hj
    · have hnJ : n≤(j:ℕ) := le_of_not_gt hj
      let j' : Fin (k-n) := ⟨j.val-n,by omega⟩
      have he := congrFun hef j'
      change e.val ⟨n+j'.val,by omega⟩=f.val ⟨n+j'.val,by omega⟩ at he
      have heq : (⟨n+j'.val,by omega⟩:Fin k)=j := Fin.ext (by dsimp [j'];omega)
      rwa [heq] at he
  have hCard := Fintype.card_le_of_injective F hF
  simpa [Fintype.card_fun] using hCard

lemma spatial_first_varying {k:ℕ} (S:Finset (Fin k→Bool)) (h:1<S.card) :
    ∃ i:Fin k,(∃ e∈S,∃ f∈S,e i≠f i)∧
      ∀ e∈S,∀ f∈S,∀ j:Fin k,j< i→e j=f j := by
  classical
  obtain ⟨e,he,f,hf,hef⟩ := Finset.one_lt_card.1 h
  obtain ⟨i,hi,hDiff⟩ := distinct_prefix_first_diff hef
  have hN : ∃ n:ℕ,∃ hn:n<k,∃ e∈S,∃ f∈S,e ⟨n,hn⟩≠f ⟨n,hn⟩ :=
    ⟨i.val,i.isLt,e,he,f,hf,hDiff⟩
  let n := Nat.find hN
  obtain ⟨hn,e',he',f',hf',hN'⟩ := Nat.find_spec hN
  refine ⟨⟨n,hn⟩,⟨e',he',f',hf',hN'⟩,?_⟩
  intro g hg l hl j hj
  by_contra h0
  exact (Nat.find_min' hN ⟨j.isLt,g,hg,l,hl,h0⟩).not_gt hj

lemma spatial_power_count {ρ R:ℝ} (hρ:0<ρ) (hsmall:ρ≤(1/2:ℝ)^8)
    {j:ℕ} (hR:1≤R) (h:((1/2:ℝ)^18)≤4*R*ρ^j) :
    (2:ℝ)^(j+1)≤64*R^(1/8:ℝ) := by
  have hPow : ρ^j≤((1/2:ℝ)^8)^j := pow_le_pow_left₀ hρ.le hsmall _
  have h1 : ((1/2:ℝ)^18)≤4*R*((1/2:ℝ)^8)^j :=
    h.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
  have h2 : (2:ℝ)^(8*j) * ((1/2:ℝ)^8)^j=1 := by
    rw [pow_mul,←mul_pow]
    norm_num
  have h3 : (2:ℝ)^(8*j)≤(2:ℝ)^20*R := by
    have h' := mul_le_mul_of_nonneg_left h1 (by positivity : 0≤(2:ℝ)^(8*j))
    have he : (2:ℝ)^(8*j)*(4*R*((1/2:ℝ)^8)^j)=4*R := by
      calc
        _=4*R*((2:ℝ)^(8*j)*((1/2:ℝ)^8)^j) := by ring
        _=_ := by rw [h2,mul_one]
    rw [he] at h'
    norm_num at h' ⊢
    linarith
  apply (pow_le_pow_iff_left₀ (by positivity : 0≤(2:ℝ)^(j+1))
    (by positivity : 0≤64*R^(1/8:ℝ)) (by norm_num : (8:ℕ)≠0)).1
  have hRpow : (R^(1/8:ℝ))^(8:ℕ)=R := by
    rw [←rpow_natCast,←rpow_mul (by linarith : 0≤R)]
    norm_num
  rw [mul_pow,hRpow,←pow_mul,show (j+1)*8=8*j+8 by omega,pow_add]
  calc
    _≤((2:ℝ)^20*R)*2^8 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _≤_ := by norm_num;nlinarith

theorem actual_spatial_group_count {ρ:ℝ} (hρ:0<ρ) (hsmall:ρ≤(1/2:ℝ)^8)
    {k:ℕ} (hk:0<k) (x:(Fin k→Bool)→ℝ)
    (hx:∀ e,x e∈rescaledCantorPiece ((1/2:ℝ)^18) ρ e)
    (y R:ℝ) (hR:1≤R) :
    (((univ.filter (fun e=>x e∈Icc (y-R) (y+R)) : Finset (Fin k→Bool)).card):ℝ)≤
      64*R^(1/8:ℝ) := by
  classical
  let S := univ.filter (fun e:Fin k→Bool=>x e∈Icc (y-R) (y+R))
  change (S.card:ℝ)≤_
  by_cases h0:S.card≤1
  · have hd : (S.card:ℝ)≤1 := by exact_mod_cast h0
    have hp : 1≤R^(1/8:ℝ) := (Real.one_le_rpow hR (by norm_num))
    linarith
  · have hN : 1<S.card := lt_of_not_ge h0
    obtain ⟨i,⟨e,he,f,hf,hDiff⟩,hB⟩ := spatial_first_varying S hN
    have hcard := card_common_prefix (n:=(i:ℕ)) i.isLt.le S
      (fun e he f hf j hj=>hB e he f hf j hj)
    have hcard' : (S.card:ℝ)≤(2:ℝ)^(k-(i:ℕ)) := by exact_mod_cast hcard
    have hsep := rescaled_piece_separation (b:=(1/2:ℝ)^18)
      (by norm_num) hρ (by norm_num at hsmall <;> linarith) (hB e he f hf) hDiff (hx e) (hx f)
    have he' : x e∈Icc (y-R) (y+R) := (mem_filter.1 he).2
    have hf' : x f∈Icc (y-R) (y+R) := (mem_filter.1 hf).2
    have hU : |x e-x f|≤2*R := abs_le.2 ⟨by linarith [he'.1,hf'.2],by linarith [he'.2,hf'.1]⟩
    have hP := (div_le_iff₀ (by positivity : 0<2*ρ^(k-1))).1 (hsep.trans hU)
    let j := k-1-(i:ℕ)
    have hK : k-1=(i:ℕ)+j := by dsimp [j];omega
    have hEq : ρ^(k-1)=ρ^(i:ℕ)*ρ^j := by rw [hK,pow_add]
    have hP' : (1/2:ℝ)^18 ≤4*R*ρ^j := by
      rw [hEq] at hP
      have hh : (1/2:ℝ)^18*ρ^(i:ℕ)≤(4*R*ρ^j)*ρ^(i:ℕ) := by
        calc
          _≤2*R*(2*(ρ^(i:ℕ)*ρ^j)) := hP
          _=_ := by ring
      exact le_of_mul_le_mul_right hh (pow_pos hρ (i:ℕ))
    have hEqK : k-(i:ℕ)=j+1 := by dsimp [j];omega
    rw [hEqK] at hcard'
    exact hcard'.trans (spatial_power_count hρ hsmall hR hP')

end Caloric.Actual
