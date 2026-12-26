import Mathlib
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def sparseScale (n J i:ℕ):ℕ:=i*n/J

lemma sparseScale_mono (n J:ℕ):Monotone (sparseScale n J):=by
  intro i j hij
  unfold sparseScale
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n hij)
lemma sparseScale_zero (n J:ℕ):sparseScale n J 0=0:=by simp [sparseScale]
lemma sparseScale_end (n J:ℕ)(hJ:0 < J):sparseScale n J J=n:=by unfold sparseScale;rw [Nat.mul_comm,Nat.mul_div_cancel _ hJ]
lemma sparseScale_le {n J i:ℕ}(hJ:0 < J)(hi:i ≤ J):sparseScale n J i ≤ n:=by exact (sparseScale_mono n J hi).trans_eq (sparseScale_end n J hJ)
lemma sparseScale_step (n J i:ℕ)(hJ:0 < J):sparseScale n J (i+1)  ≤  sparseScale n J i+n/J+1:=by
  unfold sparseScale
  have h1:=Nat.mod_lt (i*n) hJ
  have h2:=Nat.mod_lt n hJ
  have he1:=Nat.div_add_mod (i*n) J
  have he2:=Nat.div_add_mod n J
  have H:((i+1)*n/J)*J < (i*n/J+n/J+2)*J:=by
    calc
      _ ≤ (i+1)*n:=Nat.div_mul_le_self _ _
      _=i*n+n:=by ring
      _=(i*n/J)*J+(n/J)*J+(i*n%J+n%J):=by nlinarith only [he1,he2]
      _ < (i*n/J+n/J+2)*J:=by rw [Nat.add_mul,Nat.add_mul];omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right H)

/-- Every intermediate integer level has an actual previous sparse
level within the prescribed bounded gap. Both endpoints are kept. -/
theorem sparseScale_previous {n J a i:ℕ}(hJ:0 < J)(ha:a ≤ J)(hi:i  ≤  sparseScale n J a):
    ∃h ≤ a,sparseScale n J h ≤ i ∧ i  ≤  sparseScale n J h+n/J+1:=by
  let A:=(Finset.range (a+1)).filter fun h=>sparseScale n J h ≤ i
  have hA:A.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [sparseScale_zero]⟩⟩
  obtain ⟨h,hh,hMax⟩:=Finset.exists_max_image A id hA
  obtain ⟨hha,hhi⟩:=Finset.mem_filter.mp hh
  have hha':h ≤ a:=by have H:=Finset.mem_range.mp hha;omega
  refine ⟨h,hha',hhi,?_⟩
  by_cases he:h=a
  · subst h
    exact hi.trans (Nat.le_add_right _ _) |>.trans (Nat.le_succ _)
  · have hNext:h+1 ≤ a:=by omega
    have hN:i  <  sparseScale n J (h+1):=by
      apply Classical.byContradiction
      intro HH
      have H:(h+1) ∈ A:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt HH⟩
      have H2:=hMax (h+1) H
      simp only [id_eq] at H2
      omega
    have hStep:=sparseScale_step n J h hJ
    omega

/-- Critical drop over the genuine sampled physical scales (not
their index numbers), source CSWZ II (3.26)-(3.31). -/
theorem sparse_actual_critical_scale (n J:ℕ)(hJ:0 < J)(g:ℕ → ℝ)(hg:Monotone g)(hg0:g 0=0)
    {k σ:ℝ}(hk:0 < k)(hσ:0 ≤ σ):
    ∃a ≤ J,∃R:ℝ,0 ≤ R ∧ R=k*(sparseScale n J a:ℝ)-g a ∧ 
      (∀h ≤ J,k*(sparseScale n J h:ℝ)-g h ≤ R) ∧ 
      (∀h ≤ J,g a-g h ≤ k*((sparseScale n J a:ℝ)-(sparseScale n J h:ℝ))) ∧ 
      (R ≤ σ*(n:ℝ)  →  ∀h ≤ J,k*(sparseScale n J h:ℝ)-σ*(n:ℝ) ≤ g h) ∧ 
      (σ*(n:ℝ) ≤ R  →  σ*(n:ℝ)/k ≤ (sparseScale n J a:ℝ) ∧ g a ≤ (k-σ)*(sparseScale n J a:ℝ)):=by
  let A:=Finset.range (J+1)
  let f:=fun h=>k*(sparseScale n J h:ℝ)-g h
  obtain ⟨a,ha,hMax⟩:=Finset.exists_max_image A f ⟨0,Finset.mem_range.mpr (by omega)⟩
  have haJ:a ≤ J:=by have H:=Finset.mem_range.mp ha;omega
  let R:=f a
  have hR:0 ≤ R:=by
    have H:=hMax 0 (Finset.mem_range.mpr (by omega))
    simpa [R,f,sparseScale_zero,hg0] using H
  have hAll:∀h ≤ J,f h ≤ R:=fun h hh=>hMax h (Finset.mem_range.mpr (by omega))
  refine ⟨a,haJ,R,hR,rfl,hAll,?_,?_,?_⟩
  · intro h hh
    have H:=hAll h hh
    unfold R f at H
    nlinarith only [H]
  · intro hR h hh
    have H:=hAll h hh
    unfold f at H
    linarith only [hR,H]
  · intro hR
    have hga:0 ≤ g a:=by rw [←hg0];exact hg (Nat.zero_le _)
    have hA:(sparseScale n J a:ℝ) ≤ n:=by exact_mod_cast sparseScale_le hJ haJ
    have hσA:=mul_le_mul_of_nonneg_left hA hσ
    unfold R f at hR
    exact ⟨(div_le_iff₀ hk).mpr (by nlinarith only [hR,hga]),by nlinarith only [hR,hσA]⟩
end
end R339.CSWZ
