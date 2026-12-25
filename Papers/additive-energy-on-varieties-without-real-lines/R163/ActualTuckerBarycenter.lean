import R163.ActualTuckerParity

/-! Metric realization of the exact combinatorial subdivisions.
Every vertex is an actual barycenter of a nested nonempty face; pairwise
distance shrinks by the standard dimension/(dimension+1) factor. -/
namespace R163.Actual.Tucker
open scoped BigOperators
open Set

noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def bary (s:List E) : E := (s.length:ℝ)⁻¹ • s.sum

@[simp] theorem bary_singleton (v:E) : bary [v]=v := by simp [bary]

theorem bary_neg (s:List E) : bary (s.map Neg.neg)=-(bary s) := by
  have hs : (s.map Neg.neg).sum= -s.sum := by
    induction s with
    | nil => simp
    | cons a s ih => simp [ih,add_comm]
  simp [bary,hs,smul_neg]

theorem bary_weights (s:List E) (hs:0<s.length) :
    ∑ _i : Fin s.length, (s.length:ℝ)⁻¹=1 := by simp [show (s.length:ℝ)≠0 by exact_mod_cast hs.ne']

theorem bary_eq_finset (s:List E) :
    bary s=∑ i:Fin s.length,(s.length:ℝ)⁻¹ • s.get i := by
  rw [bary,←Finset.smul_sum,←List.sum_ofFn,List.ofFn_get]

theorem bary_mem_convex {S:Set E} (hS:Convex ℝ S) {s:List E} (hs:0<s.length)
    (hm:∀ x∈s,x∈S) : bary s∈S := by
  rw [bary_eq_finset]
  apply hS.sum_mem
  · intro i hi; positivity
  · exact bary_weights s hs
  · intro i hi; exact hm _ (s.get_mem i)

theorem norm_bary_sub_le {s:List E} (hs:0<s.length) (y:E) (D:ℝ)
    (h:∀ x∈s,‖x-y‖≤D) : ‖bary s-y‖≤D := by
  have he : bary s-y=∑ i : Fin s.length,(s.length:ℝ)⁻¹ • (s.get i-y) := by
    simp only [smul_sub,Finset.sum_sub_distrib,←bary_eq_finset]
    rw [←Finset.sum_smul,bary_weights s hs,one_smul]
  rw [he]
  apply (norm_sum_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0≤(s.length:ℝ)⁻¹ by positivity)]
  calc
    _≤∑ _i:Fin s.length,(s.length:ℝ)⁻¹*D := Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (h _ (s.get_mem i)) (by positivity))
    _=D := by rw [←Finset.sum_mul,bary_weights s hs,one_mul]

theorem norm_bary_pair_le {s t:List E} (hs:0<s.length) (ht:0<t.length) (D:ℝ)
    (h:∀ x∈s,∀ y∈t,‖x-y‖≤D) : ‖bary s-bary t‖≤D := by
  apply norm_bary_sub_le hs _ _ 
  intro x hx
  rw [norm_sub_rev]
  apply norm_bary_sub_le ht
  intro y hy
  rw [norm_sub_rev]
  exact h x hx y hy

theorem exists_perm_append_of_sublist {V:Type*} {s t:List V} (h:s.Sublist t) :
    ∃ u,t.Perm (s++u) := by
  induction h with
  | slnil => exact ⟨[],List.Perm.nil⟩
  | cons a h ih =>
    obtain ⟨u,hu⟩:=ih
    exact ⟨a::u,(hu.cons a).trans List.perm_middle.symm⟩
  | cons₂ a h ih =>
    obtain ⟨u,hu⟩:=ih
    exact ⟨u,hu.cons a⟩

theorem bary_perm {s t:List E} (h:s.Perm t) : bary s=bary t := by
  unfold bary
  rw [h.length_eq,h.sum_eq]

theorem bary_append_coeff {s t:List E} (hs:0<s.length) (ht:0<t.length) :
    bary (s++t)-bary s=((t.length:ℝ)/((s.length:ℝ)+(t.length:ℝ))) • (bary t-bary s) := by
  have hS : (s.length:ℝ)≠0 := by exact_mod_cast hs.ne'
  have hT : (t.length:ℝ)≠0 := by exact_mod_cast ht.ne'
  have hST : (s.length:ℝ)+(t.length:ℝ)≠0 := by positivity
  simp only [bary,List.length_append,Nat.cast_add,List.sum_append,smul_add,smul_sub,smul_smul,div_eq_mul_inv]
  have h1 : (((s.length:ℝ)+(t.length:ℝ))⁻¹ - (s.length:ℝ)⁻¹)=
      -((t.length:ℝ)*((s.length:ℝ)+(t.length:ℝ))⁻¹*(s.length:ℝ)⁻¹) := by
    field_simp <;> ring
  have h2 : (t.length:ℝ)*((s.length:ℝ)+(t.length:ℝ))⁻¹*(t.length:ℝ)⁻¹=
      ((s.length:ℝ)+(t.length:ℝ))⁻¹ := by field_simp <;> ring
  rw [h2,add_sub_right_comm,←sub_smul,h1,neg_smul]
  abel

theorem bary_nested_contraction {s t:List E} (h:s.Sublist t) (hs:0<s.length)
    (d:ℕ) (hd:t.length≤d) (D:ℝ) (hD:0≤D)
    (hdiam:∀ x∈t,∀ y∈t,‖x-y‖≤D) :
    ‖bary t-bary s‖≤((d:ℝ)-1)/(d:ℝ)*D := by
  obtain ⟨u,hu⟩:=exists_perm_append_of_sublist h
  have hlen:=hu.length_eq
  rw [List.length_append] at hlen
  have hd1:1≤d := by omega
  have hh:1≤(d:ℝ):=by exact_mod_cast hd1
  have hq:0≤((d:ℝ)-1)/(d:ℝ) := div_nonneg (sub_nonneg.mpr hh) (by positivity)
  by_cases hz:u=[]
  · subst u
    simp only [List.append_nil] at hu
    rw [bary_perm hu,sub_self,norm_zero]
    exact mul_nonneg hq hD
  · have hU:0<u.length:=List.length_pos.mpr hz
    have hD2 : ‖bary u-bary s‖≤D := by
      apply norm_bary_pair_le hU hs
      intro x hx y hy
      exact hdiam x (hu.mem_iff.mpr (List.mem_append_right _ hx)) y (h.mem hy)
    rw [bary_perm hu,bary_append_coeff hs hU,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left hD2 (by positivity : 0≤(u.length:ℝ)/((s.length:ℝ)+(u.length:ℝ)))).trans
    apply mul_le_mul_of_nonneg_right _ hD
    have hn:0<(s.length:ℝ)+(u.length:ℝ) := by positivity
    have hdp:0<(d:ℝ):=by exact_mod_cast hd1
    have hsum : (s.length:ℝ)+(u.length:ℝ)≤(d:ℝ) := by exact_mod_cast (hlen ▸ hd)
    have hs1:1≤(s.length:ℝ) := by exact_mod_cast hs
    apply (div_le_div_iff₀ hn hdp).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (le_of_lt hdp)]

theorem subdivision_flags {s t:List E} (ht:t∈subdivide bary s) :
    ∃ flags:List (List E), t=flags.map bary ∧
      (∀ u∈flags,0<u.length ∧ u.Sublist s) ∧
      flags.Pairwise (fun u v=>v.Sublist u) := by
  induction hn:s.length using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    cases s with
    | nil => simp at ht; exact ⟨[],ht,by simp,by simp⟩
    | cons v s =>
      rw [subdivide_cons,cone,List.mem_map] at ht
      obtain ⟨w,hw,rfl⟩:=ht
      obtain ⟨u,hu,hwu⟩:=List.mem_flatMap.mp hw
      have hlen:=face_length hu
      have hlt:u.length<n := by omega
      obtain ⟨flags,hf,hsub,hpair⟩:=ih u.length hlt hwu rfl
      have hu':u.Sublist (v::s):=face_sublist hu
      refine ⟨(v::s)::flags,by simp [hf],?_,List.Pairwise.cons ?_ hpair⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ⟨by simp,List.Sublist.refl _⟩
        · exact ⟨(hsub a ha).1,(hsub a ha).2.trans hu'⟩
      · intro a ha
        exact (hsub a ha).2.trans hu'

theorem subdivide_convex {S:Set E} (hS:Convex ℝ S) {s t:List E}
    (hs:∀ x∈s,x∈S) (ht:t∈subdivide bary s) : ∀ x∈t,x∈S := by
  obtain ⟨flags,rfl,hsub,hpair⟩:=subdivision_flags ht
  intro x hx
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  apply bary_mem_convex hS (hsub u hu).1
  intro y hy
  exact hs y ((hsub u hu).2.mem hy)

theorem nested_pair_total {V:Type*} {l:List (List V)} (h:l.Pairwise (fun u v=>v.Sublist u))
    {u v:List V} (hu:u∈l) (hv:v∈l) : u.Sublist v ∨ v.Sublist u := by
  induction l generalizing u v with
  | nil => simp at hu
  | cons w l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp hu with hu0|huL
    · subst u
      rcases List.mem_cons.mp hv with hv0|hvL
      · subst v; exact Or.inl (List.Sublist.refl _)
      · exact Or.inr (h.1 v hvL)
    · rcases List.mem_cons.mp hv with hv0|hvL
      · subst v; exact Or.inl (h.1 u huL)
      · exact ih h.2 huL hvL

theorem subdivide_diameter {s t:List E} (d:ℕ) (hd:s.length≤d)
    (D:ℝ) (hD:0≤D) (hs:∀ x∈s,∀ y∈s,‖x-y‖≤D) (ht:t∈subdivide bary s) :
    ∀ x∈t,∀ y∈t,‖x-y‖≤((d:ℝ)-1)/(d:ℝ)*D := by
  obtain ⟨flags,rfl,hsub,hpair⟩:=subdivision_flags ht
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hy
  have htodo : ∀ a∈flags,∀ b∈flags,b.Sublist a→
      ‖bary a-bary b‖≤((d:ℝ)-1)/(d:ℝ)*D := by
    intro a ha b hb hba
    apply bary_nested_contraction hba (hsub b hb).1 d ((hsub a ha).2.length_le.trans hd) D hD
    exact fun x hx y hy=>hs x ((hsub a ha).2.mem hx) y ((hsub a ha).2.mem hy)
  have htot:=nested_pair_total hpair hu hv
  rcases htot with h|h
  · rw [norm_sub_rev]; exact htodo v hv u hu h
  · exact htodo u hu v hv h

end
end R163.Actual.Tucker
