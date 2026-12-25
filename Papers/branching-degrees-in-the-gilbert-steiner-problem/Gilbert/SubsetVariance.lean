import Gilbert.BalancedCut
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {ι : Type*} {d : ℕ}

theorem subset_variance (s : Finset ι) (e : ι → Space d) (u : Space d) (unit : ‖u‖=1)
    {p : ℝ} (hp : 1/2<p) (hp' : p<1) (sp : 0<s.card)
    (bal : ∑ i ∈ s,e i = (s.card:ℝ)^p • u)
    (test : ∀ t ⊆ s, ‖∑ i ∈ t,e i‖ ≤ (t.card:ℝ)^p)
    (t : Finset ι) (ht : t⊆s) :
    let n := (s.card:ℝ); let b := n^(p-1)
    4*‖∑ i ∈ t,(e i-b • u)‖^2 ≤ n^2*b^2*((2:ℝ)^(2*(1-p))-1) := by
  classical
  let n : ℝ := s.card
  let b := n^(p-1)
  let z := fun i => e i-b • u
  have N : 0<n := by dsimp only [n]; exact_mod_cast sp
  have nn : n≠0 := N.ne'
  have B : 0<b := Real.rpow_pos_of_pos N _
  have nb : n*b=n^p := by dsimp only [b]; rw [Real.rpow_sub_one nn]; field_simp
  have total : ∑ i ∈ s,z i=0 := by
    dsimp only [z]; rw [Finset.sum_sub_distrib,bal,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    change n^p • u-(n*b) • u=0; rw [nb,sub_self]
  let t' := s\t
  let x := (t.card:ℝ)/n
  let y := (t'.card:ℝ)/n
  have sumxy : x+y=1 := by
    have h : (t'.card:ℝ)+(t.card:ℝ)=n := by dsimp only [t',n]; exact_mod_cast Finset.card_sdiff_add_card_eq_card ht
    dsimp only [x,y]; rw [←add_div,add_comm,h,div_self nn]
  have cpos : 0≤(2:ℝ)^(2*(1-p))-1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) (by linarith))
  have bound0 : 0≤n^2*b^2*((2:ℝ)^(2*(1-p))-1) := by positivity
  change 4*‖∑ i ∈ t,z i‖^2 ≤ _
  by_cases tp : t.Nonempty
  · by_cases cp : t'.Nonempty
    · have X : 0<x := div_pos (by exact_mod_cast Finset.card_pos.mpr tp) N
      have Y : 0<y := div_pos (by exact_mod_cast Finset.card_pos.mpr cp) N
      have identity (T : Finset ι) :
          (b*((T.card:ℝ)/n)) • u + n⁻¹ • (∑ i ∈ T,z i) = n⁻¹ • (∑ i ∈ T,e i) := by
        dsimp only [z]
        rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,smul_smul,smul_sub,smul_smul]
        rw [show b*((T.card:ℝ)/n)=n⁻¹*((T.card:ℝ)*b) by ring]; abel
      have htest (T : Finset ι) (hT : T⊆s) :
          ‖(b*((T.card:ℝ)/n)) • u + n⁻¹ • ∑ i ∈ T,z i‖ ≤ b*((T.card:ℝ)/n)^p := by
        rw [identity,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr N),Real.div_rpow (Nat.cast_nonneg _) N.le]
        apply (mul_le_mul_of_nonneg_left (test T hT) (inv_nonneg.mpr N.le)).trans
        apply le_of_eq
        rw [←nb]; field_simp; ring
      have cmp : ∑ i ∈ t',z i = -∑ i ∈ t,z i := by
        change ∑ i ∈ s\t,z i = _
        rw [Finset.sum_sdiff_eq_sub ht,total,zero_sub]
      have r := htest t' Finset.sdiff_subset
      rw [cmp,smul_neg,←sub_eq_add_neg] at r
      have cut := complementary_cut u (n⁻¹ • (∑ i ∈ t,z i)) unit B hp hp'.le X Y sumxy (htest t ht) r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr N)] at cut
      have hh := mul_le_mul_of_nonneg_left cut (sq_nonneg n)
      change 4*‖∑ i ∈ t,z i‖^2 ≤ n^2*b^2*((2:ℝ)^(2*(1-p))-1)
      convert hh using 1
      · field_simp
      · rw [mul_assoc (n^2)]
    · have he := Finset.not_nonempty_iff_eq_empty.mp cp
      have h := Finset.sum_sdiff ht (f:=z)
      change (∑ i ∈ t',z i)+(∑ i ∈ t,z i) = _ at h
      rw [he,Finset.sum_empty,zero_add,total] at h
      simpa [h] using bound0
  · have he := Finset.not_nonempty_iff_eq_empty.mp tp
    simpa [he] using bound0
end GS
