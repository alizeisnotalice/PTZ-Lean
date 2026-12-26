import R193.ActualLogConcavity1D
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev

/-! Exact endpoint polynomial Remez comparison, reconstructed on compact
Lebesgue sublevel sets using expanding mass quantiles. -/

namespace R193.Actual
open Set MeasureTheory Polynomial Finset
noncomputable section

def chebNode (k : ℕ) (i : Fin (k+1)) : ℝ := Real.cos ((i.val:ℝ)*Real.pi/k)

theorem chebNode_anti {k : ℕ} (hk : 0<k) : StrictAnti (chebNode k) := by
  intro i j hij
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hmem : ∀ l : Fin (k+1), (l.val:ℝ)*Real.pi/k∈Icc 0 Real.pi := by
    intro l
    have hl : (l.val:ℝ)≤k := by exact_mod_cast Nat.le_of_lt_succ l.isLt
    exact ⟨by positivity,(div_le_iff₀ hk').2 (by nlinarith [Real.pi_pos])⟩
  exact Real.strictAntiOn_cos (hmem i) (hmem j) ((div_lt_div_iff_of_pos_right hk').2
    (mul_lt_mul_of_pos_right (by exact_mod_cast hij) Real.pi_pos))

theorem chebNode_eval {k : ℕ} (hk : 0<k) (i : Fin (k+1)) :
    (chebT k).eval (chebNode k i)=(-1:ℝ)^i.val := by
  have hk' : (k:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hk)
  unfold chebNode chebT
  rw [Polynomial.Chebyshev.T_real_cos]
  push_cast
  rw [show (k:ℝ)*((i.val:ℝ)*Real.pi/k)=(i.val:ℝ)*Real.pi by field_simp]
  simpa using Real.cos_add_nat_mul_pi 0 i.val

theorem eval_lagrange_fin {k : ℕ} {v : Fin (k+1)→ℝ} (hv : Function.Injective v)
    (p : Polynomial ℝ) (hp : p.natDegree≤k) (x : ℝ) :
    p.eval x = ∑ i : Fin (k+1), p.eval (v i) * (Lagrange.basis Finset.univ v i).eval x := by
  have hdeg : p.degree < (↑(Finset.univ : Finset (Fin (k+1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Polynomial.natDegree_le_iff_degree_le.1 hp) (by exact_mod_cast Nat.lt_succ_self k)
  have he := Lagrange.eq_interpolate (hvs:=hv.injOn) (degree_f_lt:=hdeg)
  nth_rw 1 [he]
  rw [Lagrange.interpolate_apply]
  simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]

theorem eval_lagrange_basis {k : ℕ} (v : Fin (k+1)→ℝ) (i : Fin (k+1)) (x : ℝ) :
    (Lagrange.basis Finset.univ v i).eval x =
      ∏ j ∈ Finset.univ.erase i, (x-v j)/(v i-v j) := by
  simp [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor, div_eq_mul_inv, mul_comm]

theorem lagrange_cheb_sign {k : ℕ} (hk : 0<k) (i : Fin (k+1)) {x : ℝ} (hx : 1≤x) :
    (Lagrange.basis Finset.univ (chebNode k) i).eval x =
      (-1:ℝ)^i.val * |(Lagrange.basis Finset.univ (chebNode k) i).eval x| := by
  rw [eval_lagrange_basis, Finset.abs_prod]
  let a : Fin (k+1)→ℝ := fun j => (x-chebNode k j)/(chebNode k i-chebNode k j)
  have hprod : ∏ j ∈ Finset.univ.erase i, (if j < i then (-1:ℝ) else 1) = (-1:ℝ)^i.val := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const, one_pow, mul_one]
    congr 1
    rw [←Fin.card_Iio i]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h=>h.2,fun h=>⟨ne_of_lt h,h⟩⟩
  rw [←hprod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j≠i := (Finset.mem_erase.1 hj).1
  have hnum : 0≤x-chebNode k j := by
    unfold chebNode
    linarith [Real.cos_le_one ((j.val:ℝ)*Real.pi/k)]
  by_cases hji : j < i
  · rw [if_pos hji, abs_of_nonpos (div_nonpos_of_nonneg_of_nonpos hnum (sub_nonpos.2 (chebNode_anti hk hji).le))]
    ring
  · have hij : i < j := lt_of_le_of_ne (le_of_not_gt hji) (Ne.symm hne)
    rw [if_neg hji, abs_of_nonneg (div_nonneg hnum (sub_nonneg.2 (chebNode_anti hk hij).le))]
    ring

theorem lagrange_cheb_abs_sum {k : ℕ} (hk : 0<k) {x : ℝ} (hx : 1≤x) :
    ∑ i : Fin (k+1), |(Lagrange.basis Finset.univ (chebNode k) i).eval x| =
      (chebT k).eval x := by
  rw [eval_lagrange_fin (chebNode_anti hk).injective _ (chebT_natDegree hk).le x]
  apply Finset.sum_congr rfl
  intro i hi
  rw [chebNode_eval hk i]
  rw [lagrange_cheb_sign hk i hx]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_abs]
  rw [← mul_assoc, ← pow_add]
  rw [show i.val+i.val=2*i.val by omega, pow_mul]
  norm_num

def chebMassNode (k : ℕ) (i : Fin (k+1)) : Icc (0:ℝ) 1 :=
    ⟨(1+chebNode k i)/2, by
      have hl := Real.neg_one_le_cos ((i.val:ℝ)*Real.pi/k)
      have hu := Real.cos_le_one ((i.val:ℝ)*Real.pi/k)
      unfold chebNode
      exact ⟨by linarith, by linarith⟩⟩

theorem chebMassNode_anti {k : ℕ} (hk : 0<k) : StrictAnti (chebMassNode k) := by
  intro i j hij
  change (1+chebNode k j)/2 < (1+chebNode k i)/2
  linarith [chebNode_anti hk hij]

/-- Actual endpoint Remez inequality on a compact subset of a real interval.
Neither a concentration hypothesis nor a geometric comparison is assumed. -/
theorem actual_Remez_endpoint {k : ℕ} (hk : 0<k) (p : Polynomial ℝ) (hp : p.natDegree≤k)
    {A : Set ℝ} (hA : IsCompact A) {L u : ℝ} (hAL : A⊆Icc 0 L)
    (hm : 0<volume.real A) (hsmall : ∀ x∈A, |p.eval x|≤u) :
    |p.eval L|≤u*(chebT k).eval (2*L/volume.real A-1) := by
  let m := volume.real A
  have hne : A.Nonempty := by
    by_contra! h
    rw [h] at hm
    simp at hm
  have hL : 0≤L := by
    obtain ⟨a,ha⟩ := hne
    exact (hAL ha).1.trans (hAL ha).2
  have hmL : m≤L := by
    exact (measureReal_mono hAL (by simp [Real.volume_Icc])).trans_eq
      (by rw [Real.volume_real_Icc, sub_zero,max_eq_left hL])
  let X := 2*L/m-1
  have hX : 1≤X := by
    change 1≤2*L/m-1
    have h := (le_div_iff₀ hm).2 (show 2*m≤2*L by linarith)
    linarith
  let v := chebNode k
  let y : Fin (k+1)→ℝ := fun i=>compactQuantile A hA hne (chebMassNode k i)
  have hyA : ∀ i, y i∈A := fun i=>(compactQuantile_spec hA hne (chebMassNode k i)).1
  have hyL : ∀ i, 0≤y i ∧ y i≤L := fun i=>hAL (hyA i)
  have hyLower : ∀ i, m*(1+v i)/2≤y i := by
    intro i
    have hcdf := (compactQuantile_spec hA hne (chebMassNode k i)).2
    change compactCDF A (y i)=((1+v i)/2)*m at hcdf
    have hsubset : A∩Iic (y i)⊆Icc 0 (y i) := fun a ha=>⟨(hAL ha.1).1,ha.2⟩
    have hle := measureReal_mono (μ:=volume) hsubset (by simp [Real.volume_Icc])
    rw [Real.volume_real_Icc, sub_zero, max_eq_left (hyL i).1,←compactCDF, hcdf] at hle
    linarith
  have hyGap : ∀ i j, i < j → m/2*(v i-v j)≤y i-y j := by
    intro i j hij
    have ht := (chebMassNode_anti hk hij).le
    have h := compactQuantile_expands hA hne hm ht
    change m*(((1+v i)/2)-((1+v j)/2))≤y i-y j at h
    linarith
  have hyanti : StrictAnti y := by
    intro i j hij
    have hpos : 0 < m/2*(v i-v j) := mul_pos (by positivity)
      (sub_pos.mpr (chebNode_anti hk hij))
    linarith [hyGap i j hij]
  have hyAbsGap : ∀ i j, m/2*|v i-v j|≤|y i-y j| := by
    intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (chebNode_anti hk h).le),
          abs_of_nonneg (sub_nonneg.mpr (hyanti h).le)]
      exact hyGap i j h
    · simp
    · rw [abs_sub_comm (v i),abs_sub_comm (y i),
          abs_of_nonneg (sub_nonneg.mpr (chebNode_anti hk h).le),
          abs_of_nonneg (sub_nonneg.mpr (hyanti h).le)]
      exact hyGap j i h
  have hcoeff : ∀ i, |(Lagrange.basis Finset.univ y i).eval L|≤
      |(Lagrange.basis Finset.univ v i).eval X| := by
    intro i
    rw [eval_lagrange_basis, eval_lagrange_basis, Finset.abs_prod, Finset.abs_prod]
    apply Finset.prod_le_prod (fun j _=>abs_nonneg _)
    intro j hj
    have hij : i≠j := Ne.symm (Finset.mem_erase.1 hj).1
    have hvpos : 0 < |v i-v j| := abs_pos.mpr (sub_ne_zero.mpr ((chebNode_anti hk).injective.ne hij))
    have hypos : 0 < |y i-y j| := abs_pos.mpr (sub_ne_zero.mpr (hyanti.injective.ne hij))
    have hXj : 0≤X-v j := by
      have hvj := Real.cos_le_one ((j.val:ℝ)*Real.pi/k)
      change v j≤1 at hvj
      linarith
    have hn : L-y j≤m/2*(X-v j) := by
      have he : m/2*(X-v j)=L-m*(1+v j)/2 := by
        change m/2*(2*L/m-1-v j)=_
        field_simp [ne_of_gt hm]
        <;> ring
      rw [he]
      linarith [hyLower j]
    rw [abs_div,abs_div,abs_of_nonneg (sub_nonneg.mpr (hyL j).2),abs_of_nonneg hXj]
    apply (div_le_div_iff₀ hypos hvpos).2
    calc
      (L-y j)*|v i-v j|≤ (m/2*(X-v j))*|v i-v j| :=
        mul_le_mul_of_nonneg_right hn (abs_nonneg _)
      _ = (X-v j)*(m/2*|v i-v j|) := by ring
      _≤(X-v j)*|y i-y j| := mul_le_mul_of_nonneg_left (hyAbsGap i j) hXj
  have hu : 0≤u := by
    obtain ⟨a,ha⟩ := hne
    exact (abs_nonneg _).trans (hsmall a ha)
  calc
    |p.eval L|=|∑ i : Fin (k+1), p.eval (y i)*(Lagrange.basis Finset.univ y i).eval L| := by
      rw [←eval_lagrange_fin hyanti.injective p hp]
    _≤ ∑ i : Fin (k+1), |p.eval (y i)*(Lagrange.basis Finset.univ y i).eval L| :=
      Finset.abs_sum_le_sum_abs _ _
    _≤ ∑ i : Fin (k+1), u*|(Lagrange.basis Finset.univ v i).eval X| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul (hsmall _ (hyA i)) (hcoeff i) (abs_nonneg _) hu
    _=u*(chebT k).eval X := by rw [←Finset.mul_sum,lagrange_cheb_abs_sum hk hX]

/-- Remez at either endpoint of an oriented real segment. -/
theorem actual_Remez_oriented_endpoint {k : ℕ} (hk : 0<k)
    (p : Polynomial ℝ) (hp : p.natDegree≤k)
    {A : Set ℝ} (hA : IsCompact A) {a L u ε : ℝ}
    (he : ε=1 ∨ ε= -1) (hAL : A⊆(fun x : ℝ=>a+ε*x) '' Icc 0 L)
    (hm : 0<volume.real A) (hsmall : ∀ x∈A, |p.eval x|≤u) :
    |p.eval (a+ε*L)|≤u*(chebT k).eval (2*L/volume.real A-1) := by
  let f : ℝ→ℝ := fun x=>a+ε*x
  let A' : Set ℝ := f ⁻¹' A
  have he2 : ε*ε=1 := by rcases he with he|he <;> norm_num [he]
  have he0 : ε≠0 := by rcases he with he|he <;> norm_num [he]
  have hf : Function.Injective f := by
    intro x y hxy
    change a+ε*x=a+ε*y at hxy
    exact mul_left_cancel₀ he0 (by linarith)
  have hA'eq : A'=(fun z=>ε*(z-a)) '' A := by
    ext x
    constructor
    · intro hx
      refine ⟨f x,hx,?_⟩
      change ε*(a+ε*x-a)=x
      calc
        _=ε*ε*x := by ring
        _=x := by rw [he2,one_mul]
    · rintro ⟨z,hz,rfl⟩
      change a+ε*(ε*(z-a))∈A
      have heq : a+ε*(ε*(z-a))=z := by
        rw [←mul_assoc,he2,one_mul]
        ring
      rwa [heq]
  have hA' : IsCompact A' := by
    rw [hA'eq]
    exact hA.image (by fun_prop)
  have hA'L : A'⊆Icc 0 L := by
    intro x hx
    obtain ⟨y,hy,hyx⟩ := hAL hx
    rwa [show y=x from hf hyx] at hy
  have hpres : MeasurePreserving f volume volume := by
    rcases he with he|he
    · simpa [f,he] using (measurePreserving_add_left (volume:Measure ℝ) a)
    · have h := (measurePreserving_add_left (volume:Measure ℝ) a).comp
        (Measure.measurePreserving_neg (volume:Measure ℝ))
      simpa [f,he,Function.comp_def] using h
  have hm' : volume.real A'=volume.real A :=
    hpres.measureReal_preimage hA.measurableSet.nullMeasurableSet
  let q := p.comp (C a + C ε*Polynomial.X)
  have hdeg : (C a + C ε*Polynomial.X).natDegree≤1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    have h := Polynomial.natDegree_mul_le (p:=C ε) (q:=Polynomial.X)
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X,zero_add] at h ⊢
    exact max_le (by omega) h
  have hq : q.natDegree≤k := by
    exact Polynomial.natDegree_comp_le.trans (by
      simpa using mul_le_mul hp hdeg (by omega : 0≤(C a+C ε*Polynomial.X).natDegree) (by omega : 0≤k))
  have hqeval : ∀ x, q.eval x=p.eval (f x) := by
    intro x
    simp [q, f, Polynomial.eval_comp]
  have H := actual_Remez_endpoint hk q hq hA' hA'L (by rwa [hm']) (u:=u)
    (fun x hx=>by rw [hqeval];exact hsmall _ hx)
  rw [hqeval,hm'] at H
  exact H

/-- Sharp compact-set Remez inequality at every point of a closed interval. -/
theorem actual_Remez_interval {k : ℕ} (hk : 0<k)
    (p : Polynomial ℝ) (hp : p.natDegree≤k)
    {A : Set ℝ} (hA : IsCompact A) {a b x u : ℝ}
    (hAB : A⊆Icc a b) (hx : x∈Icc a b)
    (hm : 0<volume.real A) (hsmall : ∀ z∈A, |p.eval z|≤u) :
    |p.eval x|≤u*(chebT k).eval (2*(b-a)/volume.real A-1) := by
  let m := volume.real A
  have hmab : m≤b-a := (measureReal_mono hAB (by simp [Real.volume_Icc])).trans_eq
    (by rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr (hx.1.trans hx.2))])
  have hab : a<b := by linarith
  have hne : A.Nonempty := by
    by_contra! h
    rw [h] at hm
    simp at hm
  have hu : 0≤u := by
    obtain ⟨z,hz⟩ := hne
    exact (abs_nonneg _).trans (hsmall z hz)
  let Al := A∩Iic x
  let Ar := A∩Ici x
  have hAl : IsCompact Al := hA.inter_right isClosed_Iic
  have hAr : IsCompact Ar := hA.inter_right isClosed_Ici
  have hsum : volume.real Al+volume.real Ar=m := by
    have huA : Al∪Ar=A := by
      ext z
      constructor
      · rintro (h | h)
        · exact h.1
        · exact h.1
      · intro h
        rcases le_total z x with h'|h'
        · exact Or.inl ⟨h,h'⟩
        · exact Or.inr ⟨h,h'⟩
    have hi : Al∩Ar⊆{x} := by
      intro z hz
      exact mem_singleton_iff.mpr (le_antisymm hz.1.2 hz.2.2)
    have hzero : volume.real (Al∩Ar)=0 := by
      apply le_antisymm _ measureReal_nonneg
      simpa [measureReal_def] using (measureReal_mono (μ:=volume) hi (by simp))
    have he := measureReal_union_add_inter (μ:=volume) (s:=Al) hAr.measurableSet
      (ne_of_lt hAl.measure_lt_top) (ne_of_lt hAr.measure_lt_top)
    simpa [huA,hzero,m,eq_comm] using he
  have hAl_seg : Al⊆(fun z : ℝ=>a+(1:ℝ)*z) '' Icc 0 (x-a) := by
    intro z hz
    exact ⟨z-a,⟨sub_nonneg.mpr (hAB hz.1).1, by linarith [show z≤x from hz.2]⟩,by ring⟩
  have hAr_seg : Ar⊆(fun z : ℝ=>b+(-1:ℝ)*z) '' Icc 0 (b-x) := by
    intro z hz
    exact ⟨b-z,⟨sub_nonneg.mpr (hAB hz.1).2, by linarith [show x≤z from hz.2]⟩,by ring⟩
  have hleft : 0<volume.real Al → (x-a)*m≤volume.real Al*(b-a) →
      |p.eval x|≤u*(chebT k).eval (2*(b-a)/m-1) := by
    intro hl hratio
    have H := actual_Remez_oriented_endpoint hk p hp hAl (Or.inl rfl) hAl_seg hl
      (fun z hz=>hsmall z hz.1)
    rw [show a+1*(x-a)=x by ring] at H
    have hml : volume.real Al≤x-a := by
      refine (measureReal_mono (μ:=volume) (s₂:=Icc a x)
        (show Al⊆Icc a x from fun z hz=>⟨(hAB hz.1).1,hz.2⟩) (by simp [Real.volume_Icc])).trans_eq ?_
      rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hx.1)]
    have harg : 1≤2*(x-a)/volume.real Al-1 := by
      have := (le_div_iff₀ hl).2 (show 2*volume.real Al≤2*(x-a) by linarith)
      linarith
    have harg' : 2*(x-a)/volume.real Al-1 ≤ 2*(b-a)/m-1 := by
      have h : 2*(x-a)/volume.real Al≤2*(b-a)/m := (div_le_div_iff₀ hl hm).2 (by nlinarith)
      linarith
    have hmono := (chebT_strictMonoOn hk).monotoneOn (show 2*(x-a)/volume.real Al-1∈Set.Ici (1:ℝ) from harg)
      (show 2*(b-a)/m-1∈Set.Ici (1:ℝ) from harg.trans harg') harg'
    exact H.trans (mul_le_mul_of_nonneg_left hmono hu)
  have hright : 0<volume.real Ar → (b-x)*m≤volume.real Ar*(b-a) →
      |p.eval x|≤u*(chebT k).eval (2*(b-a)/m-1) := by
    intro hr hratio
    have H := actual_Remez_oriented_endpoint hk p hp hAr (Or.inr rfl) hAr_seg hr
      (fun z hz=>hsmall z hz.1)
    rw [show b+(-1)*(b-x)=x by ring] at H
    have hmr : volume.real Ar≤b-x := by
      refine (measureReal_mono (μ:=volume) (s₂:=Icc x b)
        (show Ar⊆Icc x b from fun z hz=>⟨hz.2,(hAB hz.1).2⟩) (by simp [Real.volume_Icc])).trans_eq ?_
      rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hx.2)]
    have harg : 1≤2*(b-x)/volume.real Ar-1 := by
      have := (le_div_iff₀ hr).2 (show 2*volume.real Ar≤2*(b-x) by linarith)
      linarith
    have harg' : 2*(b-x)/volume.real Ar-1 ≤ 2*(b-a)/m-1 := by
      have h : 2*(b-x)/volume.real Ar≤2*(b-a)/m := (div_le_div_iff₀ hr hm).2 (by nlinarith)
      linarith
    have hmono := (chebT_strictMonoOn hk).monotoneOn (show 2*(b-x)/volume.real Ar-1∈Set.Ici (1:ℝ) from harg)
      (show 2*(b-a)/m-1∈Set.Ici (1:ℝ) from harg.trans harg') harg'
    exact H.trans (mul_le_mul_of_nonneg_left hmono hu)
  by_cases hl : 0<volume.real Al
  · by_cases hratio : (x-a)*m≤volume.real Al*(b-a)
    · exact hleft hl hratio
    · apply hright
      · have hp' : 0≤volume.real Ar := measureReal_nonneg
        by_contra h
        have he : volume.real Ar=0 := le_antisymm (le_of_not_gt h) hp'
        rw [he,add_zero] at hsum
        have hh := mul_le_mul_of_nonneg_right (show x-a≤b-a by linarith [hx.2])
          (show 0≤m from hm.le)
        rw [hsum] at hratio
        exact hratio (by simpa [mul_comm] using hh)
      · have hprod : (volume.real Al+volume.real Ar)*(b-a)=m*(b-a) := by rw [hsum]
        nlinarith [hprod,lt_of_not_ge hratio]
  · have hz : volume.real Al=0 := le_antisymm (le_of_not_gt hl) measureReal_nonneg
    rw [hz,zero_add] at hsum
    apply hright (by rwa [hsum])
    rw [hsum]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.1] : b-x≤b-a) hm.le |>
      fun h=> by simpa [mul_comm] using h

def vpLine {n : ℕ} (a b : RealCoords n) (t : ℝ) : RealCoords n :=
    fun i=>a i+t*b i

def vpScalarLine {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial n E) (a b : RealCoords n) (φ : E→L[ℝ]ℝ) : Polynomial ℝ :=
    ∑ m ∈ P.support, C (φ (P m)) * ∏ i : Fin n, (C (a i)+C (b i)*Polynomial.X) ^ m i

theorem vpScalarLine_eval {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : VectorPolynomial n E) (a b : RealCoords n) (φ : E→L[ℝ]ℝ) (x : ℝ) :
    (vpScalarLine P a b φ).eval x=φ (vpEval P (vpLine a b x)) := by
  unfold vpScalarLine vpEval
  rw [map_sum]
  simp only [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_prod,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,
    map_smul,smul_eq_mul,vpLine]
  apply Finset.sum_congr rfl
  intro m hm
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  rw [mul_comm (b i)]

theorem vpScalarLine_degree {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : VectorPolynomial n E} (hP : vpDegreeLE P k) (a b : RealCoords n) (φ : E→L[ℝ]ℝ) :
    (vpScalarLine P a b φ).natDegree≤k := by
  unfold vpScalarLine
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  refine Polynomial.natDegree_mul_le.trans ?_
  simp only [Polynomial.natDegree_C,zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum ?_).trans (hP m hm))
  intro i hi
  refine Polynomial.natDegree_pow_le.trans ?_
  have hdegree : (C (a i)+C (b i)*Polynomial.X).natDegree≤1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    have h := Polynomial.natDegree_mul_le (p:=C (b i)) (q:=Polynomial.X)
    simp only [Polynomial.natDegree_C,Polynomial.natDegree_X,zero_add] at h ⊢
    exact max_le (by omega) h
  simpa using Nat.mul_le_mul_left (m i) hdegree

/-- Exact line Remez inequality for true multivariate real Banach-valued
polynomials. Norming Hahn--Banach functional is selected only at the receiver
point; there are no complex-scalar or finite-rank restrictions on the target. -/
theorem actual_Remez_vector_line {n k : ℕ} (hk : 0<k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : VectorPolynomial n E} (hP : vpDegreeLE P k) (a b : RealCoords n)
    {A : Set ℝ} (hA : IsCompact A) {l r x u : ℝ}
    (hAB : A⊆Icc l r) (hx : x∈Icc l r)
    (hm : 0<volume.real A) (hsmall : ∀ z∈A, vpSize P (vpLine a b z)≤u) :
    vpSize P (vpLine a b x)≤u*(chebT k).eval (2*(r-l)/volume.real A-1) := by
  obtain ⟨φ,hφ,hφeq⟩ := exists_dual_vector'' ℝ (vpEval P (vpLine a b x))
  let q := vpScalarLine P a b φ
  have hqt : ∀ z∈A, |q.eval z|≤u := by
    intro z hz
    rw [vpScalarLine_eval,←Real.norm_eq_abs]
    exact (φ.le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hφ).trans (hsmall z hz))
  have H := actual_Remez_interval hk q (vpScalarLine_degree hP a b φ) hA hAB hx hm hqt
  rw [vpScalarLine_eval,hφeq] at H
  simpa [vpSize,abs_of_nonneg (norm_nonneg (vpEval P (vpLine a b x)))] using H

set_option maxHeartbeats 1000000 in
/-- Actual geometric inclusion used before the log-concave localization step:
an interval with at least 1/t of its length in a genuine polynomial sublevel
set can contain no point beyond the exact Chebyshev comparison. -/
theorem actual_Remez_vector_sublevel_line {n k : ℕ} (hk : 0<k)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : VectorPolynomial n E} (hP : vpDegreeLE P k) (a b : RealCoords n)
    {l r x u t : ℝ} (hlr : l<r) (ht : 1≤t) (hu : 0≤u) (hx : x∈Icc l r)
    (hfrac : (r-l)/t≤volume.real (Icc l r∩{z | vpSize P (vpLine a b z)≤u})) :
    vpSize P (vpLine a b x)≤u*(chebT k).eval (2*t-1) := by
  let A := Icc l r∩{z | vpSize P (vpLine a b z)≤u}
  have hf : Continuous (vpLine a b) := by
    unfold vpLine
    exact continuous_pi (fun i=>by fun_prop)
  have hsize : Continuous (fun z=>vpSize P (vpLine a b z)) :=
    (vpEval_continuous P).norm.comp hf
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_le hsize continuous_const)
  have hm : 0<volume.real A := (div_pos (sub_pos.mpr hlr) (by linarith)).trans_le hfrac
  have H := actual_Remez_vector_line hk hP a b hA inter_subset_left hx hm
    (show ∀ z ∈ A, vpSize P (vpLine a b z)≤u from fun z hz=>hz.2)
  have hml : volume.real A≤r-l := (measureReal_mono (μ:=volume)
    (show A⊆Icc l r from inter_subset_left) (by simp [Real.volume_Icc])).trans_eq
      (by rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hlr.le)])
  have harg : 1≤2*(r-l)/volume.real A-1 := by
    have h := (le_div_iff₀ hm).2 (show 2*volume.real A≤2*(r-l) by linarith)
    linarith
  have harg' : 2*(r-l)/volume.real A-1≤2*t-1 := by
    have h := (div_le_iff₀ (show 0<t by linarith)).1 hfrac
    have h' := (div_le_iff₀ hm).2 (show 2*(r-l)≤2*t*volume.real A by nlinarith)
    linarith
  have hmono := (chebT_strictMonoOn hk).monotoneOn
    (show 2*(r-l)/volume.real A-1∈Set.Ici (1:ℝ) from harg)
    (Set.mem_Ici.mpr (show 1≤2*t-1 by linarith)) harg'
  exact H.trans (mul_le_mul_of_nonneg_left hmono hu)

end
end R193.Actual
