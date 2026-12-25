import R163.ActualGoodRootCrossings
import R163.ActualBadLevelGate
import R163.ActualCommonPerturbation

namespace R163.Actual
open Set Polynomial MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem actual_map_real_eval {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n) :
    MvPolynomial.eval (realEmbed x) (MvPolynomial.map Complex.ofRealHom P)=Complex.ofReal (MvPolynomial.eval x P) := by
  rw [MvPolynomial.eval_map]
  have h:=MvPolynomial.eval₂_comp_left Complex.ofRealHom (RingHom.id ℝ) x P
  change Complex.ofReal (MvPolynomial.eval x P)=MvPolynomial.eval₂ (Complex.ofRealHom.comp (RingHom.id ℝ)) (realEmbed x) P at h
  simpa only [RingHom.comp_id] using h.symm

theorem actual_lineParam_complex {n:ℕ} (c:RealCoords (n+1)) (z:RealCoords n) (t:ℝ):
    Fin.cons ((c 0:ℂ)*(t:ℂ)) (fun i=>(realEmbed z) i+(c i.succ:ℂ)*(t:ℂ))=
      realEmbed (realLineParam c z t) := by
  funext i
  cases i using Fin.cases <;> simp [realEmbed,realLineParam]

theorem line_cut_eval {n:ℕ} (c:RealCoords (n+1)) (q:MvPolynomial (Fin (n+1)) ℝ)
    (z:RealCoords n) (t:ℝ) (v:RealCoords (n+1)) :
    (((linearElimHom c (translatePoly (realEmbed v) (MvPolynomial.map Complex.ofRealHom q))).map
      (MvPolynomial.eval (realEmbed z))).eval (t:ℂ))=
      Complex.ofReal (MvPolynomial.eval (realLineParam c z t-v) q) := by
  rw [linearElim_eval_specialized,actual_lineParam_complex,translatePoly_eval,←realEmbed_sub,actual_map_real_eval]

theorem line_polynomial_eval_complex {n:ℕ} (c:RealCoords (n+1)) (P:MvPolynomial (Fin (n+1)) ℝ) (z:RealCoords n) (t:ℝ):
    ((linearElimHom c (MvPolynomial.map Complex.ofRealHom P)).map (MvPolynomial.eval (realEmbed z))).eval (t:ℂ)=
      Complex.ofReal (MvPolynomial.eval (realLineParam c z t) P) := by
  rw [linearElim_eval_specialized,actual_lineParam_complex,actual_map_real_eval]

/-- The whole finite list of true label pairs on the original, possibly
singular hypersurface fits in a single simultaneous, regular-level
root receiver. -/
theorem actual_hypersurface_crossing_finite {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1≤D) (hq:q.totalDegree≤D)
    (T:Finset (Set (RealCoords (n+1))×Set (RealCoords (n+1))))
    (hT:∀ ℓ∈T,ℓ∈projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v) :
    T.card≤(2*F.totalDegree)*(33*F.totalDegree^2*D)^n := by
  classical
  by_cases hTN:T.Nonempty
  · let U:=polynomialComplement q
    have hchoose:∀ ℓ:T,∃ x:RealCoords (n+1),MvPolynomial.eval x F=0 ∧ x∈U ∧ x-v∈U ∧ realCellPair U v x=ℓ.val:=by
      intro ℓ
      obtain ⟨x,⟨⟨h1,h2⟩,h3⟩,he⟩:=hT ℓ.val ℓ.2
      exact ⟨x,h1,h2,h3,he⟩
    choose x hxF hxU hxv hxℓ using hchoose
    have hE:0<F.totalDegree:=by
      by_contra! hn
      have h0:F.totalDegree=0:=by omega
      have he:=MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have HH:=hxF ⟨hTN.choose,hTN.choose_spec⟩
      rw [he,MvPolynomial.eval_C] at HH
      exact hF (by rw [he,HH,map_zero])
    let P:=F^2
    have hP:P≠0:=pow_ne_zero _ hF
    let d:=P.totalDegree
    have hdE:d=2*F.totalDegree:=by
      unfold d P
      rw [pow_two,totalDegree_mul_of_isDomain hF hF]
      ring
    have hd:0<d:=by omega
    let Pc:=MvPolynomial.map Complex.ofRealHom P
    have hPc:Pc≠0:=fun h=>hP (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa [Pc] using h))
    have hPcdeg:Pc.totalDegree=d:=by
      unfold Pc d MvPolynomial.totalDegree
      rw [MvPolynomial.support_map_of_injective _ Complex.ofReal_injective]
    obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hPc
    let a:=MvPolynomial.eval (realEmbed c) (homogeneousComponent Pc.totalDegree Pc)
    have ha:a≠0:=htop
    let A:=linearElimHom c Pc
    let B:=linearElimHom c (MvPolynomial.map Complex.ofRealHom q)
    let C:=linearElimHom c (translatePoly (realEmbed v) (MvPolynomial.map Complex.ofRealHom q))
    have hatop:=linearElim_top hc htop
    have hAd:A.natDegree=d:=hatop.1.trans hPcdeg
    have hAa:A.leadingCoeff=MvPolynomial.C a:=hatop.2
    have hAw:WeightedDegreeLE A d:=by rw [←hPcdeg];exact linearElim_weighted_degree _ _
    have hqd:(MvPolynomial.map Complex.ofRealHom q).totalDegree≤D:=(Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans hq
    have hBw:WeightedDegreeLE B D:=weightedDegree_mono (linearElim_weighted_degree _ _) hqd
    have hCw:WeightedDegreeLE C D:=weightedDegree_mono (linearElim_weighted_degree _ _) ((translatePoly_degree _ _).trans hqd)
    let z:T→RealCoords n:=fun ℓ=>realLineBase c (x ℓ)
    let t0:T→ℝ:=fun ℓ=>x ℓ 0/c 0
    have hrec:∀ ℓ,realLineParam c (z ℓ) (t0 ℓ)=x ℓ:=fun ℓ=>realLineParam_reconstruct c (hc 0) _
    let A0:=fun ℓ:T=>A.map (MvPolynomial.eval (realEmbed (z ℓ)))
    let B0:=fun ℓ:T=>B.map (MvPolynomial.eval (realEmbed (z ℓ)))
    let C0:=fun ℓ:T=>C.map (MvPolynomial.eval (realEmbed (z ℓ)))
    have hA0:∀ ℓ,(A0 ℓ).natDegree=d:=by
      intro ℓ
      rw [show A0 ℓ=A.map (MvPolynomial.eval (realEmbed (z ℓ))) from rfl,
        Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (by rw [hAa,MvPolynomial.eval_C];exact ha),hAd]
    have hB0:∀ ℓ,B0 ℓ≠0:=by
      intro ℓ he
      have hh:=line_polynomial_eval_complex c q (z ℓ) (t0 ℓ)
      change (B0 ℓ).eval (t0 ℓ:ℂ)=_ at hh
      rw [he,Polynomial.eval_zero,hrec] at hh
      exact (hxU ℓ) (Complex.ofReal_eq_zero.mp hh.symm)
    have hC0:∀ ℓ,C0 ℓ≠0:=by
      intro ℓ he
      have hh:=line_cut_eval c q (z ℓ) (t0 ℓ) v
      change (C0 ℓ).eval (t0 ℓ:ℂ)=_ at hh
      rw [he,Polynomial.eval_zero,hrec] at hh
      exact (hxv ℓ) (Complex.ofReal_eq_zero.mp hh.symm)
    let bad:=fun ℓ:T=>badLevels (A0 ℓ) (B0 ℓ) (C0 ℓ)
    have hbad:∀ ℓ,(bad ℓ).Finite:=fun ℓ=>badLevels_finite _ _ _ (by rw [hA0];exact hd) (hB0 ℓ) (hC0 ℓ)
    let f:=fun ℓ:T=>fun t:ℝ=>MvPolynomial.eval (realLineParam c (z ℓ) t) P
    let L:=fun ℓ:T=>fun t:ℝ=>realCellPair U v (realLineParam c (z ℓ) t)
    haveI : Nonempty T:=⟨⟨hTN.choose,hTN.choose_spec⟩⟩
    have hcont:∀ ℓ,Continuous (fun t:ℝ=>realLineParam c (z ℓ) t):=fun ℓ=>(realLineParam_continuous c).comp (continuous_const.prodMk continuous_id)
    have hf:∀ ℓ,Continuous (f ℓ):=fun ℓ=>(MvPolynomial.continuous_eval P).comp (hcont ℓ)
    have hf0:∀ ℓ,f ℓ (t0 ℓ)=0:=by intro ℓ; change MvPolynomial.eval (realLineParam c (z ℓ) (t0 ℓ)) (F^2)=0;rw [hrec,map_pow,hxF,zero_pow (by decide)]
    have hfn:∀ ℓ t,0≤f ℓ t:=by intro ℓ t;change 0≤MvPolynomial.eval _ (F^2);rw [map_pow];exact sq_nonneg _
    have hff:∀ ℓ,({t:ℝ|f ℓ t=0}:Set ℝ).Finite:=by
      intro ℓ
      let p:=realLinePoly c (z ℓ) P
      have hp:p≠0:=by
        intro he
        have hh:=realLinePoly_map c (z ℓ) P
        change p.map Complex.ofRealHom=A0 ℓ at hh
        rw [he,Polynomial.map_zero] at hh
        have H:=hA0 ℓ
        rw [←hh,Polynomial.natDegree_zero] at H
        omega
      have he : {t:ℝ|f ℓ t=0}={t:ℝ|p.eval t=0}:=by ext t;change f ℓ t=0↔p.eval t=0;rw [realLinePoly_eval]
      rw [he]
      exact (real_polynomial_roots_finite_bound p hp).1
    have hL:∀ ℓ,∀ᶠ t in 𝓝 (t0 ℓ),L ℓ t=L ℓ (t0 ℓ):=by
      intro ℓ
      have H:=realCellPair_locally_constant_at U (polynomialComplement_open q) v (x ℓ) (hxU ℓ) (hxv ℓ)
      have hc':Tendsto (fun t:ℝ=>realLineParam c (z ℓ) t) (𝓝 (t0 ℓ)) (𝓝 (x ℓ)):=by
        have hh:ContinuousAt (fun t:ℝ=>realLineParam c (z ℓ) t) (t0 ℓ):=(hcont ℓ).continuousAt
        change Tendsto _ _ (𝓝 (realLineParam c (z ℓ) (t0 ℓ))) at hh
        rw [hrec] at hh;exact hh
      have H':=hc'.eventually H
      simpa only [L,hrec] using H'
    obtain ⟨ε,hε,hperturb⟩:=finite_common_positive_perturbation f L t0 bad hbad hf hf0 hfn hff hL
    let a1:=Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ)))
    have ha1:=monic_normalized_sub ha hd hAd hAa ε
    have ha1w:WeightedDegreeLE a1 d:=weightedDegree_scale (weightedDegree_sub_C hAw (ε:ℂ)) _
    obtain ⟨R,hR,hgate⟩:=resultant_gate ha1.1 ha1.2 hd ha1w hBw hCw
    let p:=fun w:RealCoords n=>realLinePoly c w P-Polynomial.C ε
    obtain ⟨aR,haR,hp0⟩:=realLinePoly_exact_degree c P hc htop
    have hpdeg:∀ w,(p w).natDegree=d:=by
      intro w
      change (realLinePoly c w P-Polynomial.C ε).natDegree=d
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [Polynomial.natDegree_C,(hp0 w).1];exact hd),(hp0 w).1]
    have hplead:∀ w,(p w).leadingCoeff=aR:=by
      intro w
      have hlt:(Polynomial.C ε:Polynomial ℝ).degree<(realLinePoly c w P).degree:=by
        apply lt_of_le_of_lt Polynomial.degree_le_natDegree
        rw [Polynomial.natDegree_C,Polynomial.degree_eq_natDegree (by intro he;exact haR (by rw [←(hp0 w).2,he,Polynomial.leadingCoeff_zero]))]
        exact_mod_cast hd.trans_eq (hp0 w).1.symm
      exact (Polynomial.leadingCoeff_sub_of_degree_lt hlt).trans (hp0 w).2
    have hpcoeff:∀ i,Continuous (fun w=>(p w).coeff i):=by
      intro i
      simpa only [p,Polynomial.coeff_sub] using (realLinePoly_coeff_continuous c P i).sub (continuous_const (y:=(Polynomial.C ε).coeff i))
    have hpcont:Continuous (fun w:RealCoords n×ℝ=>(p w.1).eval w.2):=by
      have hh:Continuous (fun w:RealCoords n×ℝ=>MvPolynomial.eval (realLineParam c w.1 w.2) P - ε):=
        ((MvPolynomial.continuous_eval P).comp (realLineParam_continuous c)).sub continuous_const
      exact hh.congr (fun w=>by simp [p,realLinePoly_eval])
    have hpspec:∀ w:RealCoords n,a1.map (MvPolynomial.eval (realEmbed w))=
      Polynomial.C a⁻¹*(p w).map Complex.ofRealHom := by
      intro w
      rw [show a1=Polynomial.C (MvPolynomial.C a⁻¹)*(A-Polynomial.C (MvPolynomial.C (ε:ℂ))) from rfl,normalized_eval_specialized]
      simp only [p,Polynomial.map_sub,Polynomial.map_C,realLinePoly_map]
      rfl
    have hgood:∀ w∈polynomialComplement R,∀ t,(p w).eval t=0→
      (p w).derivative.eval t≠0 ∧ realLineParam c w t∈U ∧ realLineParam c w t-v∈U := by
      intro w hw t ht
      have hroot:((a1.map (MvPolynomial.eval (realEmbed w))).eval (t:ℂ))=0:=by
        rw [hpspec,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,show (t:ℂ)=Complex.ofRealHom t by rfl,Polynomial.eval₂_at_apply,ht,map_zero,mul_zero]
      have HH:=(hgate w).mp hw (t:ℂ) hroot
      refine ⟨?_,?_,?_⟩
      · intro H
        apply HH.1
        rw [←Polynomial.derivative_map,hpspec,Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add,Polynomial.derivative_map,
          Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_map,show (t:ℂ)=Complex.ofRealHom t by rfl,Polynomial.eval₂_at_apply,H,map_zero,mul_zero]
      · intro H
        exact HH.2.1 ((line_polynomial_eval_complex c q w t).trans (by rw [H,Complex.ofReal_zero]))
      · intro H
        exact HH.2.2 ((line_cut_eval c q w t v).trans (by rw [H,Complex.ofReal_zero]))
    obtain ⟨hfinS,hcardS⟩:=good_base_root_label_bound c q v R p d aR haR hpdeg hplead hpcoeff hpcont hgood
    let S:={ℓ|∃ w∈polynomialComplement R,∃ t,(p w).eval t=0 ∧ ℓ=realCellPair U v (realLineParam c w t)}
    have hsub:(T:Set (Set (RealCoords (n+1))×Set (RealCoords (n+1))))⊆S := by
      intro ℓ hℓ
      let ℓ':T:=⟨ℓ,hℓ⟩
      obtain ⟨hbad',t,ht,hLt⟩:=hperturb ℓ'
      have hgate' : MvPolynomial.eval (z ℓ') R≠0 := by
        apply (hgate _).mpr
        have H:=outside_badLevels (A0 ℓ') (B0 ℓ') (C0 ℓ') hbad' ha
        rw [normalized_eval_specialized,←Polynomial.derivative_map,normalized_eval_specialized]
        exact H
      refine ⟨z ℓ',hgate',t,?_,?_⟩
      · change (realLinePoly c (z ℓ') P-Polynomial.C ε).eval t=0
        rw [Polynomial.eval_sub,realLinePoly_eval,Polynomial.eval_C]
        exact sub_eq_zero.mpr ht
      · change ℓ=L ℓ' t
        rw [hLt]
        change ℓ=realCellPair U v (realLineParam c (z ℓ') (t0 ℓ'))
        rw [hrec,hxℓ]
    have hcard := (Set.ncard_le_ncard hsub hfinS).trans hcardS
    rw [Set.ncard_coe_Finset] at hcard
    apply hcard.trans
    rw [hdE]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hE1:1≤F.totalDegree:=by omega
    let E:=F.totalDegree
    have h1:E≤E^2:=by nlinarith
    have h2:E^2≤E^2*D:=by simpa using Nat.mul_le_mul_left (E^2) hD
    have h3:E*D≤E^2*D:=Nat.mul_le_mul_right D h1
    have h4:1≤E^2*D:=by exact le_trans (show 1≤E by exact hE1) (h1.trans h2)
    have h5: R.totalDegree≤2*(2*E*(2*E-1)+2*(2*E)*D):=by simpa only [hdE] using hR
    nlinarith [Nat.sub_le (2*E) 1, Nat.mul_le_mul_left (2*E) (Nat.sub_le (2*E) 1)]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hTN,Finset.card_empty]
    exact Nat.zero_le _

theorem actual_hypersurface_crossing_bound {n:ℕ} (F q:MvPolynomial (Fin (n+1)) ℝ)
    (hF:F≠0) (v:RealCoords (n+1)) (D:ℕ) (hD:1≤D) (hq:q.totalDegree≤D) :
    let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
    S.Finite ∧ S.ncard≤(2*F.totalDegree)*(33*F.totalDegree^2*D)^n := by
  classical
  let S:=projectedCrossLabels {x|MvPolynomial.eval x F=0} (polynomialComplement q) v
  let M:=(2*F.totalDegree)*(33*F.totalDegree^2*D)^n
  have hfin:S.Finite:=by
    by_contra hn
    have hn':S.Infinite:=hn
    obtain ⟨T,hT,hTf,hcard⟩:=Set.Infinite.exists_subset_ncard_eq hn' (M+1)
    have hh:=actual_hypersurface_crossing_finite F q hF v D hD hq hTf.toFinset (fun x hx=>hT (hTf.mem_toFinset.mp hx))
    rw [←Set.ncard_eq_toFinset_card _ hTf,hcard] at hh
    change M+1≤M at hh
    omega
  exact ⟨hfin,by rw [Set.ncard_eq_toFinset_card _ hfin]; exact actual_hypersurface_crossing_finite F q hF v D hD hq hfin.toFinset (fun x hx=> hfin.mem_toFinset.mp hx)⟩

end
end R163.Actual
