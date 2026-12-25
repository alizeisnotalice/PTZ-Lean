import R163.ActualHypersurfaceSharpDegree
import R163.ActualAffinePlaneSections

/-! Sylvester determinant product-degree bound even when the actual
degrees in the eliminated variable are strictly smaller than the total
multivariate degrees. No artificial padded leading rows are used.
This is the exact degree budget useful in the general affine projection
Bézout bridge. -/
namespace R163.Actual
open Set MvPolynomial Polynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 300000

def unequalColumnBudget (a b d e:ℕ) (j:Fin (e+d)):ℕ :=
  Fin.addCases (fun i:Fin e=>a+i.val) (fun i:Fin d=>b+i.val) j

theorem unequalColumnBudget_sum (a b d e:ℕ) (hd:d≤a) (he:e≤b):
    ∑ j:Fin (e+d),unequalColumnBudget a b d e j=
      ((a-d)*e+(b-e)*d+d*e)+∑ j:Fin (e+d),j.val := by
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [unequalColumnBudget,Fin.addCases_left,Fin.addCases_right]
  change (Finset.univ.sum (fun i:Fin e=>a+i.val))+(Finset.univ.sum (fun i:Fin d=>b+i.val))=
    ((a-d)*e+(b-e)*d+d*e)+((Finset.univ.sum (fun i:Fin e=>i.val))+(Finset.univ.sum (fun i:Fin d=>e+i.val)))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have ha:a=(a-d)+d:=by omega
  have hb:b=(b-e)+e:=by omega
  conv_lhs => rw [ha,hb]
  simp only [Nat.cast_id]
  ring

theorem sylvesterColumn_unequal_weightedDegree {n a b d e:ℕ}
    {f g:Polynomial (CoordRing n)} (hf:WeightedDegreeLE f a) (hg:WeightedDegreeLE g b)
    (j:Fin (e+d)):
    WeightedDegreeLE (sylvesterColumn f g j) (unequalColumnBudget a b d e j) := by
  cases j using Fin.addCases
  · rename_i j
    rw [sylvesterColumn,unequalColumnBudget,Fin.addCases_left,Fin.addCases_left]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hf (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)
  · rename_i j
    rw [sylvesterColumn,unequalColumnBudget,Fin.addCases_right,Fin.addCases_right]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hg (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)

theorem sylvester_weighted_degree_actual_sizes {n a b d e:ℕ}
    {f g:Polynomial (CoordRing n)} (hf:WeightedDegreeLE f a) (hg:WeightedDegreeLE g b)
    (hd:d≤a) (he:e≤b) :
    (sylvester d e f g).totalDegree≤a*b := by
  unfold sylvester
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ hσ
  apply (totalDegree_smul_le _ _).trans
  by_cases hz:(∏ i:Fin (e+d),sylvesterMatrix d e f g (σ i) i)=0
  · simp [hz]
  · apply (totalDegree_finset_prod _ _).trans
    have H : ∀ i:Fin (e+d),(sylvesterMatrix d e f g (σ i) i).totalDegree+(σ i).val≤unequalColumnBudget a b d e i := by
      intro i
      exact (sylvesterColumn_unequal_weightedDegree hf hg i) (σ i).val
        ((Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i))
    have hb:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>H i)
    rw [Finset.sum_add_distrib,unequalColumnBudget_sum a b d e hd he] at hb
    rw [Equiv.sum_comp σ Fin.val] at hb
    have hcut:(∑ i:Fin (e+d),(sylvesterMatrix d e f g (σ i) i).totalDegree)≤(a-d)*e+(b-e)*d+d*e:=by omega
    apply hcut.trans
    have ha:a=(a-d)+d:=by omega
    have hb':b=(b-e)+e:=by omega
    calc
      _≤(a-d)*(b-e)+((a-d)*e+(b-e)*d+d*e):=Nat.le_add_left _ _
      _=a*b:=by
        calc
          _=((a-d)+d)*((b-e)+e):=by ring
          _=a*b:=by rw [←ha,←hb']

theorem actual_multivariate_resultant_degree {n:ℕ} (p q:CoordRing (n+1)):
    let f:=MvPolynomial.finSuccEquiv ℂ n p
    let g:=MvPolynomial.finSuccEquiv ℂ n q
    (sylvester f.natDegree g.natDegree f g).totalDegree≤p.totalDegree*q.totalDegree:=by
  dsimp only
  exact sylvester_weighted_degree_actual_sizes (weightedDegree_finSucc p) (weightedDegree_finSucc q)
    (weightedDegree_natDegree (weightedDegree_finSucc p)) (weightedDegree_natDegree (weightedDegree_finSucc q))
/-- Nonzero Sylvester determinant over an arbitrary field, by actual
linear dependence of its coefficients and the coprime syzygy. -/
theorem sylvester_ne_zero_of_isCoprime {K:Type*} [Field K] {d D:ℕ}
    (f g:Polynomial K) (hd:0<d) (hf:f.natDegree=d) (hg:g.natDegree≤D)
    (hcop:IsCoprime f g):sylvester d D f g≠0 := by
  intro h
  have hf0:f≠0:=by intro hz;simp [hz] at hf;omega
  obtain ⟨z,hz,hM⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w:=coeffBlock (fun i:Fin D=>z (Fin.castAdd d i))
  let v:=coeffBlock (fun i:Fin d=>z (Fin.natAdd D i))
  have hp : f*w+g*v=∑ j:Fin (D+d),Polynomial.C (z j)*sylvesterColumn f g j := by
    rw [Fin.sum_univ_add]
    unfold w v coeffBlock
    simp only [sylvesterColumn,Fin.addCases_left,Fin.addCases_right,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hdeg : (f*w+g*v).natDegree<D+d := by
    rw [hp]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n:=D+d-1) ?_).trans_lt (by omega)
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (sylvesterColumn_degree f g hf.le hg j))
  have hsum0 : f*w+g*v=0 := by
    ext i
    by_cases hi:i<D+d
    · have he:=congrFun hM (⟨i,hi⟩:Fin (D+d))
      rw [hp,Polynomial.finset_sum_coeff]
      change ∑ j:Fin (D+d),(Polynomial.C (z j)*sylvesterColumn f g j).coeff i=0
      simp only [Polynomial.coeff_C_mul]
      change (∑ j:Fin (D+d),(sylvesterColumn f g j).coeff i*z j)=0 at he
      simpa only [mul_comm] using he
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hi)),Polynomial.coeff_zero]
  have hdvd:f∣v := hcop.dvd_of_dvd_mul_left (show f∣g*v by
    refine ⟨-w,?_⟩
    rw [mul_neg,eq_neg_iff_add_eq_zero,add_comm]
    exact hsum0)
  have hv0:v=0 := by
    by_cases hzero:v=0
    · exact hzero
    · exfalso
      have hh:=natDegree_le_of_dvd hdvd hzero
      have hdv : v.degree<d := coeffBlock_degree (fun i:Fin d=>z (Fin.natAdd D i))
      rw [degree_eq_natDegree hzero] at hdv
      rw [hf] at hh
      exact not_lt_of_ge hh (WithBot.coe_lt_coe.mp hdv)
  have hw0:w=0 := (mul_eq_zero.mp (by simpa [hv0] using hsum0)).resolve_left hf0
  apply hz
  funext j
  cases j using Fin.addCases
  · exact (coeffBlock_coeff (fun i:Fin D=>z (Fin.castAdd d i)) _).symm.trans (by rw [show coeffBlock _=w from rfl,hw0,Polynomial.coeff_zero]; rfl)
  · exact (coeffBlock_coeff (fun i:Fin d=>z (Fin.natAdd D i)) _).symm.trans (by rw [show coeffBlock _=v from rfl,hv0,Polynomial.coeff_zero]; rfl)

theorem actual_prime_resultant_ne_zero {n:ℕ} {p q:CoordRing (n+1)}
    (hp:Prime p) (hq:Prime q) (hn:¬p∣q)
    (hfpos:0<(MvPolynomial.finSuccEquiv ℂ n p).natDegree)
    (hgpos:0<(MvPolynomial.finSuccEquiv ℂ n q).natDegree):
    let f:=MvPolynomial.finSuccEquiv ℂ n p
    let g:=MvPolynomial.finSuccEquiv ℂ n q
    sylvester f.natDegree g.natDegree f g≠0 := by
  classical
  dsimp only
  let e:=MvPolynomial.finSuccEquiv ℂ n
  let f:=e p
  let g:=e q
  change sylvester f.natDegree g.natDegree f g≠0
  have hfirr:Irreducible f:=(MulEquiv.irreducible_iff e).mpr hp.irreducible
  have hgirr:Irreducible g:=(MulEquiv.irreducible_iff e).mpr hq.irreducible
  have hnd:¬f∣g:=by
    rintro ⟨r,hr⟩
    apply hn
    refine ⟨e.symm r,e.injective ?_⟩
    rw [map_mul,e.apply_symm_apply]
    exact hr
  let A:=CoordRing n
  letI:NormalizationMonoid A:=UniqueFactorizationMonoid.normalizationMonoid
  letI:=UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let K:=FractionRing A
  letI:Field K:=by dsimp [K];infer_instance
  letI:DecidableEq K:=Classical.decEq K
  letI:IsPrincipalIdealRing K[X]:=EuclideanDomain.to_principal_ideal_domain
  let φ:=algebraMap A K
  let F:=f.map φ
  let G:=g.map φ
  have hfprim:=hfirr.isPrimitive (Nat.ne_of_gt hfpos)
  have hgprim:=hgirr.isPrimitive (Nat.ne_of_gt hgpos)
  have hFirr:Irreducible F:=hfprim.irreducible_iff_irreducible_map_fraction_map.mp hfirr
  have hGirr:Irreducible G:=hgprim.irreducible_iff_irreducible_map_fraction_map.mp hgirr
  have hFG:¬F∣G:=fun h=>hnd ((hfprim.dvd_iff_fraction_map_dvd_fraction_map K hgprim).mpr h)
  have hcop:IsCoprime F G:=isCoprime_of_irreducible_dvd (x:=F) (y:=G) (fun h=>hFirr.ne_zero h.1)
    (fun z hz hzf hzg=>hFG ((hz.dvd_symm hFirr hzf).trans hzg))
  have hfdeg:F.natDegree=f.natDegree:=Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
    (fun h=> (Polynomial.leadingCoeff_ne_zero.mpr hfirr.ne_zero) ((IsFractionRing.injective A K) (h.trans (map_zero φ).symm)))
  have hgdeg:G.natDegree=g.natDegree:=Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ
    (fun h=> (Polynomial.leadingCoeff_ne_zero.mpr hgirr.ne_zero) ((IsFractionRing.injective A K) (h.trans (map_zero φ).symm)))
  have hR:=sylvester_ne_zero_of_isCoprime F G hfpos hfdeg hgdeg.le hcop
  intro hz
  apply hR
  rw [←sylvester_map φ,hz,map_zero]

/-- The common zero locus of two distinct prime hypersurfaces, projected
by deleting the first coordinate, is annihilated by a genuine nonzero
polynomial of product total degree, provided both have positive degree
in that coordinate. -/
theorem actual_prime_intersection_projection_equation {n:ℕ} {p q:CoordRing (n+1)}
    (hp:Prime p) (hq:Prime q) (hn:¬p∣q)
    (hfpos:0<(MvPolynomial.finSuccEquiv ℂ n p).natDegree)
    (hgpos:0<(MvPolynomial.finSuccEquiv ℂ n q).natDegree):
    ∃ R:CoordRing n,R≠0∧R.totalDegree≤p.totalDegree*q.totalDegree∧
      ∀ z:ComplexCoords (n+1),MvPolynomial.eval z p=0→MvPolynomial.eval z q=0→
        MvPolynomial.eval (Fin.tail z) R=0 := by
  let f:=MvPolynomial.finSuccEquiv ℂ n p
  let g:=MvPolynomial.finSuccEquiv ℂ n q
  let R:=sylvester f.natDegree g.natDegree f g
  refine ⟨R,actual_prime_resultant_ne_zero hp hq hn hfpos hgpos,actual_multivariate_resultant_degree p q,?_⟩
  intro z hpz hqz
  let y:=Fin.tail z
  let a:=z 0
  have he:z=Fin.cons a y:=(Fin.cons_self_tail z).symm
  have hp0:(f.map (MvPolynomial.eval y)).eval a=0:=by
    rw [←MvPolynomial.eval_eq_eval_mv_eval',←he]
    exact hpz
  have hq0:(g.map (MvPolynomial.eval y)).eval a=0:=by
    rw [←MvPolynomial.eval_eq_eval_mv_eval',←he]
    exact hqz
  change MvPolynomial.eval y (sylvester f.natDegree g.natDegree f g)=0
  rw [sylvester_map]
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i=>a^i.val,?_,?_⟩
  · intro h
    have hfpos':0<f.natDegree:=hfpos
    have H:=congrFun h (⟨0,by omega⟩:Fin (g.natDegree+f.natDegree))
    simp at H
  · funext j
    change ∑ i:Fin (g.natDegree+f.natDegree),a^i.val*(sylvesterColumn (f.map (MvPolynomial.eval y)) (g.map (MvPolynomial.eval y)) j).coeff i.val=0
    simp_rw [mul_comm (a^_)]
    rw [Fin.sum_univ_eq_sum_range (fun i=>(sylvesterColumn (f.map (MvPolynomial.eval y)) (g.map (MvPolynomial.eval y)) j).coeff i*a^i)]
    rw [←Polynomial.eval_eq_sum_range' (sylvesterColumn_degree _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le j)]
    exact sylvesterColumn_eval _ _ a hp0 hq0 j


end
end R163.Actual
