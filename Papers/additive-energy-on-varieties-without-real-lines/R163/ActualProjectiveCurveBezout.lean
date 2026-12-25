import R163.ActualProjectiveTranslation

namespace R163.Actual
open Set MvPolynomial Polynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

theorem actual_projective_curve_Bezout {n B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget 1 B V) (t:RealCoords n) (ht:t≠0)
    (hI:(V∩translated V (realEmbed t)).Finite):
    (V∩translated V (realEmbed t)).ncard≤B^2 := by
  classical
  let I := V∩translated V (realEmbed t)
  have hIf : I.Finite := hI
  obtain ⟨H,hH,hgen⟩:=hV.2.2.2
  obtain ⟨M0,y0,h0⟩:=real_generic_section_exists hH
  let U:Set (Fin 1→RealCoords n):={M |MvPolynomial.eval (sectionParameters (affineSectionParameters M (realEmbed y0))) H≠0}
  obtain ⟨M,hMU,g,hgi,hgint,hM⟩:=actual_normalization_dense n 1 hV.1 hV.2.1 U
    (section_coeff_matrix_open H _) ⟨M0,h0⟩
  let π := complexMatrixProjection M
  have hsurj : π '' V=Set.univ := linearNormalization_surjective hV.1.1 g M hM hgint hgi
  letI : Infinite (ComplexCoords 1) :=
    Infinite.of_injective (fun z : ℂ=>fun _ : Fin 1=>z) (fun a b h=>congrFun h 0)
  obtain ⟨w,hw⟩ := (hIf.image π).exists_not_mem
  have hy0 : w-π (realEmbed t)∈π '' V := by rw [hsurj]; trivial
  obtain ⟨y,hy,hye⟩ := hy0
  let x := y+realEmbed t
  have hxπ : π x=w := by simp [x,map_add,hye]
  have hxW : x∈translated V (realEmbed t) := by
    change x-realEmbed t∈V
    simpa [x] using hy
  have hxV : x∉V := by
    intro hx
    exact hw ⟨x,⟨hx,hxW⟩,hxπ⟩
  let T := V∩π ⁻¹' {π x}
  have hTf : T.Finite := linearNormalization_finite_fibers g M hM hgint _
  obtain ⟨a,ha,haI⟩ := exists_real_row_joint_separating hTf hIf (fun h=>hxV h.1)
  let π' := complexMatrixProjection (Fin.cons a M)
  obtain ⟨p,hp,himage⟩ := integral_extension_image_hypersurface hV.1 hV.2.1 g M hM hgint a
  have hPd : p.totalDegree≤B := actual_projective_extra_image_degree H hgen M y0 hMU a hp himage
  have hpI : InjOn π' I := by
    intro u hu v hv he
    apply haI hu hv
    exact congrFun he 0
  have hpx : MvPolynomial.eval (π' x) p≠0 := by
    intro hz
    have H : π' x∈π' '' V := by
      rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage]
      exact hz
    obtain ⟨z,hz,he⟩ := H
    have hzT : z∈T := ⟨hz,by
      have H := congrArg Fin.tail he
      change Fin.tail (complexMatrixProjection (Fin.cons a M) z)=
        Fin.tail (complexMatrixProjection (Fin.cons a M) x) at H
      rw [extraProjection_tail,extraProjection_tail] at H
      exact H⟩
    exact ha z hzT (congrFun he 0).symm
  let q := translatePoly (π' (realEmbed t)) p
  have hq : Prime q := translatePoly_prime _ hp
  have hqzero (z : ComplexCoords n) (hz : z∈translated V (realEmbed t)) :
      MvPolynomial.eval (π' z) q=0 := by
    change z-realEmbed t∈V at hz
    dsimp [q]
    rw [translatePoly_eval,←map_sub]
    have H : π' (z-realEmbed t)∈π' '' V := ⟨_,hz,rfl⟩
    rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage] at H
    exact H
  have hnotdiv : ¬p∣q := by
    rintro ⟨r,hr⟩
    have hu : IsUnit r := (hq.irreducible.isUnit_or_isUnit hr).resolve_left hp.not_unit
    have hev : MvPolynomial.eval (π' x) q=0 := hqzero x hxW
    rw [hr,map_mul] at hev
    exact (hu.map (MvPolynomial.eval (π' x))).ne_zero ((mul_eq_zero.mp hev).resolve_left hpx)
  let J := π' '' I
  have hJ : J.Finite := hIf.image _
  let F := hJ.toFinset
  have hF : ∀ z∈F, MvPolynomial.eval z p=0∧MvPolynomial.eval z q=0 := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := hJ.mem_toFinset.mp hz
    have H : π' u∈π' '' V := ⟨u,hu.1,rfl⟩
    rw [show π' '' V={z | MvPolynomial.eval z p=0} from himage] at H
    exact ⟨H,hqzero u hu.2⟩
  have hc := actual_plane_bezout hp hq.ne_zero hnotdiv F hF
  have hcard : F.card=I.ncard := (Set.ncard_eq_toFinset_card J hJ).symm.trans (Set.ncard_image_of_injOn hpI)
  rw [hcard] at hc
  rw [Nat.pow_two]
  exact hc.trans (Nat.mul_le_mul hPd ((translatePoly_degree _ _).trans hPd))


theorem actual_projective_curve_translation_bound {n B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget 1 B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    (V∩translated V (realEmbed t)).Finite∧(V∩translated V (realEmbed t)).ncard≤B^2 := by
  have hfin: (V∩translated V (realEmbed t)).Finite := by
    apply actual_zero_dim_finite (inter_algebraic hV.1.1 (translated_algebraic hV.1.1 _))
    apply dim_le_zero_of_add_one_le_one
    simpa [hV.2.1] using translated_inter_dimension_drop hV.1 hp hl ht
  exact ⟨hfin,actual_projective_curve_Bezout hV t ht hfin⟩

/-- The actual dimension inequality of the source translation lemma, for
every dimension k>0 (the additional exact degree inequality is proved
above only in the curve case). -/
theorem actual_projective_translation_dimension {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget k B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    complexDimension (V∩translated V (realEmbed t))+1≤(k:WithBot ℕ∞) := by
  simpa [hV.2.1] using translated_inter_dimension_drop hV.1 hp hl ht

end
end R163.Actual
