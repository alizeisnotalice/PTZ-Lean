import Directional.AnnularFractional
namespace Directional
open Set Filter
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def largeBound:ℕ:=transportBound 2 (transportBound 2 59)
lemma largeBound_pos:1 ≤ largeBound:=by
  exact (show 1 ≤ 59 by norm_num).trans ((transportBound_ge 2 59).trans (transportBound_ge 2 _))

lemma time_annOrder:AnnOrder 2 59 (range timeOf):=by
  have H:=simple_from_distances timeOf timeOf 0 1 (by norm_num)
    (fun i=>t_pos _) timeOf_separated (fun i=>by
      have ht:0<timeOf i:=t_pos i.2
      rw [sub_zero,abs_of_pos ht]
      constructor <;> linarith [t_pos i.2])
  exact annOrder_promote 1 (by norm_num) (simpleCover_annOrder (by norm_num) (by norm_num:1 ≤ 59) (simpleCover_one H))

lemma normalized_annOrder (A B c d:ℝ) (hcd:c≠0∨d≠0):
    AnnOrder 2 59 (range (globalQ A B c d)):=
  secondCover_annOrder (by norm_num) le_rfl (by norm_num) (actual_normalized_global_cover A B c d hcd)

def rawLinear (a b c:ℝ) (i:GlobalLeaf):ℝ:=a+b*timeOf i+c*heightOf i
def rawQuot (a b c d e f:ℝ):Set ℝ:=
  (fun i:GlobalLeaf=>rawLinear a b c i/rawLinear d e f i) '' {i|rawLinear d e f i≠0}

lemma rawQuot_sub_singleton {a b c d e f w:ℝ}
    (h:∀ i:GlobalLeaf,rawLinear d e f i≠0 → rawLinear a b c i/rawLinear d e f i=w):
    rawQuot a b c d e f⊆{w}:=by
  rintro x ⟨i,hi,rfl⟩
  exact h i hi

/-- Arbitrary real quotient coefficients, including vanishing original
and normalized denominators. The uniform bound is independent of
row operations. -/
theorem actual_raw_projective_cover (a b c d e f:ℝ):
    AnnOrder 2 (largeBound+1) (rawQuot a b c d e f):=by
  by_cases hc:c=0
  · by_cases hf:f=0
    · have H:=annOrder_fractional_range 2 59 timeOf time_annOrder (by norm_num) a b d e
      have hS:rawQuot a b c d e f⊆
          (fun i:GlobalLeaf=>fractionalMap a b d e (timeOf i)) '' {i|d+e*timeOf i≠0}:=by
        rintro x ⟨i,hi,rfl⟩
        refine ⟨i,?_,?_⟩
        · simpa [rawLinear,hf] using hi
        · simp [rawLinear,hc,hf,fractionalMap]
      exact annOrder_monoBound _ (by omega:largeBound ≤ largeBound+1) (annOrder_monoSet H hS)
    · by_cases hab:a=0∧b=0
      · apply annOrder_monoSet (annOrder_subsingleton 2 (show 1 ≤ largeBound+1 by omega) (S:={0}) subsingleton_singleton)
        apply rawQuot_sub_singleton
        intro i hi
        simp [rawLinear,hc,hab.1,hab.2]
      · have hab':a≠0∨b≠0:=by by_contra! H;exact hab H
        let T:=globalQ (d/f) (e/f) a b
        have hT:AnnOrder 2 59 (range T):=normalized_annOrder _ _ _ _ hab'
        have H:=annOrder_fractional_range 2 59 T hT (by norm_num) 1 0 0 f
        have H0:AnnOrder 2 1 ({0}:Set ℝ):=annOrder_subsingleton 2 le_rfl subsingleton_singleton
        apply annOrder_monoSet (annOrder_union 2 H H0)
        rintro x ⟨i,hi,rfl⟩
        change rawLinear d e f i≠0 at hi
        by_cases hD:rawLinear a b c i=0
        · apply Or.inr
          change rawLinear a b c i/rawLinear d e f i=0
          rw [hD,zero_div]
        · apply Or.inl
          have hD':a+b*timeOf i≠0:=by simpa [rawLinear,hc] using hD
          have hT_eq:T i=rawLinear d e f i/(f*(a+b*timeOf i)):=by
            have h0:f*(a+b*timeOf i)≠0:=mul_ne_zero hf hD'
            change (d/f+e/f*timeOf i+heightOf i)/(a+b*timeOf i)=_
            unfold rawLinear
            field_simp [hf,hD',h0];ring
          have hU:f*T i≠0:=by rw [hT_eq,mul_ne_zero_iff];exact ⟨hf,div_ne_zero hi (mul_ne_zero hf hD')⟩
          refine ⟨i,by simpa using hU,?_⟩
          change fractionalMap 1 0 0 f (T i)=rawLinear a b c i/rawLinear d e f i
          unfold fractionalMap
          rw [zero_mul,add_zero,zero_add,hT_eq]
          have hF:rawLinear d e f i≠0:=hi
          unfold rawLinear at *
          rw [hc,zero_mul,add_zero]
          field_simp [hf,hF,hD',mul_ne_zero hf hD'] <;> ring
  · let C:=d-f*(a/c)
    let D:=e-f*(b/c)
    by_cases hCD:C=0∧D=0
    · have heq:∀ i:GlobalLeaf,rawLinear d e f i=(f/c)*rawLinear a b c i:=by
        intro i
        have h1:d=f*(a/c):=sub_eq_zero.mp hCD.1
        have h2:e=f*(b/c):=sub_eq_zero.mp hCD.2
        unfold rawLinear
        rw [h1,h2]
        field_simp [hc];ring
      apply annOrder_monoSet (annOrder_subsingleton 2 (show 1 ≤ largeBound+1 by omega) (S:={c/f}) subsingleton_singleton)
      apply rawQuot_sub_singleton
      intro i hi
      have hf:f≠0:=by intro h;apply hi;rw [heq,h,zero_div,zero_mul]
      have hN:rawLinear a b c i≠0:=by intro h;apply hi;rw [heq,h,mul_zero]
      rw [heq]
      field_simp [hf,hc,hN] <;> ring
    · have hCD':C≠0∨D≠0:=by by_contra! H;exact hCD H
      let T:=globalQ (a/c) (b/c) C D
      have hT:AnnOrder 2 59 (range T):=normalized_annOrder _ _ _ _ hCD'
      have H:=annOrder_fractional_range 2 59 T hT (by norm_num) 0 c 1 f
      have H0:AnnOrder 2 1 ({c/f}:Set ℝ):=annOrder_subsingleton 2 le_rfl subsingleton_singleton
      apply annOrder_monoSet (annOrder_union 2 H H0)
      rintro x ⟨i,hi,rfl⟩
      change rawLinear d e f i≠0 at hi
      have heq:rawLinear d e f i=C+D*timeOf i+(f/c)*rawLinear a b c i:=by
        unfold rawLinear
        dsimp [C,D]
        field_simp [hc];ring
      by_cases hD:C+D*timeOf i=0
      · apply Or.inr
        have hF:f≠0:=by intro h;apply hi;rw [heq,hD,h,zero_div,zero_mul,add_zero]
        have hN:rawLinear a b c i≠0:=by intro h;apply hi;rw [heq,hD,h,mul_zero,add_zero]
        change rawLinear a b c i/rawLinear d e f i=c/f
        rw [heq,hD,zero_add]
        field_simp [hc,hF,hN] <;> ring
      · apply Or.inl
        have hT_eq:T i=rawLinear a b c i/(c*(C+D*timeOf i)):=by
          change (a/c+b/c*timeOf i+heightOf i)/(C+D*timeOf i)=_
          unfold rawLinear
          field_simp [hc,hD,mul_ne_zero hc hD];ring
        have hden:1+f*T i=rawLinear d e f i/(C+D*timeOf i):=by
          rw [hT_eq,heq]
          field_simp [hc,hD,mul_ne_zero hc hD];ring
        refine ⟨i,by change 1+f*T i≠0;rw [hden];exact div_ne_zero hi hD,?_⟩
        change fractionalMap 0 c 1 f (T i)=rawLinear a b c i/rawLinear d e f i
        unfold fractionalMap
        rw [zero_add,hden,hT_eq]
        field_simp [hc,hD,hi,mul_ne_zero hc hD] <;> ring

def quotientOfForms {D:ℕ} (hD:3 ≤ D) (L H:Form (EVec D)):Set ℝ:=
  {r|∃ u∈directions hD,H u≠0 ∧ r=L u/H u}

lemma rawVec_form {D n:ℕ} (hD:3 ≤ D) (L:Form (EVec D)) (s:word n):
    L (rawVec s)=L (firstAxis hD)+L (EuclideanSpace.single (yIndex hD) 1)*t s+
      L (EuclideanSpace.single (zIndex hD) 1)*z s:=by
  rw [rawVec_decomp hD s]
  simp only [map_add,map_smul,smul_eq_mul]
  ring

theorem actual_all_forms_annOrder {D:ℕ} (hD:3 ≤ D) (L H:Form (EVec D)):
    AnnOrder 2 (largeBound+1) (quotientOfForms hD L H):=by
  let a:=L (firstAxis hD)
  let b:=L (EuclideanSpace.single (yIndex hD) 1)
  let c:=L (EuclideanSpace.single (zIndex hD) 1)
  let d:=H (firstAxis hD)
  let e:=H (EuclideanSpace.single (yIndex hD) 1)
  let f:=H (EuclideanSpace.single (zIndex hD) 1)
  apply annOrder_monoSet (actual_raw_projective_cover a b c d e f)
  rintro r ⟨u,hu,hH,hr⟩
  obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hu
  let i:GlobalLeaf:=⟨n,s⟩
  have hL:rawLinear a b c i=L (rawVec s):=(rawVec_form hD L s).symm
  have hR:rawLinear d e f i=H (rawVec s):=(rawVec_form hD H s).symm
  have hraw:H (rawVec s)≠0:=by
    intro he
    apply hH
    simp [direction,tubeUnitAxis,map_smul,he]
  refine ⟨i,by change rawLinear d e f i≠0;rw [hR];exact hraw,?_⟩
  change rawLinear a b c i/rawLinear d e f i = r
  rw [hL,hR,hr]
  unfold direction tubeUnitAxis
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr (rawVec_ne hD s),hraw]

end Example
end
end Directional
