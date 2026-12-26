import Directional.ActualScalarAnnularBound
import Directional.ActualAxisEquivalence
namespace Directional
open Set Finset
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma scalarTree_finite_witness {η:ℝ}{n:ℕ}{U:Set ℝ}(h:ScalarTree η n U):
    ∃ V:Finset ℝ,(↑V:Set ℝ)⊆U ∧ ScalarTree η n (↑V:Set ℝ):=by
  classical
  induction n generalizing U with
  |zero=>
    obtain ⟨u,hu⟩:=h
    exact ⟨{u},by simpa,⟨u,by simp⟩⟩
  |succ n ih=>
    obtain ⟨a,b,h0,h1⟩:=h
    obtain ⟨P,hP,hPt⟩:=ih h0
    obtain ⟨Q,hQ,hQt⟩:=ih h1
    refine ⟨P∪Q,?_ ,a,b,?_ ,?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with h|h
      · exact (hP h).1
      · exact (hQ h).1
    · exact scalarTree_mono hPt (fun x hx=>⟨Finset.mem_union_left _ hx,(hP hx).2⟩)
    · exact scalarTree_mono hQt (fun x hx=>⟨Finset.mem_union_right _ hx,(hQ hx).2⟩)
lemma boundedReal_finset (U:Finset ℝ):BoundedReal (↑U:Set ℝ):=by
  refine ⟨∑ x∈U,|x|,?_⟩
  intro x hx
  exact Finset.single_le_sum (fun y _=>abs_nonneg y) hx

lemma scalarBand_affine_image (a b p q η i:ℝ)(U:Set ℝ):
    scalarBand p q η i ((fun x=>a*x+b) '' U)=
      (fun x=>a*x+b) '' scalarBand (p*a) (p*b+q) η i U:=by
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,by convert h using 2 <;> ring⟩,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,by convert hx.2 using 2 <;> ring⟩
theorem scalarTree_affine_pull (a b η:ℝ)(n:ℕ)(U:Set ℝ):
    ScalarTree η n ((fun x=>a*x+b) '' U)→ScalarTree η n U:=by
  intro h
  induction n generalizing U with
  |zero=>obtain ⟨_,⟨x,hx,rfl⟩⟩:=h;exact ⟨x,hx⟩
  |succ n ih=>
    obtain ⟨p,q,h0,h1⟩:=h
    rw [scalarBand_affine_image] at h0 h1
    exact ⟨p*a,p*b+q,ih _ h0,ih _ h1⟩
theorem scalarWeight_affine_le (a b η:ℝ)(U:Set ℝ):
    scalarWeight η ((fun x=>a*x+b) '' U)≤scalarWeight η U:=by
  by_cases ht:scalarWeight η U=⊤
  · rw [ht];exact le_top
  · obtain ⟨m,hm⟩:=ENat.ne_top_iff_exists.mp ht
    rw [←hm]
    exact scalarWeight_le_iff.mpr (fun H=>(scalarWeight_le_iff.mp hm.ge) (scalarTree_affine_pull a b η m U H))
theorem scalarWeight_affine_eq {a:ℝ}(ha:a≠0)(b η:ℝ)(U:Set ℝ):
    scalarWeight η ((fun x=>a*x+b) '' U)=scalarWeight η U:=by
  apply le_antisymm (scalarWeight_affine_le a b η U)
  have h:=scalarWeight_affine_le a⁻¹ (-b/a) η ((fun x=>a*x+b) '' U)
  have he:(fun x:ℝ=>a⁻¹*x+(-b/a)) '' ((fun x:ℝ=>a*x+b) '' U)=U:=by
    rw [image_image]
    have hEq:(fun x:ℝ=>a⁻¹*(a*x+b)+(-b/a))=id:=by funext x;field_simp <;> ring
    rw [hEq,Set.image_id]
  rwa [he] at h

/-- In two dimensions every common nonzero denominator has one fixed
companion observation, spanning the entire dual space. -/
theorem two_forms_span (H:Form (EVec 2))(hH:H≠0):
    ∃ L:Form (EVec 2),∀g:Form (EVec 2),∃ a b:ℝ,∀u,g u=a*L u+b*H u:=by
  let e0:EVec 2:=EuclideanSpace.single 0 1
  let e1:EVec 2:=EuclideanSpace.single 1 1
  have hDec:∀u:EVec 2,u=u 0•e0+u 1•e1:=by
    intro u
    ext i
    fin_cases i <;> simp [e0,e1,EuclideanSpace.single_apply]
  have hHf:∀u:EVec 2,H u=u 0*H e0+u 1*H e1:=fun u=>by conv_lhs=>rw [hDec u];simp [smul_eq_mul]
  by_cases h0:H e0=0
  · have h1:H e1≠0:=by
      intro hn
      apply hH
      ext u
      rw [hHf,h0,hn,mul_zero,mul_zero,add_zero];rfl
    refine ⟨coordForm 0,?_⟩
    intro g
    let b:=g e1/H e1
    let a:=g e0-b*H e0
    refine ⟨a,b,fun u=>?_⟩
    have hg: g u=u 0*g e0+u 1*g e1:=by conv_lhs=>rw [hDec u];simp [smul_eq_mul]
    change g u=a*u 0+b*H u
    rw [hg,hHf]
    have hB:b*H e1=g e1:=div_mul_cancel₀ _ h1
    dsimp [a]
    calc
      _=u 0*g e0+u 1*(b*H e1):=by rw [hB]
      _=_:=by ring
  · refine ⟨coordForm 1,?_⟩
    intro g
    let b:=g e0/H e0
    let a:=g e1-b*H e1
    refine ⟨a,b,fun u=>?_⟩
    have hg: g u=u 0*g e0+u 1*g e1:=by conv_lhs=>rw [hDec u];simp [smul_eq_mul]
    change g u=a*u 1+b*H u
    rw [hg,hHf]
    have hB:b*H e0=g e0:=div_mul_cancel₀ _ h0
    dsimp [a]
    calc
      _=u 0*(b*H e0)+u 1*g e1:=by rw [hB]
      _=_:=by ring

theorem tree_project_to_scalar {D:ℕ}(H L:Form (EVec D))
    (hSpan:∀g:Form (EVec D),∃ a b:ℝ,∀u,g u=a*L u+b*H u)
    (η:ℝ)(n:ℕ)(S:Set (EVec D))(h:HasTree H η n S):
    ScalarTree η n (quotientValues S L H):=by
  induction n generalizing S with
  |zero=>
    obtain ⟨u,hu,hn⟩:=h
    exact ⟨L u/H u,u,hu,hn,rfl⟩
  |succ n ih=>
    obtain ⟨g,h0,h1⟩:=h
    obtain ⟨a,b,hab⟩:=hSpan g
    have hc (i:ℝ):quotientValues (band H g η i S) L H⊆scalarBand a b η i (quotientValues S L H):=by
      intro x hx
      obtain ⟨u,hu,hn,he⟩:=hx
      refine ⟨⟨u,hu.1,hn,he⟩,?_⟩
      have hh:g u/H u=a*x+b:=by rw [hab,he];field_simp <;> ring
      rw [←hh];exact hu.2.2
    exact ⟨a,b,scalarTree_mono (ih _ h0) (hc 0),scalarTree_mono (ih _ h1) (hc 1)⟩

/-- The exact fixed and adaptive weights (depth-plus-one, including the
empty family) agree in ambient dimension two. -/
theorem actual_fixedWeight_eq_adaptive_two (η:ℝ)(S:Set (EVec 2)):
    fixedWeight η S=adaptiveWeight η S:=by
  apply le_antisymm (fixedWeight_le_adaptive η S)
  by_cases ht:fixedWeight η S=⊤
  · rw [ht];exact le_top
  obtain ⟨m,hm⟩:=ENat.ne_top_iff_exists.mp ht
  rw [←hm]
  apply adaptiveWeight_le_iff.mpr
  intro H h
  have hH:H≠0:=by
    obtain ⟨u,hu,hn⟩:=h.truncate (Nat.zero_le _)
    intro hz
    exact hn (by simp [hz])
  obtain ⟨L,hL⟩:=two_forms_span H hH
  have hQ:scalarWeight η (quotientValues S L H)≤fixedWeight η S:=by
    unfold fixedWeight
    apply le_iSup_of_le L
    exact le_iSup (fun G:Form (EVec 2)=>scalarWeight η (quotientValues S L G)) H
  have hBound:scalarWeight η (quotientValues S L H)≤(m:ℕ∞):=hQ.trans hm.ge
  exact (scalarWeight_le_iff.mp hBound) (tree_project_to_scalar H L hL η m S h)

/-- Strict fixed/adaptive separation on the actual constructed family,
for all admissible tolerances. -/
theorem actual_strict_fixed_adaptive_separation {D:ℕ}(hD:3≤D){η:ℝ}(hη:0<η)(hη1:η<1/2):
    fixedWeight η (Example.directions hD)≠⊤ ∧
    treeWeight (Example.X hD) η (Example.directions hD)=⊤ ∧
    adaptiveWeight η (Example.directions hD)=⊤:=by
  obtain ⟨m,hm⟩:=actual_annOrder_scalar_bound hη hη1 2 (Example.largeBound+1)
  have hFixed:fixedWeight η (Example.directions hD)≤(m:ℕ∞):=
    iSup_le (fun L=>iSup_le (fun H=>hm _ (Example.actual_all_forms_annOrder hD L H)))
  have hH:=Example.actual_example_fixed_denominator_infinite hD hη
  exact ⟨fun ht=>by rw [ht] at hFixed;exact (not_le_of_gt (ENat.coe_lt_top _)) hFixed,
    hH,top_unique (by rw [←hH];unfold adaptiveWeight;exact le_iSup (fun G:Form (EVec D)=>treeWeight G η (Example.directions hD)) (Example.X hD))⟩
end
end Directional
