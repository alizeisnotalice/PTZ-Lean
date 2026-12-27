import Caloric.ActualOpeningSpectrum
import Caloric.ActualContactJacobian

/-! Literal published Lemma 3, with one D and a0 uniform over all
graphs sharing the common positive-time bound. The cutoff is the
actual top-eigenvalue opening threshold, the determinant is the true
derivative of the physical map (even if the spatial block is
singular), and the defect is the actual ∆v−v_t. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace
namespace Caloric.Actual
open Set Real Filter Metric

theorem actual_literal_contact_cover {n : ℕ} (hn : 0<n)
    {B t0 : ℝ} (hB : 0<B)
    {T : Set (OrdinaryST n)} (hT : IsCompact T) (hTN : T.Nonempty)
    (hTime : ∀ z∈T,t0<z.2) :
    ∃ a0≥(1:ℝ),∃ D : Set (OrdinaryST n),
      IsOpen D ∧ IsCompact (closure D) ∧ closure D⊆{z | t0<z.2} ∧ T⊆D ∧
      ∀ v : OrdinaryST n→ℝ,∀ hv : ContDiff ℝ 2 v,(∀ z,0<v z) →
        (∀ z,t0≤z.2→0<v z ∧ v z≤B) →
        let L (z : OrdinaryST n) := max a0 (max (largestSpatialEigenvalue hn hv z)
          (max (-timeDerivative v z) (‖spatialGradient v z‖^2/(2*v z))))
        ∀ a≥a0,T⊆contactMap v a '' (D∩{z | L z≤a}) ∧
          ∀ z,L z≤a →
          0≤contactJacobian v a z ∧
          contactJacobian v a z=(1+timeDerivative v z/a)*(contactSpatialBlock v a z).det ∧
          contactJacobian v a z≤(1-physDefect v z/(((n+1:ℕ):ℝ)*a))^(n+1) ∧
          (1-physDefect v z/(((n+1:ℕ):ℝ)*a))^(n+1)≤exp (-physDefect v z/a) := by
  obtain ⟨a0,ha0,D,hD,hK,hDtime,hTD,hCover⟩ := actual_contact_cover hB hT hTN hTime
  refine ⟨a0,ha0,D,hD,hK,hDtime,hTD,?_⟩
  intro v hv hV hBound L a ha
  have ha' : 0<a := zero_lt_one.trans_le (ha0.trans ha)
  have hEq (z : OrdinaryST n) : L z=contactOpening v a0 z :=
    (contactOpening_literal_eigenvalue hn hv ha0 z).symm
  have hAdm (z : OrdinaryST n) : L z≤a ↔contactAdmissible v a0 a z := by
    rw [hEq]
    exact contactOpening_le_iff ha0 (hV z)
  constructor
  · have hSet : {z | L z≤a}={z | contactAdmissible v a0 a z} := by ext z;exact hAdm z
    rw [hSet]
    exact hCover v hv hBound a ha
  · intro z hz
    have hc := (hAdm z).mp hz
    have hj := actual_contactJacobian_bounds hv ha' z hc.2.1 hc.2.2.1
    rw [(contact_ordinary_jets hv z).1] at hj
    simp only [div_div] at hj
    exact ⟨hj.1,actual_contactJacobian_eq hv ha'.ne' z,hj.2.1,hj.2.2⟩

end Caloric.Actual
