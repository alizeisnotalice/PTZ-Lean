import R366.ChirpCovariance
import R366.ZakRotation
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical BigOperators Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 250000

abbrev Plane := ℝ×ℝ

-- Explicit parameter version avoids implicit proof synthesis in later uses.
def CovariantPlaneMap (A:Plane→Plane):Prop :=
  ∀ (C γ:ℂ) (hc:C≠0) (hg:0<γ.re),
     ∃ (C' γ':ℂ) (hc':C'≠0) (hg':0<γ'.re) (U:SignalL2≃ₗᵢ[ℂ] SignalL2),
       ∀ m n:ℝ,∃ ω:ℂ,‖ω‖=1 ∧
         U (realGaborAtom C hg m n)=ω • realGaborAtom C' hg' (A (m,n)).1 (A (m,n)).2

theorem covariance_id : CovariantPlaneMap id := by
  intro C γ hc hg
  exact ⟨C,γ,hc,hg,LinearIsometryEquiv.refl ℂ SignalL2,fun m n=>⟨1,by simp,by simp⟩⟩

theorem covariance_comp {A B:Plane→Plane}(hA:CovariantPlaneMap A)(hB:CovariantPlaneMap B):
    CovariantPlaneMap (B ∘ A) := by
  intro C γ hc hg
  obtain ⟨C',γ',hc',hg',U,hU⟩:=hA C γ hc hg
  obtain ⟨C'',γ'',hc'',hg'',V,hV⟩:=hB C' γ' hc' hg'
  refine ⟨C'',γ'',hc'',hg'',U.trans V,?_⟩
  intro m n
  obtain ⟨ω,hω,hUa⟩:=hU m n
  obtain ⟨σ,hσ,hVa⟩:=hV (A (m,n)).1 (A (m,n)).2
  refine ⟨ω*σ,by rw [norm_mul,hω,hσ,mul_one],?_⟩
  change V (U (realGaborAtom C hg m n))=_
  rw [hUa,map_smul,hVa,smul_smul]
  rfl

def lowerShear (b:ℝ)(p:Plane):Plane:=(p.1,p.2+b*p.1)
def quarterTurn(p:Plane):Plane:=(p.2,-p.1)
def upperShear (b:ℝ)(p:Plane):Plane:=(p.1+b*p.2,p.2)
def diagonalMap (a:ℝ)(p:Plane):Plane:=(a*p.1,p.2/a)

theorem covariance_lowerShear (b:ℝ):CovariantPlaneMap (lowerShear b) := by
  intro C γ hc hg
  refine ⟨C,γ-I*b,hc,by rwa [chirp_gamma_re],chirpIso b,?_⟩
  intro m n
  exact ⟨Complex.exp (-Real.pi*I*b*(m:ℂ)^2),phase_neg_chirp_norm b m,chirp_actual_atom C hg m n b⟩

theorem covariance_quarterTurn:CovariantPlaneMap quarterTurn := by
  intro C γ hc hg
  refine ⟨C/γ^(1/2:ℂ),γ⁻¹,reciprocal_C_ne_zero hc hg,gamma_inv_re_positive hg,actualZakRotation,?_⟩
  intro m n
  refine ⟨Complex.exp (2*Real.pi*I*m*n),?_,rotation_actual_atom C hg m n⟩
  rw [Complex.norm_exp]
  simp [mul_re,mul_im]

def quarterTurnInv(p:Plane):Plane:=(-p.2,p.1)
lemma quarterTurnInv_eq:quarterTurnInv=quarterTurn ∘ quarterTurn ∘ quarterTurn:=by funext p;apply Prod.ext <;> simp [quarterTurn,quarterTurnInv]
theorem covariance_quarterTurnInv:CovariantPlaneMap quarterTurnInv := by
  rw [quarterTurnInv_eq]
  exact covariance_comp (covariance_comp covariance_quarterTurn covariance_quarterTurn) covariance_quarterTurn
lemma upperShear_eq (b:ℝ):upperShear b=quarterTurn ∘ lowerShear (-b) ∘ quarterTurnInv:=by
  funext p
  apply Prod.ext <;> simp [upperShear,quarterTurn,lowerShear,quarterTurnInv] <;> ring
theorem covariance_upperShear (b:ℝ):CovariantPlaneMap (upperShear b) := by
  rw [upperShear_eq]
  exact covariance_comp (covariance_comp covariance_quarterTurnInv (covariance_lowerShear (-b))) covariance_quarterTurn

lemma diagonal_eq {a:ℝ}(ha:a≠0):
    diagonalMap a=upperShear (a-1) ∘ lowerShear 1 ∘ upperShear (1/a-1) ∘ lowerShear (-a):=by
  funext p
  apply Prod.ext <;> dsimp [diagonalMap,upperShear,lowerShear] <;> field_simp [ha] <;> ring
theorem covariance_diagonal {a:ℝ}(ha:a≠0):CovariantPlaneMap (diagonalMap a):=by
  rw [diagonal_eq ha]
  exact covariance_comp (covariance_comp (covariance_comp (covariance_lowerShear (-a)) (covariance_upperShear (1/a-1))) (covariance_lowerShear 1)) (covariance_upperShear (a-1))

def planeMatrix (a b c d:ℝ)(p:Plane):Plane:=(a*p.1+b*p.2,c*p.1+d*p.2)
lemma planeMatrix_factor {a b c d:ℝ}(hdet:a*d-b*c=1)(ha:a≠0):
    planeMatrix a b c d=lowerShear (c/a) ∘ diagonalMap a ∘ upperShear (b/a):=by
  funext p
  have hd:d=(1+b*c)/a:=by apply (eq_div_iff ha).mpr;linarith
  rw [hd]
  apply Prod.ext <;> dsimp [planeMatrix,lowerShear,diagonalMap,upperShear] <;> field_simp [ha] <;> ring

theorem covariance_sl2 {a b c d:ℝ}(hdet:a*d-b*c=1):CovariantPlaneMap (planeMatrix a b c d) := by
  by_cases ha:a=0
  · have hc:c≠0:=by intro hc;rw [ha,hc] at hdet;norm_num at hdet
    have hdet':c*(-b)-d*(-a)=1:=by linarith
    have he:planeMatrix a b c d=quarterTurnInv ∘ planeMatrix c d (-a) (-b):=by
      funext p;apply Prod.ext <;> simp [planeMatrix,quarterTurnInv] <;> ring
    rw [he,planeMatrix_factor hdet' hc]
    exact covariance_comp (covariance_comp (covariance_comp (covariance_upperShear (d/c)) (covariance_diagonal hc)) (covariance_lowerShear (-a/c))) covariance_quarterTurnInv
  · rw [planeMatrix_factor hdet ha]
    exact covariance_comp (covariance_comp (covariance_upperShear (b/a)) (covariance_diagonal ha)) (covariance_lowerShear (c/a))

lemma planeMatrix_inverse {a b c d:ℝ}(hdet:a*d-b*c=1)(p:Plane):
    planeMatrix d (-b) (-c) a (planeMatrix a b c d p)=p := by
  apply Prod.ext
  · dsimp[planeMatrix];linear_combination p.1*hdet
  · dsimp[planeMatrix];linear_combination p.2*hdet

end
end R366
