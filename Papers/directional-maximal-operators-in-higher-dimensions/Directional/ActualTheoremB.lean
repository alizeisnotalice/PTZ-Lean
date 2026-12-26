import Directional.ActualTheoremD
namespace Directional
open Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1700000

def SomeUniformWeak {D:ℕ}(S:Set (EVec D)):Prop:=
  ∃ p C:ℝ,1≤p ∧ 0≤C ∧ (UniformWeakLine volume S p C ∨ UniformWeakTube volume S p C)
def AllUniformStrong {D:ℕ}(S:Set (EVec D)):Prop:=
  ∀ p:ℝ,1<p→∃ C>0,UniformStrongLine volume S p C ∧ UniformStrongTube volume S p C

theorem finiteRank_allStrong {D:ℕ}(hD:2≤D)(S:Set (EVec D))
    (hS:∀u∈S,u≠0){η:ℝ}(hη:0<η)(hη1:η<1/2)(hR:HasFiniteRank η S):
    AllUniformStrong S:=by
  intro p hp
  let R:ℕ:=(adaptiveWeight η S).toNat
  have hR':adaptiveWeight η S≤(R:ℕ∞):=le_of_eq (ENat.coe_toNat hR).symm
  obtain ⟨C,hC,h⟩:=actual_theorem_D hD hη hη1 hp R
  exact ⟨C,hC,(h S hS hR').2.2.2⟩
theorem allStrong_someWeak {D:ℕ}(S:Set (EVec D))(h:AllUniformStrong S):SomeUniformWeak S:=by
  obtain ⟨C,hC,hL,_⟩:=h 2 (by norm_num)
  exact ⟨2,C,by norm_num,hC.le,Or.inl (actual_strongLine_implies_weak volume S (by norm_num) hC.le hL)⟩

/-- All four literal predicates of the characterization, using true
uniform finite-subfamily weak/strong bounds and arbitrary measurable
Kakeya-type tube families. -/
theorem actual_theorem_B {D:ℕ}(hD:2≤D)(S:Set (EVec D))(hS:∀u∈S,‖u‖=1)
    {η:ℝ}(hη:0<η)(hη1:η<1/2):
    (HasFiniteRank η S↔SomeUniformWeak S) ∧
    (HasFiniteRank η S↔AllUniformStrong S) ∧
    (HasFiniteRank η S↔¬HasKakeyaType volume S):=by
  have hNon:∀u∈S,u≠0:=by
    intro u hu hz
    have H:=hS u hu
    rw [hz,norm_zero] at H;norm_num at H
  have h1:HasFiniteRank η S→AllUniformStrong S:=finiteRank_allStrong hD S hNon hη hη1
  have h2:AllUniformStrong S→SomeUniformWeak S:=allStrong_someWeak S
  have h3:SomeUniformWeak S→HasFiniteRank η S:=by
    rintro ⟨p,C,hp,hC,hW⟩
    exact actual_weak_implies_finiteRank hD S hη hη1 hp hC hW
  have h4:SomeUniformWeak S→¬HasKakeyaType volume S:=by
    rintro ⟨p,C,hp,hC,hW⟩
    exact actual_weak_excludes_Kakeya hD S hS hη hη1 hp hC hW
  have h5:¬HasKakeyaType volume S→HasFiniteRank η S:=actual_noKakeya_implies_finiteRank hD S hη hη1
  exact ⟨⟨h2.comp h1,h3⟩,⟨h1,h3.comp h2⟩,⟨h4.comp (h2.comp h1),h5⟩⟩

/-- The finite-rank class is genuinely independent of the tolerance,
with no assumption of a tolerance-transfer theorem. -/
theorem actual_finiteRank_tolerance_iff {D:ℕ}(hD:2≤D)(S:Set (EVec D))(hS:∀u∈S,‖u‖=1)
    {η θ:ℝ}(hη:0<η)(hη1:η<1/2)(hθ:0<θ)(hθ1:θ<1/2):
    HasFiniteRank η S↔HasFiniteRank θ S:=
  (actual_theorem_B hD S hS hη hη1).1.trans (actual_theorem_B hD S hS hθ hθ1).1.symm

/-- Literal corollary: a single restricted weak estimate even for p=1
implies full strong estimates for both operators at every q>1. -/
theorem actual_single_weak_allStrong {D:ℕ}(hD:2≤D)(S:Set (EVec D))(hS:∀u∈S,‖u‖=1)
    (h:SomeUniformWeak S):AllUniformStrong S:=
  ((actual_theorem_B hD S hS (by norm_num:0<(1/10:ℝ)) (by norm_num)).2.1).mp
    (((actual_theorem_B hD S hS (by norm_num:0<(1/10:ℝ)) (by norm_num)).1).mpr h)
end
end Directional
