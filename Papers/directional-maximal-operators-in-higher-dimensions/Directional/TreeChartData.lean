import Directional.PathMotion
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

section General
variable {V:Type*} [AddCommGroup V] [Module ℝ V]

def leafAt : {n:ℕ}→FullTree V n→LeafIndex n→V
  | _,.leaf u,_=>u
  | _,.fork _ a b,s=>if s.1 then leafAt b s.2 else leafAt a s.2

def formAt : {n:ℕ}→FullTree V n→NodeIndex n→Form V
  | _,.leaf _,i=>Empty.elim i
  | _,.fork l a b,i=>match i with
    | none=>l
    | some (Sum.inl j)=>formAt a j
    | some (Sum.inr j)=>formAt b j

theorem valid_leaf_eligible {h:Form V} {η:ℝ} {n:ℕ} {S:Set V} {t:FullTree V n}
    (ht:t.Valid h η S) (s:LeafIndex n):
    leafAt t s∈S ∧ h (leafAt t s)≠0:=by
  induction t generalizing S with
  | leaf u=>exact ht
  | fork l a b ihA ihB=>
    obtain ⟨i,s⟩:=s
    cases i
    · have H:=ihA ht.1 s
      exact ⟨H.1.1,H.2⟩
    · have H:=ihB ht.2 s
      exact ⟨H.1.1,H.2⟩

theorem valid_leaf_pathSpeed {h:Form V} {η:ℝ} {n:ℕ} {S:Set V} {t:FullTree V n}
    (ht:t.Valid h η S) (s:LeafIndex n):
    pathSpeed n η (fun v=>formAt t v (normalizeChart h (leafAt t s))) s:=by
  induction t generalizing S with
  | leaf u=>trivial
  | fork l a b ihA ihB=>
    obtain ⟨i,s⟩:=s
    cases i
    · have H:=valid_leaf_eligible ht.1 s
      refine ⟨?_,ihA ht.1 s⟩
      change |l (normalizeChart h (leafAt a s))-bitValue false|≤η
      rw [show l (normalizeChart h (leafAt a s))=l (leafAt a s)/h (leafAt a s) by
        simp [normalizeChart,div_eq_mul_inv,mul_comm]]
      exact H.1.2.2
    · have H:=valid_leaf_eligible ht.2 s
      refine ⟨?_,ihB ht.2 s⟩
      change |l (normalizeChart h (leafAt b s))-bitValue true|≤η
      rw [show l (normalizeChart h (leafAt b s))=l (leafAt b s)/h (leafAt b s) by
        simp [normalizeChart,div_eq_mul_inv,mul_comm]]
      exact H.1.2.2

end General

section Coordinate
variable {V:Type*} [AddCommGroup V] [Module ℝ V]

/-- Actual linear chart splitting a nonzero denominator, with no bound
on its condition number. -/
def chartSplit (h:Form V) (u0:V) (hu0:h u0=1):V≃ₗ[ℝ] ℝ×LinearMap.ker h where
  toFun u := (h u,⟨u-h u•u0,by rw [LinearMap.mem_ker,map_sub,map_smul,hu0,smul_eq_mul,mul_one,sub_self]⟩)
  invFun z := z.1•u0+z.2.val
  map_add' u v := by
    ext
    · simp
    · simp [map_add,add_smul,sub_eq_add_neg]
      abel
  map_smul' a u:=by
    ext
    · simp [map_smul,smul_eq_mul]
    · simp [map_smul,smul_sub,smul_smul]
  left_inv u:=by dsimp;abel
  right_inv z:=by
    have hz:h z.2.val=0:=z.2.property
    ext
    · simp [hz,hu0]
    · simp [hz,hu0]

lemma chartSplit_fst (h:Form V) (u0:V) (hu0:h u0=1) (u:V):
    (chartSplit h u0 hu0 u).1=h u:=rfl

def chartCoordinates {D:ℕ} (h:Form (EVec D)) (u0:EVec D) (hu0:h u0=1):
    EVec D ≃ₗ[ℝ] ℝ×(Fin (D-1)→ℝ):=by
  let T:=chartSplit h u0 hu0
  have hdim:=LinearEquiv.finrank_eq T
  rw [finrank_euclideanSpace_fin,Module.finrank_prod,Module.finrank_self] at hdim
  have hk:Module.finrank ℝ (LinearMap.ker h)=Module.finrank ℝ (Fin (D-1)→ℝ):=by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  exact T.trans (LinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ) (LinearEquiv.ofFinrankEq _ _ hk))

lemma chartCoordinates_fst {D:ℕ} (h:Form (EVec D)) (u0:EVec D) (hu0:h u0=1) (u:EVec D):
    (chartCoordinates h u0 hu0 u).1=h u:=rfl

lemma chartCoordinates_chart {D:ℕ} (h:Form (EVec D)) (u0:EVec D) (hu0:h u0=1)
    {u:EVec D} (hu:h u≠0):
    (chartCoordinates h u0 hu0 (normalizeChart h u)).1=1:=by
  rw [chartCoordinates_fst,normalizeChart_h h hu]

end Coordinate

section LinearDecompose
def timeCoeff {d:ℕ} (l:Form (ℝ×(Fin d→ℝ))):ℝ := l (1,0)
def coordinateUnit {d:ℕ} (j:Fin d):Fin d→ℝ := fun i=>if i=j then 1 else 0
def transverseCoeff {d:ℕ} (l:Form (ℝ×(Fin d→ℝ))):Fin d→ℝ :=
    fun j=>l (0,coordinateUnit j)

lemma transverse_decomp {d:ℕ} (y:Fin d→ℝ):
    (∑ j,y j•coordinateUnit j)=y:=by
  classical
  ext k
  simp [coordinateUnit,Finset.sum_ite_eq']

theorem linear_decompose {d:ℕ} (l:Form (ℝ×(Fin d→ℝ))) (x:ℝ) (y:Fin d→ℝ):
    l (x,y)=timeCoeff l*x+∑ j,transverseCoeff l j*y j:=by
  have h:(x,y)=x•((1:ℝ),(0:Fin d→ℝ))+∑ j,y j•((0:ℝ),coordinateUnit j):=by
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.fst_add,Prod.snd_add,Prod.smul_mk,smul_zero,zero_add,Prod.snd_sum]
      exact (transverse_decomp y).symm
  rw [h,map_add,map_sum]
  simp only [map_smul,smul_eq_mul,timeCoeff,transverseCoeff,mul_comm]
end LinearDecompose

section TreeCoordinate
variable {D n:ℕ} {h:Form (EVec D)} {η:ℝ} {S:Set (EVec D)}
variable (t:FullTree (EVec D) n) (T:EVec D≃ₗ[ℝ] ℝ×(Fin (D-1)→ℝ))

def leafVelocity (h:Form (EVec D)) (s:LeafIndex n):Fin (D-1)→ℝ := (T (normalizeChart h (leafAt t s))).2

def transportedForm (v:NodeIndex n):Form (ℝ×(Fin (D-1)→ℝ)) :=
    (formAt t v).comp T.symm.toLinearMap

/-- Every transported normalized tree leaf obeys the exact original
ancestor tests using common time speed one. -/
theorem chart_tree_speeds (ht:t.Valid h η S) (hT:∀ u,(T u).1=h u) (s:LeafIndex n):
    pathSpeed n η (phaseSpeed (fun v=>timeCoeff (transportedForm t T v))
      (fun v=>transverseCoeff (transportedForm t T v)) (leafVelocity t T h s)) s:=by
  have hne: h (leafAt t s)≠0:=(valid_leaf_eligible ht s).2
  have hf:(T (normalizeChart h (leafAt t s))).1=1:=by rw [hT,normalizeChart_h h hne]
  have hp:=valid_leaf_pathSpeed ht s
  have he:phaseSpeed (fun v=>timeCoeff (transportedForm t T v))
      (fun v=>transverseCoeff (transportedForm t T v)) (leafVelocity t T h s)=
      (fun v=>formAt t v (normalizeChart h (leafAt t s))):=by
    funext v
    have hz:T (normalizeChart h (leafAt t s))=(1,leafVelocity t T h s):=Prod.ext hf rfl
    unfold phaseSpeed
    dsimp only
    rw [←mul_one (timeCoeff _),←linear_decompose,←hz]
    simp [transportedForm]
  rw [he]
  exact hp
end TreeCoordinate

end
end Directional
