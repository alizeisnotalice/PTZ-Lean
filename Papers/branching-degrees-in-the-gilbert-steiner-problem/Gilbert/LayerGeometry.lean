import Gilbert.AxialWeights
import Gilbert.LightAssembly
import Gilbert.SourceTransfer
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder
theorem map_sum_finset {α β:Type*} [AddCommMonoid β] [DecidableEq α] (xs:List α) (nd:xs.Nodup) (f:α→β) :
    (xs.map f).sum=∑ r∈xs.toFinset,f r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    simp [nd.1,ih nd.2]
theorem selected_finset (n:ℕ) {x:ℝ}(xp:0<x)(φ:ℝ→ℝ) :
    selected φ (ladder n x)=∑ r∈(ladder n x).toFinset,r*φ r :=
  map_sum_finset _ (ladder_nodup n xp) _
theorem axial_finset (n:ℕ) {x p:ℝ}(xp:0<x)(φ:ℝ→ℝ) :
    axial p φ (ladder n x)=∑ r∈(ladder n x).toFinset,φ r*(coeff p (floorScale n x) r*r^p) :=
  (axial_as_sum xp n φ).trans (map_sum_finset _ (ladder_nodup n xp) _)

/-- Select the transverse antipodal indices of the given mass without
enumerating a powerset of the whole system. -/
def row {k:ℕ} (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) : Finset (Fin k×Bool) :=
  Finset.univ.filter (fun i=>(r,i)∈I)

theorem sum_rows {k:ℕ} {A:Type*} [AddCommMonoid A] (S:Finset ℝ) (I:Finset (ℝ×(Fin k×Bool)))
    (inside:∀ i∈I,i.1∈S) (f:ℝ×(Fin k×Bool)→A) :
    ∑ i∈I,f i=∑ r∈S,∑ j∈row I r,f (r,j) := by
  classical
  calc
    _ = ∑ i∈S ×ˢ (Finset.univ:Finset (Fin k×Bool)),(if i∈I then f i else 0) := by
      rw [←Finset.sum_filter]
      have e: ((S ×ˢ (Finset.univ:Finset (Fin k×Bool))).filter (·∈I))=I := by
        ext j; simp; exact fun hj => inside j hj
      rw [e]
    _ = _ := by rw [Finset.sum_product]; apply Finset.sum_congr rfl; intro r hr;rw [row,Finset.sum_filter]
def occupancy {k:ℕ} (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) : ℝ := (row I r).card / (2*(k:ℝ))
theorem occupancy_range {k:ℕ} (k0:0<k) (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) :
    occupancy I r∈Set.Icc (0:ℝ) 1 := by
  have Kp:(0:ℝ)<2*k := by exact_mod_cast (show 0<2*k by omega)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) Kp.le
  · apply (div_le_one Kp).mpr
    have c:=Finset.card_le_univ (row I r)
    simp [Fintype.card_prod,Nat.mul_comm] at c
    exact_mod_cast (show (row I r).card≤2*k by omega)

theorem row_card_eq {k:ℕ} (k0:0<k) (I:Finset (ℝ×(Fin k×Bool))) (r:ℝ) :
    ((row I r).card:ℝ)=(2*k)*occupancy I r := by
  have Kp:(0:ℝ)<2*k := by exact_mod_cast (show 0<2*k by omega)
  unfold occupancy;field_simp

theorem row_mass {k n:ℕ} {x:ℝ} (k0:0<k) (xp:0<x) (I:Finset (ℝ×(Fin k×Bool)))
    (inside:∀ i∈I,i.1∈ladder n x) :
    ∑ i∈I,i.1=(2*k:ℝ)*selected (occupancy I) (ladder n x) := by
  rw [sum_rows (ladder n x).toFinset I (fun i hi=>List.mem_toFinset.mpr (inside i hi)) Prod.fst,selected_finset _ xp,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro r hr
  simp only [Finset.sum_const,nsmul_eq_mul,row_card_eq k0]; ring

def dir {q k:ℕ} (p l:ℝ) (E:ℝ→Fin k→Space q) (i:ℝ×(Fin k×Bool)) : Space (q+1) :=
  latitude (coeff p l i.1*(2*(k:ℝ))^(p-1)) (anti (E i.1) i.2)
def scale {k:ℕ} (p l r:ℝ) := Real.sqrt (1-(coeff p l r*(2*(k:ℝ))^(p-1))^2)
theorem actual_components {q k n:ℕ} {p x:ℝ} (k0:0<k) (xp:0<x) (p0:0<p)
    (E:ℝ→Fin k→Space q)(I:Finset (ℝ×(Fin k×Bool))) (inside:∀ i∈I,i.1∈ladder n x) :
    let l:=floorScale n x
    ∑ i∈I,i.1^p • dir p l E i =
      cat ((2*(k:ℝ))^p*axial p (occupancy I) (ladder n x))
      (∑ r∈(ladder n x).toFinset,(r^p*scale (k:=k) p l r) • ∑ j∈row I r,anti (E r) j) := by
  classical
  let l:=floorScale n x
  let K:=2*(k:ℝ)
  have Kp:0<K:=by dsimp only [K];positivity
  have id:K*K^(p-1)=K^p := by rw [←Real.rpow_one_add' Kp.le (by linarith : 1+(p-1)≠0),show 1+(p-1)=p by ring]
  dsimp only
  rw [sum_rows (ladder n x).toFinset I (fun i hi=>List.mem_toFinset.mpr (inside i hi)) (fun i=>i.1^p • dir p l E i)]
  simp only [dir,latitude,cat_smul,cat_sum,Finset.sum_const,nsmul_eq_mul,smul_smul]
  rw [axial_finset _ xp,Finset.mul_sum]
  apply congrArg₂ cat
  · apply Finset.sum_congr rfl;intro r hr
    rw [row_card_eq k0];change (K*occupancy I r)*(r^p*(coeff p l r*K^(p-1)))=K^p*(occupancy I r*(coeff p l r*r^p))
    rw [←id];ring
  · apply Finset.sum_congr rfl;intro r hr;rw [Finset.smul_sum]; rfl
end GS.Multiscale
