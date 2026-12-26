import R339.CSWZFiniteEntropy
import R339.CSWZCubeHierarchy
namespace R339.CSWZ
open R339.Actual Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000
local instance (priority := 2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority := 2000) {d:ℕ}:DecidableEq (Param d):=Classical.decEq _

lemma pushWeight_comp {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(z:K):
    pushWeight (S.image f) (pushWeight S w f) g z=pushWeight S w (g∘f) z:=by
  let T:=S.filter fun x=>g (f x)=z
  have hT:T.image f=(S.image f).filter fun y=>g y=z:=by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
    · intro hy
      obtain ⟨hyI,hyE⟩:=Finset.mem_filter.mp hy
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hyI
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx,hyE⟩)
  unfold pushWeight
  rw [←hT]
  change (∑y∈T.image f,∑x∈S.filter (fun x=>f x=y),w x)=∑x∈T,w x
  rw [←Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem f hx)]
  apply Finset.sum_congr rfl
  intro y hy
  have hy':y∈(S.image f).filter (fun y=>g y=z):=hT ▸ hy
  have hyE:g y=z:=(Finset.mem_filter.mp hy').2
  have he:S.filter (fun x=>f x=y)=T.filter (fun x=>f x=y):=by
    ext x
    simp only [T,Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1,h.2.symm ▸ hyE⟩,h.2⟩
    · exact fun h=>⟨h.1.1,h.2⟩
  rw [he]

def partitionEntropy {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J):ℝ:=
  shannon (S.image f) (pushWeight S w f)

def conditionalFineEntropy {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(z:K):ℝ:=
    shannon ((S.image f).filter fun y=>g y=z)
      (fun y=>pushWeight S w f y/pushWeight S w (g∘f) z)

theorem nested_partition_chain {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)
    (hw:∀x∈S,0≤w x):
    partitionEntropy S w f=partitionEntropy S w (g∘f)+
      ∑z∈S.image (g∘f),pushWeight S w (g∘f) z*conditionalFineEntropy S w f g z:=by
  unfold partitionEntropy conditionalFineEntropy
  have H:=shannon_chain (S.image f) (pushWeight S w f) g (fun y hy=>pushWeight_nonneg S w f hw y)
  have hf:pushWeight (S.image f) (pushWeight S w f) g=pushWeight S w (g∘f):=funext (pushWeight_comp S w f g)
  simp_rw [hf,Finset.image_image] at H
  exact H

-- Literal dyadic cube components and their actual coarse partition.
def gridParentCode {d i j:ℕ}(u:Lattice d):Lattice d:=gridIndex (dyScale i) (gridCenter (dyScale j) u)

lemma gridIndex_parent_comp {d i j:ℕ}(hij:i≤j)(x:Param d):
    gridParentCode (i:=i) (j:=j) (gridIndex (dyScale j) x)=gridIndex (dyScale i) x:=by
  apply gridCenter_injective (dyScale_pos i)
  exact snap_nested hij x

def dyadicEntropy {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(j:ℕ):ℝ:=
  partitionEntropy P w (gridIndex (dyScale j))

def dyadicComponentFineEntropy {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(i j:ℕ)(u:Lattice d):ℝ:=
  conditionalFineEntropy P w (gridIndex (dyScale j)) (gridParentCode (i:=i) (j:=j)) u

/-- Actual Haar-aligned dyadic partition chain rule, including all
zero-mass cells. This is the exact finite mass version of Hochman's
local-entropy averages, with renormalized children represented by
integer cube addresses. -/
theorem dyadic_entropy_chain {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)
    (hw:∀p∈P,0≤w p){i j:ℕ}(hij:i≤j):
    dyadicEntropy P w j=dyadicEntropy P w i+
      ∑u∈P.image (gridIndex (dyScale i)),pushWeight P w (gridIndex (dyScale i)) u*dyadicComponentFineEntropy P w i j u:=by
  have he:gridParentCode (d:=d) (i:=i) (j:=j)∘gridIndex (dyScale j)=gridIndex (dyScale i):=funext (gridIndex_parent_comp hij)
  have H:=nested_partition_chain P w (gridIndex (dyScale j)) (gridParentCode (i:=i) (j:=j)) hw
  -- Rewrite the exact pushforward in all component denominators.
  unfold conditionalFineEntropy at H
  simp_rw [he] at H
  unfold dyadicEntropy dyadicComponentFineEntropy conditionalFineEntropy
  simp_rw [he]
  exact H

def scaleEntropyIncrement {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(i j:ℕ):ℝ:=
  ∑u∈P.image (gridIndex (dyScale i)),pushWeight P w (gridIndex (dyScale i)) u*dyadicComponentFineEntropy P w i j u

lemma local_entropy_sum {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(hw:∀p∈P,0≤w p)(L S:ℕ):
    dyadicEntropy P w (L*S)=dyadicEntropy P w 0+∑s∈Finset.range S,scaleEntropyIncrement P w (L*s) (L*(s+1)):=by
  induction S with
  |zero=>simp
  |succ S ih=>
    rw [Finset.sum_range_succ,←add_assoc,←ih]
    exact dyadic_entropy_chain P w hw (Nat.mul_le_mul_left _ (Nat.le_succ _))

lemma unit_half_entropy_zero {d:ℕ}(P:Finset (Param d))(hP:P.Nonempty)(w:Param d→ℝ)
    (hw:∀p∈P,0≤w p)(hProb:∑p∈P,w p=1)(hCube:∀p∈P,∀i,0≤p i∧p i<1):
    dyadicEntropy P w 0=0:=by
  have he:∀p∈P,gridIndex (dyScale 0) p=0:=by
    intro p hp
    funext i
    change ⌊p i/dyScale 0⌋=0
    have H:dyScale 0=1:=by simp [dyScale]
    rw [H,div_one]
    exact Int.floor_eq_zero_iff.mpr ⟨(hCube p hp i).1,(hCube p hp i).2⟩
  have hIm:P.image (gridIndex (dyScale 0))={0}:=by
    ext u
    constructor
    · intro hu
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_singleton.mpr (he p hp)
    · intro hu
      obtain ⟨p,hp⟩:=hP
      exact Finset.mem_image.mpr ⟨p,hp,(he p hp).trans (Finset.mem_singleton.mp hu).symm⟩
  unfold dyadicEntropy partitionEntropy shannon
  rw [hIm,Finset.sum_singleton]
  have H:pushWeight P w (gridIndex (dyScale 0)) 0=1:=by
    have HH:=pushWeight_sum P w (gridIndex (dyScale 0))
    rwa [hIm,Finset.sum_singleton,hProb] at HH
  simp [H]

/-- Shmerkin Lemma 3.1's normalized entropy identity, actual finite
dyadic components in the half-open unit cube. L,S positive. -/
theorem normalized_local_entropy_average {d:ℕ}(P:Finset (Param d))(hP:P.Nonempty)(w:Param d→ℝ)
    (hw:∀p∈P,0≤w p)(hProb:∑p∈P,w p=1)(hCube:∀p∈P,∀i,0≤p i∧p i<1)
    (L S:ℕ)(hL:0<L)(hS:0<S):
    dyadicEntropy P w (L*S)/((L*S:ℕ):ℝ)/Real.log 2=
      (∑s∈Finset.range S,scaleEntropyIncrement P w (L*s) (L*(s+1))/(L:ℝ)/Real.log 2)/(S:ℝ):=by
  rw [local_entropy_sum P w hw L S,unit_half_entropy_zero P hP w hw hProb hCube,zero_add]
  rw [←Finset.sum_div,←Finset.sum_div]
  push_cast
  ring
end
end R339.CSWZ
