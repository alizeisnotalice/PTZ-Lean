import R339.CSWZFiniteLawConvolution
import R339.CSWZFinitePartitionEntropy
import R339.CSWZConditionalConcavity
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000

variable {I J K E:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def FinProbability.padded (P:FinProbability E)(x:E):ℝ:=if x∈P.points then P.weights x else 0
lemma FinProbability.padded_nonneg (P:FinProbability E)(x:E):0≤P.padded x:=by
  unfold FinProbability.padded
  by_cases h:x∈P.points
  · rw [if_pos h];exact P.nonneg x h
  · simp [h]

lemma FinProbability.padded_sum (P:FinProbability E)(S:Finset E)(hP:P.points⊆S):
    ∑x∈S,P.padded x=1:=by
  unfold FinProbability.padded
  rw [←Finset.sum_filter,show S.filter (fun x=>x∈P.points)=P.points from by ext x;simp only [Finset.mem_filter];exact ⟨fun H=>H.2,fun H=>⟨hP H,H⟩⟩,P.mass]

lemma FinProbability.law_singleton (P:FinProbability E)(x:E):P.law.real {x}=P.padded x:=by
  unfold FinProbability.law FinProbability.padded
  rw [finiteLaw_apply_real _ _ _ P.nonneg _ (measurableSet_singleton x)]
  by_cases hx:x∈P.points
  · rw [if_pos hx]
    have he:P.points.filter (fun i=>id i∈({x}:Set E))={x}:=by ext y;simp only [Finset.mem_filter,id_eq,Set.mem_singleton_iff,Finset.mem_singleton];exact ⟨fun H=>H.2,fun H=>⟨H.symm ▸ hx,H⟩⟩
    rw [he,Finset.sum_singleton]
  · rw [if_neg hx]
    have he:P.points.filter (fun i=>id i∈({x}:Set E))=∅:=by ext y;simp only [Finset.mem_filter,id_eq,Set.mem_singleton_iff,Finset.notMem_empty,iff_false];exact fun H=>hx (H.2 ▸ H.1)
    rw [he,Finset.sum_empty]

lemma FinProbability.padded_push (P:FinProbability E)(S:Finset E)(hP:P.points⊆S)(f:E→J)(j:J):
    pushWeight S P.padded f j=pushWeight P.points P.weights f j:=by
  unfold pushWeight FinProbability.padded
  rw [←Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun H=>⟨H.2,H.1.2⟩,fun H=>⟨⟨hP H.1,H.2⟩,H.1⟩⟩

lemma FinProbability.entropy_padding (P:FinProbability E)(S:Finset E)(hP:P.points⊆S)(f:E→J):
    partitionEntropy S P.padded f=partitionEntropy P.points P.weights f:=by
  unfold partitionEntropy shannon
  simp_rw [P.padded_push S hP f]
  symm
  apply Finset.sum_subset (Finset.image_subset_image hP)
  intro j hj hn
  have he:P.points.filter (fun x=>f x=j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hn (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)
  simp [pushWeight,he]

lemma FinProbability.entropy_law_congr (P Q:FinProbability E)(h:P.law=Q.law)(f:E→J):
    partitionEntropy P.points P.weights f=partitionEntropy Q.points Q.weights f:=by
  let S:=P.points∪Q.points
  rw [←P.entropy_padding S Finset.subset_union_left f,←Q.entropy_padding S Finset.subset_union_right f]
  congr 1
  funext x
  rw [←P.law_singleton x,←Q.law_singleton x,h]

def FinProbability.mixture (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hMass:∑i∈T,p i=1):FinProbability E where
  points:=T.biUnion (fun i=>(P i).points)
  weights:=fun x=>∑i∈T,p i*(P i).padded x
  nonneg:=fun x hx=>Finset.sum_nonneg fun i hi=>mul_nonneg (hp i hi) ((P i).padded_nonneg x)
  mass:=by
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    have H:∀i∈T,∑x∈T.biUnion (fun j=>(P j).points),(P i).padded x=1:=fun i hi=>(P i).padded_sum _ (fun x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
    rw [Finset.sum_congr rfl (fun i hi=>by rw [H i hi,mul_one]),hMass]

lemma FinProbability.mixture_law (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)(hp:∀i∈T,0≤p i)(hMass:∑i∈T,p i=1):
    (FinProbability.mixture T p P hp hMass).law=∑i∈T,ENNReal.ofReal (p i) • (P i).law:=by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_finset_sum_measure]
  unfold FinProbability.mixture FinProbability.law
  rw [lintegral_finiteLaw]
  simp_rw [lintegral_smul_measure,lintegral_finiteLaw,smul_eq_mul]
  have he:∀x:E,ENNReal.ofReal (∑i∈T,p i*(P i).padded x)=∑i∈T,ENNReal.ofReal (p i)*ENNReal.ofReal ((P i).padded x):=by
    intro x
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi=>mul_nonneg (hp i hi) ((P i).padded_nonneg x))]
    exact Finset.sum_congr rfl fun i hi=>ENNReal.ofReal_mul (hp i hi)
  simp_rw [he,Finset.sum_mul,id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hInner:(∑x∈T.biUnion (fun i=>(P i).points),ENNReal.ofReal ((P i).padded x)*f x)=
      ∑x∈(P i).points,ENNReal.ofReal ((P i).weights x)*f x:=by
    calc
      _=∑x∈(P i).points,ENNReal.ofReal ((P i).padded x)*f x:=(Finset.sum_subset (fun x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩) (fun x hx hn=>by simp [FinProbability.padded,hn])).symm
      _=_:=Finset.sum_congr rfl fun x hx=>by simp [FinProbability.padded,hx]
  simp_rw [mul_assoc,←Finset.mul_sum,hInner]

/-- Conditional entropy concavity for mixtures of genuine
finite probability distributions with varying supports. -/
theorem FinProbability.mixture_entropy_increment (T:Finset I)(p:I→ℝ)(P:I→FinProbability E)
    (hp:∀i∈T,0≤p i)(hMass:∑i∈T,p i=1)(f:E→J)(g:J→K):
    ∑i∈T,p i*(partitionEntropy (P i).points (P i).weights f-partitionEntropy (P i).points (P i).weights (g∘f))≤
      partitionEntropy (FinProbability.mixture T p P hp hMass).points (FinProbability.mixture T p P hp hMass).weights f-
      partitionEntropy (FinProbability.mixture T p P hp hMass).points (FinProbability.mixture T p P hp hMass).weights (g∘f):=by
  let S:=T.biUnion (fun i=>(P i).points)
  let w:=fun i=>pushWeight S (P i).padded f
  let F:=S.image f
  have hw:∀i∈T,∀j∈F,0≤w i j:=fun i hi j hj=>pushWeight_nonneg S (P i).padded f (fun x hx=>(P i).padded_nonneg x) j
  have H:=conditional_entropy_mixture F T w p g hp hw
  have hs:∀i∈T,(P i).points⊆S:=fun i hi x hx=>Finset.mem_biUnion.mpr ⟨i,hi,hx⟩
  have hF:∀i∈T,shannon F (w i)=partitionEntropy (P i).points (P i).weights f:=
    fun i hi=>(P i).entropy_padding S (hs i hi) f
  have hG:∀i∈T,shannon (F.image g) (pushWeight F (w i) g)=partitionEntropy (P i).points (P i).weights (g∘f):=by
    intro i hi
    unfold F w
    rw [show pushWeight (S.image f) (pushWeight S (P i).padded f) g=pushWeight S (P i).padded (g∘f) from funext (pushWeight_comp S (P i).padded f g),Finset.image_image]
    exact (P i).entropy_padding S (hs i hi) (g∘f)
  have hMix:pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) f=(fun j=>∑i∈T,p i*w i j):=
    funext (pushWeight_mixture S T (fun i=>(P i).padded) p f)
  have hMixG:pushWeight F (fun j=>∑i∈T,p i*w i j) g=pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) (g∘f):=by
    rw [←hMix]
    exact funext (pushWeight_comp S (fun x=>∑i∈T,p i*(P i).padded x) f g)
  have hEq:(∑i∈T,p i*(partitionEntropy (P i).points (P i).weights f-partitionEntropy (P i).points (P i).weights (g∘f)))=
      ∑i∈T,p i*(shannon F (w i)-shannon (F.image g) (pushWeight F (w i) g)):=Finset.sum_congr rfl fun i hi=>by rw [hF i hi,hG i hi]
  rw [hEq]
  unfold FinProbability.mixture partitionEntropy
  change _≤shannon F (pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) f)-
    shannon (S.image (g∘f)) (pushWeight S (fun x=>∑i∈T,p i*(P i).padded x) (g∘f))
  rw [hMix,←hMixG,←Finset.image_image]
  exact H
end
end R339.CSWZ
