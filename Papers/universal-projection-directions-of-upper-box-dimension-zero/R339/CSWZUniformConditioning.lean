import R339.CSWZRepeatedMixture
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 4000000
variable {I E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def uniformProb (S:Finset E)(hS:S.Nonempty):FinProbability E where
  points:=S
  weights:=fun _=>(S.card:ℝ)⁻¹
  nonneg:=fun _ _=>by positivity
  mass:=by
    have h:(S.card:ℝ)≠0:=by exact_mod_cast hS.card_pos.ne'
    simp [h]

def uniformSlice (S:Finset E)(f:E→I)(i:I):FinProbability E:=
  if h:(S.filter (fun x=>f x=i)).Nonempty then uniformProb _ h else FinProbability.zero

def uniformSliceWeight (S:Finset E)(f:E→I)(i:I):ℝ:=
  ((S.filter (fun x=>f x=i)).card:ℝ)/S.card

lemma uniformSlice_nonempty {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f):
    (S.filter (fun x=>f x=i)).Nonempty:=by
  obtain ⟨x,hx,h⟩:=Finset.mem_image.mp hi
  exact ⟨x,Finset.mem_filter.mpr ⟨hx,h⟩⟩

lemma uniformSliceWeight_nonneg (S:Finset E)(f:E→I):∀i∈S.image f,0≤uniformSliceWeight S f i:=by
  intro i hi
  unfold uniformSliceWeight
  positivity

lemma uniformSliceWeight_mass (S:Finset E)(hS:S.Nonempty)(f:E→I):
    ∑i∈S.image f,uniformSliceWeight S f i=1:=by
  unfold uniformSliceWeight
  rw [←Finset.sum_div,←Nat.cast_sum,←Finset.card_eq_sum_card_fiberwise (s:=S) (t:=S.image f) (f:=f) (fun x hx=>Finset.mem_image_of_mem f hx)]
  exact div_self (by exact_mod_cast hS.card_pos.ne')

lemma uniformSlice_points {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f):
    (uniformSlice S f i).points=S.filter (fun x=>f x=i):=by
  unfold uniformSlice
  rw [dif_pos (uniformSlice_nonempty hi)]
  rfl

lemma uniformSlice_weights {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f)(x:E):
    (uniformSlice S f i).weights x=((S.filter (fun x=>f x=i)).card:ℝ)⁻¹:=by
  unfold uniformSlice
  rw [dif_pos (uniformSlice_nonempty hi)]
  rfl

/-- Actual disintegration of uniform counting law into all
nonempty conditional fibers of an arbitrary finite partition. -/
theorem uniformProb_mixture_law (S:Finset E)(hS:S.Nonempty)(f:E→I):
    (uniformProb S hS).law=
    (FinProbability.mixture (S.image f) (uniformSliceWeight S f) (uniformSlice S f)
      (uniformSliceWeight_nonneg S f) (uniformSliceWeight_mass S hS f)).law:=by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [FinProbability.mixture_lintegral]
  unfold FinProbability.law
  simp_rw [lintegral_finiteLaw,id_eq]
  change (∑x∈S,ENNReal.ofReal ((S.card:ℝ)⁻¹)*g x)=_
  calc
    _=∑i∈S.image f,∑x∈S.filter (fun y=>f y=i),ENNReal.ofReal ((S.card:ℝ)⁻¹)*g x:=
      (Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem f hx) _).symm
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      rw [uniformSlice_points hi]
      simp_rw [uniformSlice_weights hi,Finset.mul_sum,←mul_assoc]
      have hc:((S.filter (fun x=>f x=i)).card:ℝ)≠0:=by exact_mod_cast (uniformSlice_nonempty hi).card_pos.ne'
      have he:uniformSliceWeight S f i*((S.filter (fun x=>f x=i)).card:ℝ)⁻¹=(S.card:ℝ)⁻¹:=by
        unfold uniformSliceWeight
        field_simp <;> ring
      rw [←ENNReal.ofReal_mul (uniformSliceWeight_nonneg S f i hi),he]

def uniformLocalSlice (S:Finset E)(f:E→I)(i:I)(D:ℝ)(hD:0≤D)
    (hBound:∀x∈S,∀y∈S,f x=f y→‖x-y‖≤D):LocalProbability E where
  prob:=uniformSlice S f i
  diam:=D
  diam_nonneg:=hD
  bound:=by
    intro x hx y hy
    by_cases hi:i∈S.image f
    · rw [uniformSlice_points hi] at hx hy
      exact hBound x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
        ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    · have H:¬(S.filter (fun x=>f x=i)).Nonempty:=by
        intro h
        obtain ⟨z,hz⟩:=h
        exact hi (Finset.mem_image.mpr ⟨z,(Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2⟩)
      simp [uniformSlice,H,FinProbability.zero] at hx hy
      simpa [hx,hy] using hD

lemma uniformSlice_child_mass {S:Finset E}{f:E→I}{i:I}(hi:i∈S.image f)
    {J:Type*}(g:E→J)(j:J):
    pushWeight (uniformSlice S f i).points (uniformSlice S f i).weights g j=
    (((S.filter (fun x=>f x=i)).filter (fun x=>g x=j)).card:ℝ)/(S.filter (fun x=>f x=i)).card:=by
  unfold pushWeight
  rw [uniformSlice_points hi]
  simp_rw [uniformSlice_weights hi]
  simp [div_eq_mul_inv]

end
end R339.CSWZ
