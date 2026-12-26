import R339.CSWZTubePacking
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
variable {E F I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

def separatedSubset [NormedAddCommGroup F](f:I→F)(ρ:ℝ)(Q:Finset I):Prop:=
  ∀x∈Q,∀y∈Q,x≠y→ρ<‖f x-f y‖

def sepFamily [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):Finset (Finset I):=
  P.powerset.filter (separatedSubset f ρ)

lemma sepFamily_nonempty [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):
    (sepFamily P f ρ).Nonempty:=⟨∅,by simp [sepFamily,separatedSubset]⟩

def maxSepSet [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):Finset I:=
  Classical.choose (Finset.exists_max_image (sepFamily P f ρ) Finset.card (sepFamily_nonempty P f ρ))

def packingSize [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):ℕ:=(maxSepSet P f ρ).card

lemma maxSepSet_spec [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):
    maxSepSet P f ρ⊆P∧separatedSubset f ρ (maxSepSet P f ρ)∧
      ∀Q⊆P,separatedSubset f ρ Q→Q.card≤packingSize P f ρ:=by
  have H:=Classical.choose_spec (Finset.exists_max_image (sepFamily P f ρ) Finset.card (sepFamily_nonempty P f ρ))
  have HH:=Finset.mem_filter.mp H.1
  exact ⟨Finset.mem_powerset.mp HH.1,HH.2,fun Q hQ hSep=>H.2 Q (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hQ,hSep⟩)⟩

lemma packingSize_le [NormedAddCommGroup F](P:Finset I)(f:I→F)(ρ:ℝ):packingSize P f ρ≤P.card:=
  Finset.card_le_card (maxSepSet_spec P f ρ).1

lemma packingSize_pos [NormedAddCommGroup F](P:Finset I)(hP:P.Nonempty)(f:I→F)(ρ:ℝ):0<packingSize P f ρ:=by
  obtain ⟨x,hx⟩:=hP
  have H:= (maxSepSet_spec P f ρ).2.2 {x} (Finset.singleton_subset_iff.mpr hx) (by simp [separatedSubset])
  simpa using H

/-- A largest genuine separated subset covers all input
points at the separation radius. No topological compactness or
Euclidean covering theorem is required. -/
theorem maxSepSet_covers [NormedAddCommGroup F](P:Finset I)(f:I→F){ρ:ℝ}(hρ:0≤ρ):
    ∀x∈P,∃y∈maxSepSet P f ρ,‖f x-f y‖≤ρ:=by
  intro x hx
  let Q:=maxSepSet P f ρ
  by_contra! H
  have hxQ:x∉Q:=by intro h;have :=H x h;simp at this;linarith
  have hSub:insert x Q⊆P:=Finset.insert_subset_iff.mpr ⟨hx,(maxSepSet_spec P f ρ).1⟩
  have hSep:separatedSubset f ρ (insert x Q):=by
    intro u hu v hv hne
    rcases Finset.mem_insert.mp hu with hU|hU
    · subst u
      rcases Finset.mem_insert.mp hv with hV|hV
      · exact (hne hV.symm).elim
      · exact H v hV
    · rcases Finset.mem_insert.mp hv with hV|hV
      · subst v
        rw [norm_sub_rev]
        exact H u hU
      · exact (maxSepSet_spec P f ρ).2.1 u hU v hV hne
  have HC:=(maxSepSet_spec P f ρ).2.2 _ hSub hSep
  rw [Finset.card_insert_of_not_mem hxQ] at HC
  change Q.card+1≤Q.card at HC
  omega

/-- A largest projection packing yields an actual large tube
fiber by finite pigeonhole. -/
theorem packing_heavy_ball [NormedAddCommGroup F](P:Finset I)(hP:P.Nonempty)(f:I→F){ρ:ℝ}(hρ:0≤ρ):
    ∃y∈maxSepSet P f ρ,∃Q⊆P,Q.Nonempty∧P.card≤packingSize P f ρ*Q.card∧∀x∈Q,‖f x-f y‖≤ρ:=by
  let T:=maxSepSet P f ρ
  have hChoose:∀x:I,∃y:I,x∈P→y∈T∧‖f x-f y‖≤ρ:=by
    intro x
    by_cases hx:x∈P
    · obtain ⟨y,hy,hD⟩:=maxSepSet_covers P f hρ x hx
      exact ⟨y,fun _=>⟨hy,hD⟩⟩
    · exact ⟨x,fun H=>(hx H).elim⟩
  choose g hg using hChoose
  have hT:T.Nonempty:=Finset.card_pos.mp (packingSize_pos P hP f ρ)
  obtain ⟨y,hy,hMax⟩:=Finset.exists_max_image T (fun y=>(P.filter fun x=>g x=y).card) hT
  let Q:=P.filter (fun x=>g x=y)
  have hC:P.card≤T.card*Q.card:=by
    rw [Finset.card_eq_sum_card_fiberwise (t:=T) (fun x hx=>(hg x hx).1)]
    calc
      _≤∑v∈T,Q.card:=Finset.sum_le_sum fun v hv=>hMax v hv
      _=_:=by simp
  have hQ:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,mul_zero] at hC
    exact hP.card_pos.not_le hC
  exact ⟨y,hy,Q,Finset.filter_subset _ _,hQ,hC,fun x hx=>by
    rw [←(Finset.mem_filter.mp hx).2];exact (hg x (Finset.mem_filter.mp hx).1).2⟩

def perpProjection (W:Submodule ℝ E):E→L[ℝ]E:=Wᗮ.subtypeL.comp Wᗮ.orthogonalProjection

lemma perpProjection_apply (W:Submodule ℝ E)(x:E):
    perpProjection W x=(Wᗮ.orthogonalProjection x:E):=rfl
lemma perpProjection_norm (W:Submodule ℝ E)(x:E):‖perpProjection W x‖≤‖x‖:=by
  change ‖Wᗮ.orthogonalProjection x‖≤‖x‖
  calc
    _≤‖Wᗮ.orthogonalProjection‖*‖x‖:=ContinuousLinearMap.le_opNorm _ _
    _≤1*‖x‖:=mul_le_mul_of_nonneg_right (Submodule.orthogonalProjection_norm_le _) (norm_nonneg _)
    _=_:=one_mul _
lemma perpProjection_zero (W:Submodule ℝ E)(x:E)(hx:x∈W):perpProjection W x=0:=by
  rw [perpProjection_apply,show Wᗮ.orthogonalProjection x=0 from (Submodule.orthogonalProjection_eq_zero_iff).mpr (W.le_orthogonal_orthogonal hx)]
  rfl
lemma perpProjection_near_tube (W:Submodule ℝ E)(x c:E)(ρ:ℝ):
    ‖perpProjection W x-perpProjection W c‖≤ρ↔∃z:W,‖x-(c+(z:E))‖≤ρ:=by
  constructor
  · intro H
    refine ⟨W.orthogonalProjection (x-c),?_⟩
    have hDec:=W.orthogonalProjection_add_orthogonalProjection_orthogonal (x-c)
    have he:x-(c+(W.orthogonalProjection (x-c):E))=perpProjection W (x-c):=by
      rw [perpProjection_apply]
      calc
        _=(x-c)-(W.orthogonalProjection (x-c):E):=by abel
        _=_:=by nth_rw 1 [←hDec];abel
    rw [he,map_sub]
    exact H
  · rintro ⟨z,hz⟩
    have H:=perpProjection_norm W (x-(c+(z:E)))
    rw [map_sub,map_add,perpProjection_zero W _ z.2,add_zero] at H
    exact H.trans hz

lemma projectionPack_exists (P:Finset E)(ρ:ℝ)(r:ℕ):
    ∃ m : ℕ, ∃ W : Submodule ℝ E, Module.finrank ℝ W ≤ r ∧ packingSize P (perpProjection W) ρ ≤ m :=
  ⟨P.card,⊥,by simp,packingSize_le P _ _⟩
def projectionPack (P:Finset E)(ρ:ℝ)(r:ℕ):ℕ:=Nat.find (projectionPack_exists P ρ r)
lemma projectionPack_spec (P:Finset E)(ρ:ℝ)(r:ℕ):
    ∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧packingSize P (perpProjection W) ρ≤projectionPack P ρ r:=
  Nat.find_spec (projectionPack_exists P ρ r)
lemma projectionPack_min (P:Finset E)(ρ:ℝ)(r:ℕ)(W:Submodule ℝ E)(hW:Module.finrank ℝ W≤r):
    projectionPack P ρ r≤packingSize P (perpProjection W) ρ:=Nat.find_min' _ ⟨W,hW,le_rfl⟩
lemma projectionPack_le (P:Finset E)(ρ:ℝ)(r:ℕ):projectionPack P ρ r≤P.card:=
  (projectionPack_min P ρ r ⊥ (by simp)).trans (packingSize_le P _ _)
lemma projectionPack_pos (P:Finset E)(hP:P.Nonempty)(ρ:ℝ)(r:ℕ):0<projectionPack P ρ r:=by
  obtain ⟨W,hW,h⟩:=projectionPack_spec P ρ r
  exact (packingSize_pos P hP _ _).trans_le h

theorem projectionPack_heavy_tube (P:Finset E)(hP:P.Nonempty){ρ:ℝ}(hρ:0≤ρ)(r:ℕ):
    ∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧∃c:E,∃Q⊆P,Q.Nonempty∧P.card≤projectionPack P ρ r*Q.card∧
      ∀x∈Q,∃z:W,‖x-(c+(z:E))‖≤ρ:=by
  obtain ⟨W,hW,h⟩:=projectionPack_spec P ρ r
  obtain ⟨c,hc,Q,hQ,hQn,hC,hNear⟩:=packing_heavy_ball P hP (perpProjection W) hρ
  exact ⟨W,hW,c,Q,hQ,hQn,hC.trans (Nat.mul_le_mul_right _ h),
    fun x hx=>(perpProjection_near_tube W x c ρ).mp (hNear x hx)⟩

end
end R339.CSWZ
