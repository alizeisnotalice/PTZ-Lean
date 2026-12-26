import R339.CSWZUniformSumEntropy
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
variable {I J E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma list_const_sum_le {A:Type*}(l:List A)(f:A→ℝ)(c:ℝ)(h:∀x∈l,c≤f x):
    (l.length:ℝ)*c≤(l.map f).sum:=by
  induction l with
  |nil=>simp
  |cons x l ih=>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons]
    have H:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    linarith [h x (List.mem_cons_self ..)]

lemma list_const_sum_eq {A:Type*}(l:List A)(f:A→ℝ)(c:ℝ)(h:∀x∈l,f x=c):
    (l.map f).sum=(l.length:ℝ)*c:=by
  induction l with
  |nil=>simp
  |cons x l ih=>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,
      h x (List.mem_cons_self ..),ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
    ring

/-- Actual finite uniform measure under repeated convolution.
The local conditions are geometric *input* data (pairwise
coarse/fine-cell diameter, minimum fine-cell probability and
robust affine dimension). No property of the output is assumed. -/
theorem uniform_rank_increment {d:ℕ}(hd:Module.finrank ℝ E=d)(M:ℕ)(hM:0<M)(hLog:1≤Real.log M)
    (V p:ℝ)(hV:0≤V)(hp:0<p):
    ∃u:ℕ,∃ρ:ℝ,0<ρ∧∀(S:Finset E)(hS:S.Nonempty)(f:E→I)(g:E→J)(k r:ℕ)(hr:r≤d)
    (D D' e w t:ℝ)(hD:0≤D)(hD':0≤D')(he:0≤e)(hw:0≤w)(ht:0<t),
    (∀x∈S,∀y∈S,f x=f y→‖x-y‖≤D)→
    (∀x∈S,∀y∈S,g x=g y→‖x-y‖≤D')→
    (∀i∈S.image f,∀x∈S.filter (fun y=>f y=i),w≤
      pushWeight (uniformSlice S f i).points (uniformSlice S f i).weights g (g x))→
    (∀i∈S.image f,∀W:Submodule ℝ E,Module.finrank ℝ W<r→∀c:E,
      ∃x∈S.filter (fun y=>f y=i),∀z∈W,D'+e≤‖x-(c+z)‖)→
    (k:ℝ)*(t*D)^2≤V→(k:ℝ)*(t*D)^3≤ρ→(d:ℝ)*p≤(k:ℝ)*w*(t*e)^2→
    ∀(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ),
      (r:ℝ)*(Real.log M-1)-2-2*Real.log ((2*d+3)^d:ℕ)≤
      orthGridEntropy (repeatedProb (uniformProb S hS) k) b a ((dyScale u/t)/M)-
      orthGridEntropy (repeatedProb (uniformProb S hS) k) b a (dyScale u/t):=by
  obtain ⟨u,ρ,hρ,H⟩:=array_local_rank_entropy_gain (I:=E) hd M hM hLog V p hV hp
  refine ⟨u,ρ,hρ,?_⟩
  intro S hS f g k r hr D D' e w t hD hD' he hw ht hCoarse hFine hMass hMin hL2 hL3 hTail b a
  let Q:=fun i=>uniformLocalSlice S f i D hD hCoarse
  let C:=fun i=>localScaledItem (Q i) t ht.le
  let I0:=S.image f
  apply uniform_repeated_conditional_gain S hS f k b a (div_pos (dyScale_pos u) ht) M hM
  intro l hl
  have hLen:l.length=k:=(mem_choices.mp hl).1
  have hLabels:∀i∈l,i∈I0:=(mem_choices.mp hl).2
  let L:=l.map Q
  let A:=l.map C
  have hEq:A=L.map fun P=>localScaledItem P t ht.le:=by simp [A,L,C,List.map_map,Function.comp_def]
  have hRadius:(A.map fun P=>P.radius^2).sum=(k:ℝ)*(t*D)^2:=by
    rw [show A.map (fun P=>P.radius^2)=l.map (fun i=>(C i).radius^2) by simp [A,List.map_map,Function.comp_def]]
    rw [list_const_sum_eq l (fun i=>(C i).radius^2) ((t*D)^2) (fun i hi=>rfl),hLen]
  have hRadius3:(A.map fun P=>P.radius^3).sum=(k:ℝ)*(t*D)^3:=by
    rw [show A.map (fun P=>P.radius^3)=l.map (fun i=>(C i).radius^3) by simp [A,List.map_map,Function.comp_def]]
    rw [list_const_sum_eq l (fun i=>(C i).radius^3) ((t*D)^3) (fun i hi=>rfl),hLen]
  have hRank:∀j:Fin d,j.val<r→p≤covEigen hd A j:=by
    intro j hj
    apply array_rank_from_tail hd A j p hp.le
    have hEach:∀i∈l,w*(t*e)^2≤∑x∈(C i).support,(C i).weights x*
        ‖(C i).centered x-basisHeadProjection (covBasis hd A) j.val ((C i).centered x)‖^2:=by
      intro i hi
      have hi0:=hLabels i hi
      apply finite_item_robust_tail (C i) g r (t*D') (t*e) w (by positivity) (by positivity) hw
      · intro x hx y hy hxy
        have hx':x∈S.filter (fun x=>f x=i):=by simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hx
        have hy':y∈S.filter (fun x=>f x=i):=by simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hy
        change ‖t•x-t•y‖≤t*D'
        rw [←smul_sub,norm_smul,Real.norm_of_nonneg ht.le]
        exact mul_le_mul_of_nonneg_left (hFine x (Finset.mem_filter.mp hx').1 y (Finset.mem_filter.mp hy').1 hxy) ht.le
      · intro x hx
        have hx':x∈S.filter (fun x=>f x=i):=by simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hx
        exact hMass i hi0 x hx'
      · intro W hW c
        obtain ⟨x,hx,hFar⟩:=hMin i hi0 W hW (t⁻¹•c)
        refine ⟨x,?_,?_⟩
        · simpa [C,Q,localScaledItem,uniformLocalSlice,uniformSlice_points hi0] using hx
        · intro z hz
          have Hz:=hFar (t⁻¹•z) (W.smul_mem _ hz)
          have hScale:t•(x-(t⁻¹•c+t⁻¹•z))=t•x-(c+z):=by
            rw [smul_sub,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,one_smul]
          change t*D'+t*e≤‖t•x-(c+z)‖
          rw [←hScale,norm_smul,Real.norm_of_nonneg ht.le,←mul_add]
          exact mul_le_mul_of_nonneg_left Hz ht.le
      · exact hj
    have Hb:=list_const_sum_le l (fun i=>∑x∈(C i).support,(C i).weights x*
        ‖(C i).centered x-basisHeadProjection (covBasis hd A) j.val ((C i).centered x)‖^2) _ hEach
    rw [hLen] at Hb
    exact (by simpa [mul_assoc] using hTail : (d:ℝ)*p≤(k:ℝ)*(w*(t*e)^2)).trans (by simpa only [A,List.map_map,Function.comp_def] using Hb)
  have hF:orthGridEntropy (arrayFinite A) b (fun i=>t*a i-basisCoord b i (localArrayShift L t)) (dyScale u/M)=
      orthGridEntropy (choiceConv (uniformSlice S f) l) b a ((dyScale u/t)/M):=by
    rw [hEq,localScaledArray_entropy L t ht b a (div_pos (dyScale_pos u) (by exact_mod_cast hM : 0<(M:ℝ)))]
    have hScale:dyScale u/(M:ℝ)/t=(dyScale u/t)/M:=by ring
    rw [hScale]
    simp [choiceConv,L,Q,List.map_map,Function.comp_def,uniformLocalSlice]
  have hC:orthGridEntropy (arrayFinite A) b (fun i=>t*a i-basisCoord b i (localArrayShift L t)) (dyScale u)=
      orthGridEntropy (choiceConv (uniformSlice S f) l) b a (dyScale u/t):=by
    rw [hEq,localScaledArray_entropy L t ht b a (dyScale_pos _)]
    simp [choiceConv,L,Q,List.map_map,Function.comp_def,uniformLocalSlice]
  have H':=(H A (hRadius.trans_le hL2) (hRadius3.trans_le hL3) r hr hRank b
      (fun i=>t*a i-basisCoord b i (localArrayShift L t))
      (fun i=>t*a i-basisCoord b i (localArrayShift L t)))
  rwa [hF,hC] at H'

end
end R339.CSWZ
