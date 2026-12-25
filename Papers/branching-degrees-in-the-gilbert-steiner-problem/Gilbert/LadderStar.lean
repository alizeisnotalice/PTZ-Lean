import Gilbert.MassStar
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
open GS.Levels GS.EqualLadder GS.Signs
def leaves (k n:ℕ)(x:ℝ) := (ladder n x).toFinset ×ˢ (Finset.univ:Finset (Fin k×Bool))
theorem row_leaves {k n:ℕ} {x r:ℝ} (h:r∈ladder n x) : row (leaves k n x) r=Finset.univ := by
   ext j;simp [row,leaves,h]
theorem ladder_card (n:ℕ)(x:ℝ): (ladder n x).length=n := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>simp [ladder,ih]
theorem leaves_card (n k:ℕ){x:ℝ}(xp:0<x) : (leaves k n x).card=n*(2*k) := by
  rw [leaves,Finset.card_product,List.toFinset_card_of_nodup (ladder_nodup n xp),ladder_card]
  simp [mul_comm]
theorem full_occupancy {k n:ℕ}{x r:ℝ}(k0:0<k)(h:r∈ladder n x):occupancy (leaves k n x) r=1 := by
  rw [occupancy,row_leaves h];simp [mul_comm,show (k:ℝ)≠0 by positivity]
theorem axial_congr (xs:List ℝ) (p:ℝ)(f g:ℝ→ℝ)(h:∀ r∈xs,f r=g r) :
    axial p f xs=axial p g xs := by
  induction xs with
  | nil=>rfl
  | cons s xs ih =>simp only [axial,h _ List.mem_cons_self,ih (fun r hr=>h r (List.mem_cons_of_mem s hr))]
theorem ladder_network {k q n:ℕ}{p x:ℝ}(pp:0<p)(p1:p<1)(k0:0<k)(n0:0<n)(xp:0<x)
    (E:ℝ→Fin k→Space q)(unit:∀ r∈ladder n x,∀ j,‖E r j‖=1)
    (cut:∀ I:Finset (ℝ×(Fin k×Bool)),(∀ i∈I,i.1∈ladder n x) →
       ‖∑ i∈I,i.1^p • dir p (floorScale n x) E i‖≤(∑ i∈I,i.1)^p)
    (H:Option ℕ)(R:Option ℝ)(size:∀ h∈H,n≤h)(ratio:∀ r∈R,x≤r*floorScale n x) :
    n*(2*k)∈starSinkCounts (q+1) p H R := by
  classical
  let A:=leaves k n x
  let l:=floorScale n x;let u:=cat 1 (0:Space q);let K:=2*(k:ℝ)
  have inA i (hi:i∈A) : i.1∈ladder n x := List.mem_toFinset.mp (Finset.mem_product.mp hi).1
  have unitDir i (hi:i∈A) := actual_direction pp p1 k0 E i (positive_levels _ (ladder_admissible n x xp).1 _ (inA i hi)) (ladder_range xp (inA i hi)).1 (unit _ (inA i hi))
  have uu:‖u‖=1 := by
    have base:= cat_norm 1 (0:Space q)
    dsimp only [u];simp only [norm_zero,zero_pow (by decide : (2:ℕ)≠0),one_pow,add_zero] at base
    nlinarith [norm_nonneg (cat 1 (0:Space q))]
  have sep i (hi:i∈A) : dir p l E i≠-u := by
    intro eq;have h:=congrArg (fun v:Space (q+1)=>v 0) eq
    change coeff p l i.1*(2*(k:ℝ))^(p-1)= -1 at h;linarith only [h,(unitDir i hi).2.1]
  have occ r (hr:r∈ladder n x):occupancy A r=1 := full_occupancy k0 hr
  have F:selected (occupancy A) (ladder n x)=(ladder n x).sum := by
    rw [selected];calc
      _ = ((ladder n x).map id).sum := by
        apply congrArg List.sum;apply List.map_congr_left; intro r hr;simp [occ r hr]
      _ = _ := by simp
  have Ax:axial p (occupancy A) (ladder n x)=(ladder n x).sum^p :=
    (axial_congr _ p _ (fun _=>1) occ).trans (axial_full pp _)
  have bal : (∑ i∈A,i.1^p • dir p l E i)=(∑ i∈A,i.1)^p • u := by
    rw [actual_components k0 xp pp E A inA,Ax,row_mass k0 xp A inA,F,Real.mul_rpow (by positivity : 0≤2*(k:ℝ)) (sum_nonnegative _ (ladder_admissible n x xp).1)]
    dsimp only [u]; rw [cat_smul,mul_one,smul_zero];apply congrArg (cat _)
    apply Finset.sum_eq_zero;intro r hr
    rw [show row A r=Finset.univ from row_leaves (List.mem_toFinset.mp hr),anti_sum_all,smul_zero]
  rw [←leaves_card n k xp]
  apply realize_weighted pp p1 A Prod.fst (dir p l E) u (by rw [leaves_card n k xp];nlinarith [Nat.mul_le_mul (by omega : 1≤n) (by omega : 2≤2*k)]) (fun i hi=>positive_levels _ (ladder_admissible n x xp).1 _ (inA i hi))
    (fun i hi=>(unitDir i hi).1) uu sep (fun I h=>cut I (fun i hi=>inA i (h hi))) bal H R
  · intro h hh
    have sub:A.image Prod.fst⊆(ladder n x).toFinset:=by intro r hr;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr;exact List.mem_toFinset.mpr (inA i hi)
    apply (Finset.card_le_card sub).trans
    rw [List.toFinset_card_of_nodup (ladder_nodup n xp),ladder_card];exact size h hh
  · intro r hr i hi j hj
    have f:=floorScale_positive n xp
    have r0:0≤r:=by by_contra bad;have z:=mul_neg_of_neg_of_pos (lt_of_not_ge bad) f;linarith only [z,ratio r hr,xp]
    exact ((ladder_range xp (inA i hi)).2.trans (ratio r hr)).trans (mul_le_mul_of_nonneg_left (ladder_range xp (inA j hj)).1 r0)
end GS.Multiscale
