import Gilbert.JointTargetInterface
open Filter Set
open scoped Topology
noncomputable section
namespace GS
/-- The manuscript's joint statement with the one-sided limit expressed
directly: finitely many exponents can even be outside the stated interval. -/
def fullJointStatement:Prop :=
  ∃ N:ℕ→ℝ→ℕ,(∀ d≥2,∀ p∈Ioo (1/2:ℝ) 1,IsGreatest (equalMassCounts d p) (N d p)) ∧
    (∀ (d:ℕ→ℕ)(p:ℕ→ℝ),Tendsto d atTop atTop → Tendsto p atTop (𝓝[<] 1) →
      Tendsto (fun j=>((N (d j) (p j):ℝ)^(2*(1-p j))-1)/((1-p j)*(d j:ℝ))) atTop (𝓝 1) ∧
      ∀ c:ℝ,0≤c → Tendsto (fun j=>(1-p j)*(d j:ℝ)) atTop (𝓝 c) →
        Tendsto (fun j=>Real.log (N (d j) (p j))/(d j:ℝ)) atTop
          (𝓝 (if c=0 then 1/2 else Real.log (1+c)/(2*c)))) ∧
    (∃ D:ℕ→ℕ,(∀ d≥2,IsGreatest ((N d) '' Ioo (1/2:ℝ) 1) (D d)) ∧
      Tendsto (fun d=>Real.log (D d)/(d:ℝ)) atTop (𝓝 (1/2:ℝ)))
theorem all_joint_sequences (result:jointTarget):fullJointStatement:=by
  obtain ⟨N,Nmax,ineq,tail⟩:=result
  refine ⟨N,Nmax,?_,tail⟩
  intro d p hd hp
  have pt:Tendsto p atTop (𝓝 1):=hp.mono_right nhdsWithin_le_nhds
  have pleft:∀ᶠ i in atTop,p i<1:=hp.eventually self_mem_nhdsWithin
  have pright:=pt.eventually (eventually_gt_nhds (by norm_num: (1/2:ℝ)<1))
  let P:=fun i=>if p i∈Ioo (1/2:ℝ) 1 then p i else (3/4:ℝ)
  have Pgood i:P i∈Ioo (1/2:ℝ) 1:=by dsimp only [P];split_ifs with h;exact h; constructor <;> norm_num
  have eq:∀ᶠ j in atTop,P j=p j:=(pleft.and pright).mono (fun i H=>if_pos ⟨H.2,H.1⟩)
  obtain ⟨m,t⟩:=ineq d P hd Pgood (pt.congr' (eq.mono fun _ e=>e.symm))
  refine ⟨m.congr' (eq.mono fun i E=>by dsimp only;rw [E]),?_⟩
  intro c c0 cd
  have dc:Tendsto (fun j=>(1-P j)*(d j:ℝ)) atTop (𝓝 c):=
    cd.congr' (eq.mono fun i E=>by dsimp only;rw [E])
  exact (t c c0 dc).congr' (eq.mono fun i E=>by dsimp only;rw [E])
end GS
