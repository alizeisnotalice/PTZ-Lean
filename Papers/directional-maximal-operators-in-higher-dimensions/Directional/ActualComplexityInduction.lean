import Directional.ActualComplexityHelpers
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- A bound at one stage of the three-parameter recursion: ambient
dimension d, number k of independent forms, old slice cost b and sum of
depth-plus-one ranks s. The bound is uniform over all forms and sets. -/
def PartialComplexityBound (d R k b s C:ℕ)(η:ℝ):Prop:=
  ∀ (S:Set (EVec d))(h:Fin k→Form (EVec d)),Submodule.span ℝ S=⊤→
    adaptiveWeight η S≤(R:ℕ∞)→LinearIndependent ℝ h→(∀ i u,u∈S→h i u≠0)→
    allPairSlices h S b → rankSum h η S≤s → Complexity d C S

theorem partial_complexity_induction (hd:2≤d){η:ℝ}(hη:0<η)
    (R Bproper:ℕ)
    (hProper:∀ S:Set (EVec d),Submodule.span ℝ S≠⊤→adaptiveWeight η S≤(R:ℕ∞) → Complexity d Bproper S)
    (hBU:∀ k<d,OddSphereZero d k):
    ∀ a k:ℕ,a+k=d→0<k→∀ b s:ℕ,∃ C:ℕ,PartialComplexityBound d R k b s C η:=by
  classical
  intro a
  induction a using Nat.strong_induction_on with
  | h a ihA=>
    intro k hak hk b s
    by_cases ha:a=0
    · have he:k=d:=by omega
      subst k
      exact ⟨b+1,fun S h _ _ hli hn hOld _=>complexity_full_coordinates hd h hli S hn hOld⟩
    · have hkd:k<d:=by omega
      induction s using Nat.strong_induction_on with
      | h s ihS=>
        have hSmallPkg:∃ B:ℕ,Bproper≤B∧
            ∀ (S:Set (EVec d))(h:Fin k→Form (EVec d)),
              adaptiveWeight η S≤(R:ℕ∞)→LinearIndependent ℝ h→(∀ i u,u∈S→h i u≠0)→
              allPairSlices h S b → rankSum h η S≤s→
              ∀ U⊆S,rankSmall h η S U → Complexity d B U:=by
          by_cases hs:s=0
          · refine ⟨Bproper,le_rfl,?_⟩
            intro S h hR hl hn hOld hsum U hU hu
            rcases hu with hspan|hdrop
            · exact hProper U hspan ((adaptiveWeight_mono hU).trans hR)
            · exfalso
              have H:=rankSum_strict h η hU (fun i=>rank_finite_of_bound η S hR (h i)) hdrop
              omega
          · obtain ⟨B0,hB0⟩:=ihS (s-1) (by omega)
            refine ⟨max Bproper B0,le_max_left ..,?_⟩
            intro S h hR hli hn hOld hsum U hU hu
            have hUR:adaptiveWeight η U≤(R:ℕ∞):=(adaptiveWeight_mono hU).trans hR
            by_cases hspan:Submodule.span ℝ U=⊤
            · have hdrop:∃ i,treeWeight (h i) η U<treeWeight (h i) η S:=hu.resolve_left (fun hn=>hn hspan)
              have H:=rankSum_strict h η hU (fun i=>rank_finite_of_bound η S hR (h i)) hdrop
              have hsum':rankSum h η U≤s-1:=by omega
              exact complexity_mono_cost (hB0 U h hspan hUR hli (fun i u hu=>hn i u (hU hu))
                (allPairSlices_hereditary h hU hOld) hsum') (le_max_right ..)
            · exact complexity_mono_cost (hProper U hspan hUR) (le_max_left ..)
        obtain ⟨B,hBp,hB⟩:=hSmallPkg
        let N:=selectionCells η+selectionCells η
        let Cnew:=B+N
        let b':=max b Cnew
        obtain ⟨Cnext,hNext⟩:=ihA (a-1) (by omega) (k+1) (by omega) (by omega) b' ((k+1)*R)
        let Cdep:=max (b+(2*k+2)) Cnew+k*k+2*k+1
        let Cind:=max Bproper Cnext+1
        refine ⟨max Cdep Cind,?_⟩
        intro S h hspan hR hli hn hOld hsum
        have hSn:=full_span_nonempty (show 0<d by omega) hspan
        obtain ⟨g,hg,hSel⟩:=rank_reduction_of_oddZero h hη S hspan hSn hn
          (fun i=>rank_finite_of_bound η S hR (h i)) (hBU k hkd)
        have hNew:allNewAnnuli h g S Cnew:=by
          intro i r hr
          obtain ⟨F,hcov,hSmall⟩:=hSel i r hr
          exact complexity_finite_cover N F (fun j=>hB S h hR hli hn hOld hsum (F j) (hSmall j).1 (hSmall j).2) hcov
        by_cases hdep:g∈Submodule.span ℝ (range h)
        · exact complexity_mono_cost (actual_dependent_cover h g hk hg hdep S hn b Cnew hOld hNew) (le_max_left ..)
        · let U:Set (EVec d):={u∈S|g u≠0}
          let Z:Set (EVec d):={u∈S|g u=0}
          have hU:U⊆S:=fun _ hu=>hu.1
          have hZ:Z⊆S:=fun _ hu=>hu.1
          have hZR:adaptiveWeight η Z≤(R:ℕ∞):=(adaptiveWeight_mono hZ).trans hR
          have hUR:adaptiveWeight η U≤(R:ℕ∞):=(adaptiveWeight_mono hU).trans hR
          have hZc:Complexity d Bproper Z:=hProper Z (zero_set_proper_span g hg S) hZR
          let hnew:Fin (k+1)→Form (EVec d):=Fin.snoc h g
          have hHli:LinearIndependent ℝ hnew:=linearIndependent_fin_snoc.mpr ⟨hli,hdep⟩
          have hHn:∀ i u,u∈U→hnew i u≠0:=by
            intro i
            refine Fin.lastCases ?_ ?_ i
            · intro u hu;change ((Fin.snoc h g:Fin (k+1)→Form (EVec d)) (Fin.last k)) u≠0;rw [Fin.snoc_last];exact hu.2
            · intro i u hu;change ((Fin.snoc h g:Fin (k+1)→Form (EVec d)) i.castSucc) u≠0;rw [Fin.snoc_castSucc];exact hn i u hu.1
          have hPair:allPairSlices hnew U b':=
            allPairSlices_hereditary _ hU (allPairSlices_snoc h g S hOld hNew)
          have hUc:Complexity d (max Bproper Cnext) U:=by
            by_cases hUsp:Submodule.span ℝ U=⊤
            · exact complexity_mono_cost (hNext U hnew hUsp hUR hHli hHn hPair
                (rankSum_bound hnew η U hUR)) (le_max_right ..)
            · exact complexity_mono_cost (hProper U hUsp hUR) (le_max_left ..)
          have hSU:S=Z∪U:=by
            ext u;constructor
            · intro hu;by_cases he:g u=0
              · exact Or.inl ⟨hu,he⟩
              · exact Or.inr ⟨hu,he⟩
            · rintro (hu|hu);exact hu.1;exact hu.1
          rw [hSU]
          exact complexity_mono_cost (Complexity.union (complexity_mono_cost hZc (le_max_left ..)) hUc) (le_max_right ..)

/-- Full structural proposition, once the exact odd-zero principle has
been proved for every target dimension below ambient. The recursive
uniform constant is built before choosing a direction family. -/
theorem actual_complexity_of_oddZero {η:ℝ}(hη:0<η)(R:ℕ)
    (hBU:∀ d k:ℕ,k<d→OddSphereZero d k):
    ∀ d:ℕ,∃ C:ℕ,∀ S:Set (EVec d),adaptiveWeight η S≤(R:ℕ∞) → Complexity d C S:=by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih=>
    by_cases hd:d≤1
    · exact ⟨0,fun S _=>complexity_ambient_small d 0 hd S⟩
    have hd2:2≤d:=by omega
    have hPkg:∀ m:Fin d,∃ C:ℕ,∀ S:Set (EVec m.val),adaptiveWeight η S≤(R:ℕ∞) → Complexity m.val C S:=fun m=>ih m.val m.isLt
    choose C hC using hPkg
    let B:=Finset.univ.sup C
    have hSmall:∀ m<d,∀ S:Set (EVec m),adaptiveWeight η S≤(R:ℕ∞) → Complexity m B S:=by
      intro m hm S hS
      exact complexity_mono_cost (hC ⟨m,hm⟩ S hS) (Finset.le_sup (f:=C) (Finset.mem_univ _))
    have hProper:∀ S:Set (EVec d),Submodule.span ℝ S≠⊤→adaptiveWeight η S≤(R:ℕ∞) → Complexity d B S:=
      fun S hs hR=>complexity_proper_span hSmall hR hs
    obtain ⟨C1,hC1⟩:=partial_complexity_induction hd2 hη R B hProper (hBU d) (d-1) 1 (by omega) (by omega) 0 R
    refine ⟨max B C1+1,?_⟩
    intro S hR
    by_cases hsp:Submodule.span ℝ S=⊤
    · let g:Form (EVec d):=coordForm ⟨0,by omega⟩
      have hg:g≠0:=by
        intro he
        have H:=LinearMap.congr_fun he (EuclideanSpace.single (⟨0,by omega⟩:Fin d) (1:ℝ))
        change (EuclideanSpace.single (⟨0,by omega⟩:Fin d) (1:ℝ)) ⟨0,by omega⟩=0 at H
        simp [EuclideanSpace.single_apply] at H
      let h:Fin 1→Form (EVec d):=fun _=>g
      have hli:LinearIndependent ℝ h:=(linearIndependent_unique_iff h).mpr hg
      let U:Set (EVec d):={u∈S|g u≠0}
      let Z:Set (EVec d):={u∈S|g u=0}
      have hU:U⊆S:=fun _ hu=>hu.1
      have hZ:Z⊆S:=fun _ hu=>hu.1
      have hUR:adaptiveWeight η U≤(R:ℕ∞):=(adaptiveWeight_mono hU).trans hR
      have hZR:adaptiveWeight η Z≤(R:ℕ∞):=(adaptiveWeight_mono hZ).trans hR
      have hZc:Complexity d B Z:=hProper Z (zero_set_proper_span g hg S) hZR
      have hn:∀ i u,u∈U→h i u≠0:=fun _ u hu=>hu.2
      have hOld:allPairSlices h U 0:=fun i j hij=>False.elim (hij (Subsingleton.elim _ _))
      have hUc:Complexity d (max B C1) U:=by
        by_cases hUsp:Submodule.span ℝ U=⊤
        · exact complexity_mono_cost (hC1 U h hUsp hUR hli hn hOld (by simpa using rankSum_bound h η U hUR)) (le_max_right ..)
        · exact complexity_mono_cost (hProper U hUsp hUR) (le_max_left ..)
      have he:S=Z∪U:=by
        ext u;constructor
        · intro hu;by_cases h:g u=0
          · exact Or.inl ⟨hu,h⟩
          · exact Or.inr ⟨hu,h⟩
        · rintro (hu|hu);exact hu.1;exact hu.1
      rw [he]
      exact Complexity.union (complexity_mono_cost hZc (le_max_left ..)) hUc
    · exact complexity_mono_cost (hProper S hsp hR) (by omega)
end
end Directional
