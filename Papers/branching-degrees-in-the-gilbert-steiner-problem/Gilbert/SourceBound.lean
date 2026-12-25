import Gilbert.UpperConsequences
import Gilbert.Conservation
noncomputable section
namespace GS
namespace Network
variable {d : ℕ} (G : Network d)
theorem source_outgoing_degree {p : ℝ} (hp : 0<p) (opt : G.IsOptimal p) {z : Space d}
    (hz : G.IsOnlySource z) : G.degree z = (Finset.univ.filter fun j => G.tail j=z).card := by
  classical
  unfold degree
  apply congrArg Finset.card
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact or_iff_left (G.source_no_incoming hp opt hz j)
end Network

theorem restricted_source_upper {d : ℕ} {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    {H : ℕ} {R : ℝ} (hR : 1≤R) {n : ℕ} (hn : n ∈ sourceDegrees d p (some H) (some R)) :
    (n:ℝ) ≤ (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p := by
  obtain ⟨G,z,opt,source,restr,num⟩ := hn
  have eq := G.source_outgoing_degree (by linarith : 0<p) opt source
  have s : (Finset.univ.filter fun j => G.tail j=z).card = n := eq.symm.trans num
  simpa only [s] using G.outgoing_count_limits hp hp' hd opt z hR restr
end GS
