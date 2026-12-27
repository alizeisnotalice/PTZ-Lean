import PlanarFourier.OSTRealSchwartzPairing
namespace PlanarFourier.OST
open MeasureTheory Set Real Complex Filter
open scoped Classical FourierTransform SchwartzMap RealInnerProductSpace ENNReal
noncomputable section

def tileFreqVector {ρ:TreeClass}(P:MultiTile ρ):TimeL2 := (tileFrequency P).toLp 2 volume
lemma tile_gram_frequency {ρ:TreeClass}(P Q:MultiTile ρ):
    inner ℂ (tileVector P) (tileVector Q)=inner ℂ (tileFreqVector P) (tileFreqVector Q):=
  real_inverse_inner (tileFrequency P) (tileFrequency Q)
lemma tileGram_zero_of_frequency_disjoint {ρ:TreeClass}(P Q:MultiTile ρ)
    (h:Disjoint (P.freq.dilate (11/10)) (Q.freq.dilate (11/10))):
    inner ℂ (tileVector P) (tileVector Q)=0:=by
  rw [tile_gram_frequency,L2.inner_def]
  have hP:=SchwartzMap.coeFn_toLp (tileFrequency P) 2 volume
  have hQ:=SchwartzMap.coeFn_toLp (tileFrequency Q) 2 volume
  have H:∀ᵐ ξ ∂(volume:Measure ℝ),inner ℂ (tileFreqVector P ξ) (tileFreqVector Q ξ)=0:=by
    filter_upwards [hP,hQ] with ξ hp hq
    change inner ℂ ((tileFrequency P).toLp 2 volume ξ) ((tileFrequency Q).toLp 2 volume ξ)=0
    rw [hp,hq]
    have hout(R:MultiTile ρ)(hn:ξ∉R.freq.dilate (11/10)):
        tileFrequency R ξ=0:=by
      have hh:(13/25:ℝ)*R.freq.len≤|ξ-R.freq.center|:=by
        by_contra hh
        have he:=abs_lt.mp (lt_of_not_ge hh)
        apply hn
        change R.freq.center-11/10*R.freq.len/2≤ξ∧ξ<R.freq.center+11/10*R.freq.len/2
        constructor<;>linarith [he.1,he.2,R.freq.len_pos]
      change tileFourier R ξ=0
      simp [tileFourier,tileRoot_outside R hh]
    by_cases hn:ξ∈P.freq.dilate (11/10)
    · rw [hout Q (fun hq'=>Set.disjoint_left.mp h hn hq'),inner_zero_right]
    · rw [hout P hn,inner_zero_left]
  rw [integral_congr_ae H,integral_zero]

end
end PlanarFourier.OST
