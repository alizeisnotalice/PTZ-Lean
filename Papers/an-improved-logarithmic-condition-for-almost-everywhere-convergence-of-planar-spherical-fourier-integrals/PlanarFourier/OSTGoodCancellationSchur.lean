import PlanarFourier.OSTGoodCancellation
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Complex
open scoped Classical ENNReal BigOperators
noncomputable section

def cancellationCoefficient {ρ:TreeClass}(P:MultiTile ρ)(T:TreeTop)(R:Finset Dyadic)(g:ℝ→ℂ):ℂ:=
  ∑ J∈R,∫ x in J.cell,star (demodPacket P T.freq x)*stoppedRemainder J g x

lemma cancellation_weight_square (I J:Dyadic):
    ((J.len/I.len)^2*packetWeight 12 I.len I.center J.center)^2=
      ((J.len/I.len)*packetWeight 4 I.len I.center J.center)*
      ((J.len/I.len)^3*packetWeight 20 I.len I.center J.center):=by
  let t:=1+|J.center-I.center|/I.len
  have ht:0<t:=add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (abs_nonneg _) I.len_pos.le)
  unfold packetWeight
  change ((J.len/I.len)^2*(t^12)⁻¹)^2 =
      (J.len/I.len*(t^4)⁻¹)*((J.len/I.len)^3*(t^20)⁻¹)
  field_simp [ht.ne',I.len_ne_zero]
  ring

/-- Actual mean-zero error of the stopped-cell averaging step:
summing over *all* tree packets is bounded by the total length of
the disjoint stop cells. All powers are retained before Schur. -/
theorem actual_cancellation_schur :
    ∃ C:ℝ,0<C∧∀ρ:TreeClass,∀S A:Finset (MultiTile ρ),
      separated S→A⊆S→∀T:TreeTop,(∀ P∈A,lOverlaps P T)→
      ∀R:Finset Dyadic,(R:Set Dyadic).PairwiseDisjoint Dyadic.cell→
      (∀ J∈R,noTileFive A J)→∀g:ℝ→ℂ,(∀ J∈R,IntegrableOn g J.cell)→
      ∀B:ℝ,0≤B→(∀ J∈R,(∫ x in J.cell,‖g x‖)≤B*J.len)→
      ∑ P∈A,‖cancellationCoefficient P T R g‖^2≤C*B^2*(∑ J∈R,J.len):=by
  obtain ⟨K,hK,HK⟩:=good_cell_cancellation
  let C:=1+K^2*8192*128*pSeriesConst 4
  have hC:0<C:=by unfold C;have h:=pSeriesConst_nonneg 4;positivity
  refine ⟨C,hC,fun ρ S A hS hA T hO R hDis hStop g hg B hB hMass=>?_⟩
  let u (P:MultiTile ρ)(J:Dyadic):ℝ:=(J.len/P.time.len)*packetWeight 4 P.time.len P.time.center J.center
  let v (P:MultiTile ρ)(J:Dyadic):ℝ:=(J.len/P.time.len)^3*packetWeight 20 P.time.len P.time.center J.center
  let w (P:MultiTile ρ)(J:Dyadic):ℝ:=(J.len/P.time.len)^2*packetWeight 12 P.time.len P.time.center J.center
  have hu(P:MultiTile ρ)(J:Dyadic):0≤u P J:=by unfold u;exact mul_nonneg (div_nonneg J.len_pos.le P.time.len_pos.le) (packetWeight_nonneg _ P.time.len_pos _ _)
  have hv(P:MultiTile ρ)(J:Dyadic):0≤v P J:=by unfold v;exact mul_nonneg (pow_nonneg (div_nonneg J.len_pos.le P.time.len_pos.le) _) (packetWeight_nonneg _ P.time.len_pos _ _)
  have hw(P:MultiTile ρ)(J:Dyadic):0≤w P J:=by unfold w;exact mul_nonneg (sq_nonneg _) (packetWeight_nonneg _ P.time.len_pos _ _)
  have hcoeff(P:MultiTile ρ)(hP:P∈A):
      ‖cancellationCoefficient P T R g‖^2≤K^2*B^2*8192*
        (P.time.len*(∑ J∈R,v P J)):=by
    have hterm(J:Dyadic)(hJ:J∈R):
        ‖∫ x in J.cell,star (demodPacket P T.freq x)*stoppedRemainder J g x‖≤K*B*Real.sqrt P.time.len*w P J:=by
      refine (HK ρ A P hP T (hO P hP) J (hStop J hJ) g (hg J hJ) B hB (hMass J hJ)).trans_eq ?_
      unfold w
      have hs:=Real.sq_sqrt P.time.len_pos.le
      have hsp:=Real.sqrt_pos.mpr P.time.len_pos
      field_simp [P.time.len_ne_zero,hsp.ne']
      calc
        _=K*B*J.len^2*packetWeight 12 P.time.len P.time.center J.center*P.time.len*P.time.len:=by ring
        _=K*B*J.len^2*packetWeight 12 P.time.len P.time.center J.center*(Real.sqrt P.time.len)^2*P.time.len:=by rw [hs]
        _=_:=by ring
    have hnorm:‖cancellationCoefficient P T R g‖≤K*B*Real.sqrt P.time.len*(∑ J∈R,w P J):=by
      unfold cancellationCoefficient
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact sum_le_sum hterm
    have hs:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt P.time.len_pos.le] at hs
    have hCS: (∑ J∈R,w P J)^2≤(∑ J∈R,u P J)*(∑ J∈R,v P J):=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul R (fun J _=>hu P J) (fun J _=>hv P J)
        (fun J _=>cancellation_weight_square P.time J)
    have hRow:∑ J∈R,u P J≤8192:=good_weight_row hP R hDis hStop
    have hh:=hCS.trans (mul_le_mul_of_nonneg_right hRow (sum_nonneg (fun J _=>hv P J)))
    refine hs.trans ((mul_le_mul_of_nonneg_left hh (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) P.time.len_pos.le)).trans_eq ?_)
    ring
  have hCol(J:Dyadic)(hJ:J∈R):
      ∑ P∈A,P.time.len*v P J≤128*pSeriesConst 4*J.len:=by
    have h:=good_weight_column hS hA T hO J (hStop J hJ)
    refine le_trans ?_ h
    apply sum_le_sum
    intro P hP
    unfold v
    apply le_of_eq
    field_simp [P.time.len_ne_zero]
    ring
  calc
    _≤∑ P∈A,K^2*B^2*8192*(P.time.len*(∑ J∈R,v P J)):=sum_le_sum hcoeff
    _=K^2*B^2*8192*(∑ J∈R,∑ P∈A,P.time.len*v P J):=by
      rw [←Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _≤K^2*B^2*8192*(∑ J∈R,128*pSeriesConst 4*J.len):=
      mul_le_mul_of_nonneg_left (sum_le_sum hCol) (by positivity)
    _≤_:=by
      rw [←Finset.mul_sum]
      have he:K^2*B^2*8192*(128*pSeriesConst 4*(∑ J∈R,J.len))=
          (K^2*8192*128*pSeriesConst 4)*B^2*(∑ J∈R,J.len):=by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by unfold C;linarith) (sq_nonneg _))
        (sum_nonneg (fun J _=>J.len_pos.le))

end
end PlanarFourier.OST
