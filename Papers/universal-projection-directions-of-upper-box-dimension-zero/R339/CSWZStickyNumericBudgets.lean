import R339.CSWZStickyBudgetGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def scaleMono (δ C a:ℝ):ℝ:=C*δ^a
lemma scaleMono_mul {δ:ℝ}(hδ:0 < δ)(C D a b:ℝ):
    scaleMono δ C a*scaleMono δ D b=scaleMono δ (C*D) (a+b):=by
  unfold scaleMono
  rw [Real.rpow_add hδ]
  ring
lemma scaleMono_div {δ:ℝ}(hδ:0 < δ)(C D a b:ℝ):
    scaleMono δ C a/scaleMono δ D b=scaleMono δ (C/D) (a-b):=by
  unfold scaleMono
  rw [Real.rpow_sub hδ]
  ring
lemma scaleMono_const_mul (δ C D a:ℝ):
    C*scaleMono δ D a=scaleMono δ (C*D) a:=by unfold scaleMono;ring
lemma scaleMono_const_div (δ C D a:ℝ):
    scaleMono δ C a/D=scaleMono δ (C/D) a:=by unfold scaleMono;ring

lemma scaleMono_eventually_lt {C D a b:ℝ}(hD:0 < D)(hGap:b < a):
    ∀ᶠ j:ℕ in atTop,scaleMono (dyScale j) C a < scaleMono (dyScale j) D b:=by
  have H:=((dyScale_pos_power_zero (sub_pos.mpr hGap)).const_mul C).eventually (gt_mem_nhds (by simpa using hD))
  filter_upwards [H] with j hj
  have hδ:=dyScale_pos j
  have HH:=mul_lt_mul_of_pos_right hj (Real.rpow_pos_of_pos hδ b)
  unfold scaleMono at *
  rwa [mul_assoc,←Real.rpow_add hδ,sub_add_cancel] at HH

/-- Exact, quantitative scalar budget absorption for the sticky ABC
contradiction. All constants stay fixed; all powers are literally
those supplied by the actual geometric receiver. -/
theorem sticky_numeric_eventually (k m:ℕ)(t σ ζ b η α χ K:ℝ)
    (hK:0 < K)(hα:0 ≤ α)(hχ:0 ≤ χ)(hA:t-σ+2*ζ+2*b < α)
    (hY:ζ+11*b+η*(m:ℝ) < χ/2)(hD:ζ+20*b < χ/2)(hG:2*ζ+13*b < χ/2):
    ∃J:ℕ,∀j ≥ J,
      let δ:=dyScale j
      let s:=dyScale (j-j/2)
      let c:=δ^(3*b)/32
      let D:=32*δ^(-9*b)
      let N:=K*δ^(-t/2-b)
      let U:=K*δ^(σ-ζ-t-b)
      let Bmicro:=K*δ^(t-σ/2-2*b)
      let Bcoarse:=K*δ^(t/2-b)
      let Amax:=K*δ^((σ-t)/2-ζ-b)
      let Ymax:=K*δ^(-σ/2)
      let Ynum:=K*δ^(-σ/2-η*(m:ℝ))
      let g:=c^2/(4*N*U*Bmicro)
      Amax ≤ s^(-α)∧Ynum ≤ s^(-χ)*(g/(2*Bcoarse))∧
      D*(2*Ymax*Bcoarse)/g ≤ s^(-χ)∧s^χ*Amax*Ymax ≤ g/(2*Bmicro)∧
      ((2*m+7:ℕ):ℝ)^k*Amax < s^(-χ)*(g/(2*Bmicro)/Ymax):=by
  have hAev:=scaleMono_eventually_lt (C:=K) (D:=1) (a:=(σ-t)/2-ζ-b) (b:=-α/2) (by norm_num) (by linarith)
  have hYev:=scaleMono_eventually_lt (C:=K) (D:=(1/(8192*K^4))) (a:=-σ/2-η*(m:ℝ)) (b:=-σ/2+ζ+11*b-χ/2) (by positivity) (by linarith)
  have hDev:=scaleMono_eventually_lt (C:=262144*K^5) (D:=1) (a:=-ζ-20*b) (b:=-χ/2) (by norm_num) (by linarith)
  have hGev:=scaleMono_eventually_lt (C:=K^2) (D:=1/(8192*K^4)) (a:=χ/2-t/2-ζ-b) (b:=-t/2+ζ+12*b) (by positivity) (by linarith)
  have hPev:=scaleMono_eventually_lt (C:=((2*m+7:ℕ):ℝ)^k*K) (D:=1/(8192*K^5))
    (a:=(σ-t)/2-ζ-b) (b:=(σ-t)/2+ζ+12*b-χ/2) (by positivity) (by linarith)
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hAev.and (hYev.and (hDev.and (hGev.and hPev))))
  refine ⟨J,?_⟩
  intro j hj
  let δ:=dyScale j
  let s:=dyScale (j-j/2)
  let c:=δ^(3*b)/32
  let D:=32*δ^(-9*b)
  let N:=K*δ^(-t/2-b)
  let U:=K*δ^(σ-ζ-t-b)
  let Bmicro:=K*δ^(t-σ/2-2*b)
  let Bcoarse:=K*δ^(t/2-b)
  let Amax:=K*δ^((σ-t)/2-ζ-b)
  let Ymax:=K*δ^(-σ/2)
  let Ynum:=K*δ^(-σ/2-η*(m:ℝ))
  let g:=c^2/(4*N*U*Bmicro)
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos (j-j/2)
  have hSqrt:s ≤ δ^(1/2:ℝ):=(sticky_half_scale j).2.2.2.2.2.1
  have hSa:δ^(-α/2) ≤ s^(-α):=by
    rw [show δ^(-α/2)=(δ^(1/2:ℝ))^(-α) by rw [←Real.rpow_mul hδ.le];congr 1;ring]
    exact Real.rpow_le_rpow_of_nonpos hs hSqrt (neg_nonpos.mpr hα)
  have hSχ:δ^(-χ/2) ≤ s^(-χ):=by
    rw [show δ^(-χ/2)=(δ^(1/2:ℝ))^(-χ) by rw [←Real.rpow_mul hδ.le];congr 1;ring]
    exact Real.rpow_le_rpow_of_nonpos hs hSqrt (neg_nonpos.mpr hχ)
  have hχS:s^χ ≤ δ^(χ/2):=by
    rw [show δ^(χ/2)=(δ^(1/2:ℝ))^χ by rw [←Real.rpow_mul hδ.le];congr 1;ring]
    exact Real.rpow_le_rpow hs.le hSqrt hχ
  have hc:c=scaleMono δ (1/32) (3*b):=by unfold c scaleMono;ring
  have hD':D=scaleMono δ 32 (-9*b):=rfl
  have hN':N=scaleMono δ K (-t/2-b):=rfl
  have hU':U=scaleMono δ K (σ-ζ-t-b):=rfl
  have hBm':Bmicro=scaleMono δ K (t-σ/2-2*b):=rfl
  have hBc':Bcoarse=scaleMono δ K (t/2-b):=rfl
  have hA':Amax=scaleMono δ K ((σ-t)/2-ζ-b):=rfl
  have hYm':Ymax=scaleMono δ K (-σ/2):=rfl
  have hYn':Ynum=scaleMono δ K (-σ/2-η*(m:ℝ)):=rfl
  have hg':g=scaleMono δ (1/(4096*K^3)) ((t-σ)/2+ζ+10*b):=by
    unfold g
    rw [show 4*N*U*Bmicro=4*(N*U*Bmicro) by ring,pow_two,hc,hN',hU',hBm',scaleMono_mul hδ,scaleMono_mul hδ,scaleMono_mul hδ,scaleMono_const_mul,scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hgY:g/(2*Bcoarse)=scaleMono δ (1/(8192*K^4)) (-σ/2+ζ+11*b):=by
    rw [hg',hBc',scaleMono_const_mul,scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hgG:g/(2*Bmicro)=scaleMono δ (1/(8192*K^4)) (-t/2+ζ+12*b):=by
    rw [hg',hBm',scaleMono_const_mul,scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hgA:g/(2*Bmicro)/Ymax=scaleMono δ (1/(8192*K^5)) ((σ-t)/2+ζ+12*b):=by
    rw [hgG,hYm',scaleMono_div hδ]
    congr 1
    · field_simp [hK.ne']  <;>  ring
    · ring
  have hAev':Amax < δ^(-α/2):=by rw [hA'];simpa [scaleMono,δ] using (hJ j hj).1
  have hYev':Ynum < δ^(-χ/2)*(g/(2*Bcoarse)):=by
    rw [hYn',hgY,show δ^(-χ/2)=scaleMono δ 1 (-χ/2) by simp [scaleMono],scaleMono_mul hδ,one_mul]
    convert (hJ j hj).2.1 using 1  <;>  try { unfold scaleMono; congr 2;ring }
  have hDev':D*(2*Ymax*Bcoarse)/g < δ^(-χ/2):=by
    rw [show 2*Ymax*Bcoarse=2*(Ymax*Bcoarse) by ring,hD',hYm',hBc',hg',scaleMono_mul hδ,scaleMono_const_mul,scaleMono_mul hδ,scaleMono_div hδ]
    have H1:32*(2*(K*K))/(1/(4096*K^3))=262144*K^5:=by field_simp [hK.ne']  <;>  ring
    rw [H1]
    convert (hJ j hj).2.2.1 using 1  <;>  try { unfold scaleMono;congr 2;ring }
  have hGev':δ^(χ/2)*Amax*Ymax < g/(2*Bmicro):=by
    rw [hA',hYm',hgG,show δ^(χ/2)=scaleMono δ 1 (χ/2) by simp [scaleMono],scaleMono_mul hδ,scaleMono_mul hδ,one_mul]
    rw [show K*K=K^2 by ring,show χ/2+((σ-t)/2-ζ-b)+ -σ/2=χ/2-t/2-ζ-b by ring]
    exact (hJ j hj).2.2.2.1
  have hPev':((2*m+7:ℕ):ℝ)^k*Amax < δ^(-χ/2)*(g/(2*Bmicro)/Ymax):=by
    rw [hA',hgA,scaleMono_const_mul,show δ^(-χ/2)=scaleMono δ 1 (-χ/2) by simp [scaleMono],scaleMono_mul hδ,one_mul]
    convert (hJ j hj).2.2.2.2 using 1  <;>  try { unfold scaleMono;congr 2;ring }
  refine ⟨hAev'.le.trans hSa,?_,hDev'.le.trans hSχ,?_,?_⟩
  · exact hYev'.le.trans (mul_le_mul_of_nonneg_right hSχ (by unfold g c N U Bmicro Bcoarse;positivity))
  · exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hχS (by positivity)) (by positivity)).trans hGev'.le
  · exact hPev'.trans_le (mul_le_mul_of_nonneg_right hSχ (by unfold g c N U Bmicro Ymax;positivity))

end
end R339.CSWZ
