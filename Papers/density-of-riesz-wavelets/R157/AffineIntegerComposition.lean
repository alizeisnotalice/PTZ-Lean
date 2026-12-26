import R157.ActualIntegerTorus
import R157.SpatialFourierCovariance
namespace R157
open MeasureTheory Filter Function
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}
lemma actualAffine_quasi (A:Aut (d+1))(i:ℤ)(k:ZVec (d+1)):
    QuasiMeasurePreserving (fun x:X (d+1)=>(A^i) x+latticeVec k) volume volume:=
  (measurePreserving_add_right volume (latticeVec k)).quasiMeasurePreserving.comp (dilation_quasi (A^i))

lemma integer_affine_point (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(i:ℤ)(j:ℕ)(k n:ZVec (d+1))(x:X (d+1)):
    (A^(j:ℤ)) ((A^i) x+latticeVec k)+latticeVec n=
      (A^(i+(j:ℤ))) x+latticeVec (((integerFreq M)^[j]) k+n):=by
  rw [map_add,latticeVec_add,integerFreq_iterate_lattice A M hA]
  have hMul:(A^(j:ℤ))*(A^i)=A^(i+(j:ℤ)):=by rw [←zpow_add,show (j:ℤ)+i=i+j by omega]
  rw [←aut_mul_apply,hMul,add_assoc,zpow_natCast]
lemma integer_affine_amp (A:Aut (d+1))(i:ℤ)(j:ℕ):
    (Real.sqrt ((detAbs A)^i):ℂ)*(Real.sqrt ((detAbs A)^(j:ℤ)):ℂ)=
      (Real.sqrt ((detAbs A)^(i+(j:ℤ))):ℂ):=by
  rw [←Complex.ofReal_mul,zpow_add₀ (detAbs_pos A).ne',Real.sqrt_mul (zpow_nonneg (detAbs_pos A).le _)]

/-- Exact physical group law with integer translation indices. The
plus-translation relabeling has identical A^j k+n group law as source. -/
theorem integer_affine_composition (A:Aut (d+1))(M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)
    (hA:IntegerCompatible A M)(i:ℤ)(j:ℕ)(k n:ZVec (d+1))(f:FreqL2 (d+1)):
    actualSpatialAffine A i k (actualSpatialAffine A (j:ℤ) n f)=
      actualSpatialAffine A (i+(j:ℤ)) (((integerFreq M)^[j]) k+n) f:=by
  apply Lp.ext
  have h1:=actualSpatialAffine_ae A i k (actualSpatialAffine A (j:ℤ) n f)
  have h2:=(actualAffine_quasi A i k).ae_eq (actualSpatialAffine_ae A (j:ℤ) n f)
  have h3:=actualSpatialAffine_ae A (i+(j:ℤ)) (((integerFreq M)^[j]) k+n) f
  filter_upwards [h1,h2,h3] with x h1 h2 h3
  simp only [Function.comp_apply] at h2
  rw [h1,h2,h3]
  rw [integer_affine_point A M hA i j k n x,←mul_assoc,integer_affine_amp]
end
end R157
