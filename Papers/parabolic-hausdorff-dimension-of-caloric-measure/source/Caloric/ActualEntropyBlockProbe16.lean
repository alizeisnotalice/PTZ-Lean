import Caloric.ActualEntropyBlockProbe
namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_probe_16 : ActualEntropyBlock 0 16 (1727573/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_const_OK.1 entropy_const_OK.2
    (s:=0) (len:=16) (E:=(1727573/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)
end Caloric.Actual
