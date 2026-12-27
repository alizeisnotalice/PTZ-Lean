import Caloric.ActualEntropyAggregate

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_const_OK : certSHiOK 12 (-1) ∧ certEtaHi<1 := by decide +kernel
theorem entropy_block_0 : ActualEntropyBlock 0 1 (54057/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_const_OK.1 entropy_const_OK.2
    (s:=0) (len:=1) (E:=(54057/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)


end Caloric.Actual
