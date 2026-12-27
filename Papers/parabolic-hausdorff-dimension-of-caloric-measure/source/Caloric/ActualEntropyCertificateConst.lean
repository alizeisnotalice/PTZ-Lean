import Caloric.ActualEntropyAggregate

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_const_OK : certSHiOK 12 (-1) ∧ certEtaHi<1 := by decide +kernel
end Caloric.Actual
