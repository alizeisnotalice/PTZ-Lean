import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1700 : blockSum 1700 10 = 4008989 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1710 : blockSum 1710 10 = 4220426 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1720 : blockSum 1720 10 = 4433933 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1730 : blockSum 1730 10 = 4635348 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1740 : blockSum 1740 10 = 4827010 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1750 : blockSum 1750 10 = 5018751 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1760 : blockSum 1760 10 = 5197557 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1770 : blockSum 1770 10 = 5375381 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1780 : blockSum 1780 10 = 5544587 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1790 : blockSum 1790 10 = 5709510 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1700 : blockSum 1700 100 = 48971492 := by
  have hs : blockSum 1700 100 = blockSum 1700 10 + blockSum 1710 10 + blockSum 1720 10 + blockSum 1730 10 + blockSum 1740 10 + blockSum 1750 10 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by
    calc
      blockSum 1700 100 = blockSum 1700 90 + blockSum 1790 10 := by rw [← blockSum_append 1700 90 10]
      _ = blockSum 1700 80 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 80 10]
      _ = blockSum 1700 70 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 70 10]
      _ = blockSum 1700 60 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 60 10]
      _ = blockSum 1700 50 + blockSum 1750 10 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 50 10]
      _ = blockSum 1700 40 + blockSum 1740 10 + blockSum 1750 10 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 40 10]
      _ = blockSum 1700 30 + blockSum 1730 10 + blockSum 1740 10 + blockSum 1750 10 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 30 10]
      _ = blockSum 1700 20 + blockSum 1720 10 + blockSum 1730 10 + blockSum 1740 10 + blockSum 1750 10 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 20 10]
      _ = blockSum 1700 10 + blockSum 1710 10 + blockSum 1720 10 + blockSum 1730 10 + blockSum 1740 10 + blockSum 1750 10 + blockSum 1760 10 + blockSum 1770 10 + blockSum 1780 10 + blockSum 1790 10 := by rw [← blockSum_append 1700 10 10]
  rw [hs,chunk_1700,chunk_1710,chunk_1720,chunk_1730,chunk_1740,chunk_1750,chunk_1760,chunk_1770,chunk_1780,chunk_1790]; norm_num

end AcuteSets.Certificate
