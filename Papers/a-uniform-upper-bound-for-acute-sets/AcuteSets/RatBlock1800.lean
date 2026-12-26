import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1800 : blockSum 1800 10 = 5868976 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1810 : blockSum 1810 10 = 6023666 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1820 : blockSum 1820 10 = 6173063 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1830 : blockSum 1830 10 = 6319169 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1840 : blockSum 1840 10 = 6459307 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1850 : blockSum 1850 10 = 6596585 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1860 : blockSum 1860 10 = 6729634 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1870 : blockSum 1870 10 = 6858424 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1880 : blockSum 1880 10 = 6983927 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1890 : blockSum 1890 10 = 7105977 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1800 : blockSum 1800 100 = 65118728 := by
  have hs : blockSum 1800 100 = blockSum 1800 10 + blockSum 1810 10 + blockSum 1820 10 + blockSum 1830 10 + blockSum 1840 10 + blockSum 1850 10 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by
    calc
      blockSum 1800 100 = blockSum 1800 90 + blockSum 1890 10 := by rw [← blockSum_append 1800 90 10]
      _ = blockSum 1800 80 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 80 10]
      _ = blockSum 1800 70 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 70 10]
      _ = blockSum 1800 60 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 60 10]
      _ = blockSum 1800 50 + blockSum 1850 10 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 50 10]
      _ = blockSum 1800 40 + blockSum 1840 10 + blockSum 1850 10 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 40 10]
      _ = blockSum 1800 30 + blockSum 1830 10 + blockSum 1840 10 + blockSum 1850 10 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 30 10]
      _ = blockSum 1800 20 + blockSum 1820 10 + blockSum 1830 10 + blockSum 1840 10 + blockSum 1850 10 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 20 10]
      _ = blockSum 1800 10 + blockSum 1810 10 + blockSum 1820 10 + blockSum 1830 10 + blockSum 1840 10 + blockSum 1850 10 + blockSum 1860 10 + blockSum 1870 10 + blockSum 1880 10 + blockSum 1890 10 := by rw [← blockSum_append 1800 10 10]
  rw [hs,chunk_1800,chunk_1810,chunk_1820,chunk_1830,chunk_1840,chunk_1850,chunk_1860,chunk_1870,chunk_1880,chunk_1890]; norm_num

end AcuteSets.Certificate
