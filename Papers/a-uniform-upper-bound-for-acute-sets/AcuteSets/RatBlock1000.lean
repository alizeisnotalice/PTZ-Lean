import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1000 : blockSum 1000 10 = 195 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1010 : blockSum 1010 10 = 1513 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1020 : blockSum 1020 10 = 4197 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1030 : blockSum 1030 10 = 8219 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1040 : blockSum 1040 10 = 13551 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1050 : blockSum 1050 10 = 20166 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1060 : blockSum 1060 10 = 28038 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1070 : blockSum 1070 10 = 37143 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1080 : blockSum 1080 10 = 47454 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1090 : blockSum 1090 10 = 58946 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1000 : blockSum 1000 100 = 219422 := by
  have hs : blockSum 1000 100 = blockSum 1000 10 + blockSum 1010 10 + blockSum 1020 10 + blockSum 1030 10 + blockSum 1040 10 + blockSum 1050 10 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by
    calc
      blockSum 1000 100 = blockSum 1000 90 + blockSum 1090 10 := by rw [← blockSum_append 1000 90 10]
      _ = blockSum 1000 80 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 80 10]
      _ = blockSum 1000 70 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 70 10]
      _ = blockSum 1000 60 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 60 10]
      _ = blockSum 1000 50 + blockSum 1050 10 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 50 10]
      _ = blockSum 1000 40 + blockSum 1040 10 + blockSum 1050 10 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 40 10]
      _ = blockSum 1000 30 + blockSum 1030 10 + blockSum 1040 10 + blockSum 1050 10 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 30 10]
      _ = blockSum 1000 20 + blockSum 1020 10 + blockSum 1030 10 + blockSum 1040 10 + blockSum 1050 10 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 20 10]
      _ = blockSum 1000 10 + blockSum 1010 10 + blockSum 1020 10 + blockSum 1030 10 + blockSum 1040 10 + blockSum 1050 10 + blockSum 1060 10 + blockSum 1070 10 + blockSum 1080 10 + blockSum 1090 10 := by rw [← blockSum_append 1000 10 10]
  rw [hs,chunk_1000,chunk_1010,chunk_1020,chunk_1030,chunk_1040,chunk_1050,chunk_1060,chunk_1070,chunk_1080,chunk_1090]; norm_num

end AcuteSets.Certificate
