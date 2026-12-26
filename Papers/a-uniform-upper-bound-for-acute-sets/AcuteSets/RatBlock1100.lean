import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1100 : blockSum 1100 10 = 71597 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1110 : blockSum 1110 10 = 86747 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1120 : blockSum 1120 10 = 105010 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1130 : blockSum 1130 10 = 124878 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1140 : blockSum 1140 10 = 146312 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1150 : blockSum 1150 10 = 169285 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1160 : blockSum 1160 10 = 193758 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1170 : blockSum 1170 10 = 219702 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1180 : blockSum 1180 10 = 247079 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1190 : blockSum 1190 10 = 275863 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1100 : blockSum 1100 100 = 1640231 := by
  have hs : blockSum 1100 100 = blockSum 1100 10 + blockSum 1110 10 + blockSum 1120 10 + blockSum 1130 10 + blockSum 1140 10 + blockSum 1150 10 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by
    calc
      blockSum 1100 100 = blockSum 1100 90 + blockSum 1190 10 := by rw [← blockSum_append 1100 90 10]
      _ = blockSum 1100 80 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 80 10]
      _ = blockSum 1100 70 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 70 10]
      _ = blockSum 1100 60 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 60 10]
      _ = blockSum 1100 50 + blockSum 1150 10 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 50 10]
      _ = blockSum 1100 40 + blockSum 1140 10 + blockSum 1150 10 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 40 10]
      _ = blockSum 1100 30 + blockSum 1130 10 + blockSum 1140 10 + blockSum 1150 10 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 30 10]
      _ = blockSum 1100 20 + blockSum 1120 10 + blockSum 1130 10 + blockSum 1140 10 + blockSum 1150 10 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 20 10]
      _ = blockSum 1100 10 + blockSum 1110 10 + blockSum 1120 10 + blockSum 1130 10 + blockSum 1140 10 + blockSum 1150 10 + blockSum 1160 10 + blockSum 1170 10 + blockSum 1180 10 + blockSum 1190 10 := by rw [← blockSum_append 1100 10 10]
  rw [hs,chunk_1100,chunk_1110,chunk_1120,chunk_1130,chunk_1140,chunk_1150,chunk_1160,chunk_1170,chunk_1180,chunk_1190]; norm_num

end AcuteSets.Certificate
