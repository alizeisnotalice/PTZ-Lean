import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1200 : blockSum 1200 10 = 306024 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1210 : blockSum 1210 10 = 337524 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1220 : blockSum 1220 10 = 370337 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1230 : blockSum 1230 10 = 404430 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1240 : blockSum 1240 10 = 439781 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1250 : blockSum 1250 10 = 476348 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1260 : blockSum 1260 10 = 514112 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1270 : blockSum 1270 10 = 553039 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1280 : blockSum 1280 10 = 593104 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1290 : blockSum 1290 10 = 634266 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1200 : blockSum 1200 100 = 4628965 := by
  have hs : blockSum 1200 100 = blockSum 1200 10 + blockSum 1210 10 + blockSum 1220 10 + blockSum 1230 10 + blockSum 1240 10 + blockSum 1250 10 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by
    calc
      blockSum 1200 100 = blockSum 1200 90 + blockSum 1290 10 := by rw [← blockSum_append 1200 90 10]
      _ = blockSum 1200 80 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 80 10]
      _ = blockSum 1200 70 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 70 10]
      _ = blockSum 1200 60 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 60 10]
      _ = blockSum 1200 50 + blockSum 1250 10 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 50 10]
      _ = blockSum 1200 40 + blockSum 1240 10 + blockSum 1250 10 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 40 10]
      _ = blockSum 1200 30 + blockSum 1230 10 + blockSum 1240 10 + blockSum 1250 10 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 30 10]
      _ = blockSum 1200 20 + blockSum 1220 10 + blockSum 1230 10 + blockSum 1240 10 + blockSum 1250 10 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 20 10]
      _ = blockSum 1200 10 + blockSum 1210 10 + blockSum 1220 10 + blockSum 1230 10 + blockSum 1240 10 + blockSum 1250 10 + blockSum 1260 10 + blockSum 1270 10 + blockSum 1280 10 + blockSum 1290 10 := by rw [← blockSum_append 1200 10 10]
  rw [hs,chunk_1200,chunk_1210,chunk_1220,chunk_1230,chunk_1240,chunk_1250,chunk_1260,chunk_1270,chunk_1280,chunk_1290]; norm_num

end AcuteSets.Certificate
