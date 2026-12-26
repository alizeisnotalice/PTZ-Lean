import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1300 : blockSum 1300 10 = 676498 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1310 : blockSum 1310 10 = 719768 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1320 : blockSum 1320 10 = 764034 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1330 : blockSum 1330 10 = 809256 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1340 : blockSum 1340 10 = 855396 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1350 : blockSum 1350 10 = 906377 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1360 : blockSum 1360 10 = 963280 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1370 : blockSum 1370 10 = 1021317 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1380 : blockSum 1380 10 = 1080401 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1390 : blockSum 1390 10 = 1140442 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1300 : blockSum 1300 100 = 8936769 := by
  have hs : blockSum 1300 100 = blockSum 1300 10 + blockSum 1310 10 + blockSum 1320 10 + blockSum 1330 10 + blockSum 1340 10 + blockSum 1350 10 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by
    calc
      blockSum 1300 100 = blockSum 1300 90 + blockSum 1390 10 := by rw [← blockSum_append 1300 90 10]
      _ = blockSum 1300 80 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 80 10]
      _ = blockSum 1300 70 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 70 10]
      _ = blockSum 1300 60 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 60 10]
      _ = blockSum 1300 50 + blockSum 1350 10 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 50 10]
      _ = blockSum 1300 40 + blockSum 1340 10 + blockSum 1350 10 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 40 10]
      _ = blockSum 1300 30 + blockSum 1330 10 + blockSum 1340 10 + blockSum 1350 10 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 30 10]
      _ = blockSum 1300 20 + blockSum 1320 10 + blockSum 1330 10 + blockSum 1340 10 + blockSum 1350 10 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 20 10]
      _ = blockSum 1300 10 + blockSum 1310 10 + blockSum 1320 10 + blockSum 1330 10 + blockSum 1340 10 + blockSum 1350 10 + blockSum 1360 10 + blockSum 1370 10 + blockSum 1380 10 + blockSum 1390 10 := by rw [← blockSum_append 1300 10 10]
  rw [hs,chunk_1300,chunk_1310,chunk_1320,chunk_1330,chunk_1340,chunk_1350,chunk_1360,chunk_1370,chunk_1380,chunk_1390]; norm_num

end AcuteSets.Certificate
