import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1400 : blockSum 1400 10 = 1201356 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1410 : blockSum 1410 10 = 1263047 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1420 : blockSum 1420 10 = 1325421 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1430 : blockSum 1430 10 = 1388392 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1440 : blockSum 1440 10 = 1451867 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1450 : blockSum 1450 10 = 1515759 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1460 : blockSum 1460 10 = 1579984 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1470 : blockSum 1470 10 = 1644462 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1480 : blockSum 1480 10 = 1709116 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1490 : blockSum 1490 10 = 1773871 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1400 : blockSum 1400 100 = 14853275 := by
  have hs : blockSum 1400 100 = blockSum 1400 10 + blockSum 1410 10 + blockSum 1420 10 + blockSum 1430 10 + blockSum 1440 10 + blockSum 1450 10 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by
    calc
      blockSum 1400 100 = blockSum 1400 90 + blockSum 1490 10 := by rw [← blockSum_append 1400 90 10]
      _ = blockSum 1400 80 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 80 10]
      _ = blockSum 1400 70 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 70 10]
      _ = blockSum 1400 60 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 60 10]
      _ = blockSum 1400 50 + blockSum 1450 10 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 50 10]
      _ = blockSum 1400 40 + blockSum 1440 10 + blockSum 1450 10 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 40 10]
      _ = blockSum 1400 30 + blockSum 1430 10 + blockSum 1440 10 + blockSum 1450 10 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 30 10]
      _ = blockSum 1400 20 + blockSum 1420 10 + blockSum 1430 10 + blockSum 1440 10 + blockSum 1450 10 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 20 10]
      _ = blockSum 1400 10 + blockSum 1410 10 + blockSum 1420 10 + blockSum 1430 10 + blockSum 1440 10 + blockSum 1450 10 + blockSum 1460 10 + blockSum 1470 10 + blockSum 1480 10 + blockSum 1490 10 := by rw [← blockSum_append 1400 10 10]
  rw [hs,chunk_1400,chunk_1410,chunk_1420,chunk_1430,chunk_1440,chunk_1450,chunk_1460,chunk_1470,chunk_1480,chunk_1490]; norm_num

end AcuteSets.Certificate
