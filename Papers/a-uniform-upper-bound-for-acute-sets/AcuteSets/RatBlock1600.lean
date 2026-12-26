import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1600 : blockSum 1600 10 = 2476250 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1610 : blockSum 1610 10 = 2538054 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1620 : blockSum 1620 10 = 2599384 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1630 : blockSum 1630 10 = 2660210 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1640 : blockSum 1640 10 = 2720524 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1650 : blockSum 1650 10 = 2808296 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1660 : blockSum 1660 10 = 3053960 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1670 : blockSum 1670 10 = 3306806 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1680 : blockSum 1680 10 = 3542988 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1690 : blockSum 1690 10 = 3782706 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1600 : blockSum 1600 100 = 29489178 := by
  have hs : blockSum 1600 100 = blockSum 1600 10 + blockSum 1610 10 + blockSum 1620 10 + blockSum 1630 10 + blockSum 1640 10 + blockSum 1650 10 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by
    calc
      blockSum 1600 100 = blockSum 1600 90 + blockSum 1690 10 := by rw [← blockSum_append 1600 90 10]
      _ = blockSum 1600 80 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 80 10]
      _ = blockSum 1600 70 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 70 10]
      _ = blockSum 1600 60 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 60 10]
      _ = blockSum 1600 50 + blockSum 1650 10 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 50 10]
      _ = blockSum 1600 40 + blockSum 1640 10 + blockSum 1650 10 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 40 10]
      _ = blockSum 1600 30 + blockSum 1630 10 + blockSum 1640 10 + blockSum 1650 10 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 30 10]
      _ = blockSum 1600 20 + blockSum 1620 10 + blockSum 1630 10 + blockSum 1640 10 + blockSum 1650 10 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 20 10]
      _ = blockSum 1600 10 + blockSum 1610 10 + blockSum 1620 10 + blockSum 1630 10 + blockSum 1640 10 + blockSum 1650 10 + blockSum 1660 10 + blockSum 1670 10 + blockSum 1680 10 + blockSum 1690 10 := by rw [← blockSum_append 1600 10 10]
  rw [hs,chunk_1600,chunk_1610,chunk_1620,chunk_1630,chunk_1640,chunk_1650,chunk_1660,chunk_1670,chunk_1680,chunk_1690]; norm_num

end AcuteSets.Certificate
