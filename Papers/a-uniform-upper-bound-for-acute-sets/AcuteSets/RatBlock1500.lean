import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1500 : blockSum 1500 10 = 1838657 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1510 : blockSum 1510 10 = 1903413 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1520 : blockSum 1520 10 = 1968078 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1530 : blockSum 1530 10 = 2032595 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1540 : blockSum 1540 10 = 2096913 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1550 : blockSum 1550 10 = 2160984 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1560 : blockSum 1560 10 = 2224766 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1570 : blockSum 1570 10 = 2288218 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1580 : blockSum 1580 10 = 2351302 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1590 : blockSum 1590 10 = 2413988 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1500 : blockSum 1500 100 = 21278914 := by
  have hs : blockSum 1500 100 = blockSum 1500 10 + blockSum 1510 10 + blockSum 1520 10 + blockSum 1530 10 + blockSum 1540 10 + blockSum 1550 10 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by
    calc
      blockSum 1500 100 = blockSum 1500 90 + blockSum 1590 10 := by rw [← blockSum_append 1500 90 10]
      _ = blockSum 1500 80 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 80 10]
      _ = blockSum 1500 70 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 70 10]
      _ = blockSum 1500 60 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 60 10]
      _ = blockSum 1500 50 + blockSum 1550 10 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 50 10]
      _ = blockSum 1500 40 + blockSum 1540 10 + blockSum 1550 10 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 40 10]
      _ = blockSum 1500 30 + blockSum 1530 10 + blockSum 1540 10 + blockSum 1550 10 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 30 10]
      _ = blockSum 1500 20 + blockSum 1520 10 + blockSum 1530 10 + blockSum 1540 10 + blockSum 1550 10 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 20 10]
      _ = blockSum 1500 10 + blockSum 1510 10 + blockSum 1520 10 + blockSum 1530 10 + blockSum 1540 10 + blockSum 1550 10 + blockSum 1560 10 + blockSum 1570 10 + blockSum 1580 10 + blockSum 1590 10 := by rw [← blockSum_append 1500 10 10]
  rw [hs,chunk_1500,chunk_1510,chunk_1520,chunk_1530,chunk_1540,chunk_1550,chunk_1560,chunk_1570,chunk_1580,chunk_1590]; norm_num

end AcuteSets.Certificate
