import AcuteSets.RatCore

namespace AcuteSets.Certificate

set_option maxHeartbeats 0 in
theorem chunk_1900 : blockSum 1900 10 = 7224645 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1910 : blockSum 1910 10 = 7340044 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1920 : blockSum 1920 10 = 7452192 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1930 : blockSum 1930 10 = 7561191 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1940 : blockSum 1940 10 = 7666943 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1950 : blockSum 1950 10 = 7769248 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1960 : blockSum 1960 10 = 7867642 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1970 : blockSum 1970 10 = 7961370 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1980 : blockSum 1980 10 = 8048841 := by
  rw [blockSum_raw]
  decide +kernel

set_option maxHeartbeats 0 in
theorem chunk_1990 : blockSum 1990 9 = 7310772 := by
  rw [blockSum_raw]
  decide +kernel

theorem block_1900 : blockSum 1900 99 = 76202888 := by
  have hs : blockSum 1900 99 = blockSum 1900 10 + blockSum 1910 10 + blockSum 1920 10 + blockSum 1930 10 + blockSum 1940 10 + blockSum 1950 10 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by
    calc
      blockSum 1900 99 = blockSum 1900 90 + blockSum 1990 9 := by rw [← blockSum_append 1900 90 9]
      _ = blockSum 1900 80 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 80 10]
      _ = blockSum 1900 70 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 70 10]
      _ = blockSum 1900 60 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 60 10]
      _ = blockSum 1900 50 + blockSum 1950 10 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 50 10]
      _ = blockSum 1900 40 + blockSum 1940 10 + blockSum 1950 10 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 40 10]
      _ = blockSum 1900 30 + blockSum 1930 10 + blockSum 1940 10 + blockSum 1950 10 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 30 10]
      _ = blockSum 1900 20 + blockSum 1920 10 + blockSum 1930 10 + blockSum 1940 10 + blockSum 1950 10 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 20 10]
      _ = blockSum 1900 10 + blockSum 1910 10 + blockSum 1920 10 + blockSum 1930 10 + blockSum 1940 10 + blockSum 1950 10 + blockSum 1960 10 + blockSum 1970 10 + blockSum 1980 10 + blockSum 1990 9 := by rw [← blockSum_append 1900 10 10]
  rw [hs,chunk_1900,chunk_1910,chunk_1920,chunk_1930,chunk_1940,chunk_1950,chunk_1960,chunk_1970,chunk_1980,chunk_1990]; norm_num

end AcuteSets.Certificate
