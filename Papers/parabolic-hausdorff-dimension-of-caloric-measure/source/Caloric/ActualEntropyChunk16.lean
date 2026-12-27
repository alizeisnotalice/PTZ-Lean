import Caloric.ActualEntropyChunk15

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2048 : ActualEntropyBlock 2048 2064 (20872103/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2048) (len:=16) (E:=(20872103/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2064 : ActualEntropyBlock 2064 2080 (10398721/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2064) (len:=16) (E:=(10398721/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2080 : ActualEntropyBlock 2048 2080 (8333909/200000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2048 entropy_full_block_2064 (by norm_num) (by norm_num)
theorem entropy_full_block_2080 : ActualEntropyBlock 2080 2096 (829/40000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2080) (len:=16) (E:=(829/40000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2096 : ActualEntropyBlock 2048 2096 (12478909/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2080 entropy_full_block_2080 (by norm_num) (by norm_num)
theorem entropy_full_block_2096 : ActualEntropyBlock 2096 2112 (20654649/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2096) (len:=16) (E:=(20654649/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2112 : ActualEntropyBlock 2048 2112 (41524597/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2096 entropy_full_block_2096 (by norm_num) (by norm_num)
theorem entropy_full_block_2112 : ActualEntropyBlock 2112 2128 (20586273/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2112) (len:=16) (E:=(20586273/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2128 : ActualEntropyBlock 2048 2128 (103635467/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2112 entropy_full_block_2112 (by norm_num) (by norm_num)
theorem entropy_full_block_2128 : ActualEntropyBlock 2128 2144 (20519763/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2128) (len:=16) (E:=(20519763/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2144 : ActualEntropyBlock 2048 2144 (12415523/100000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2128 entropy_full_block_2128 (by norm_num) (by norm_num)
theorem entropy_full_block_2144 : ActualEntropyBlock 2144 2160 (1022751/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2144) (len:=16) (E:=(1022751/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2160 : ActualEntropyBlock 2048 2160 (578441/4000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2144 entropy_full_block_2144 (by norm_num) (by norm_num)
theorem entropy_full_block_2160 : ActualEntropyBlock 2160 2176 (1274497/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2160) (len:=16) (E:=(1274497/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2176 : ActualEntropyBlock 2048 2176 (82501101/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2160 entropy_full_block_2160 (by norm_num) (by norm_num)
theorem entropy_full_chunk_16: ActualEntropyBlock 2048 2176 (82501101/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2176
end Caloric.Actual
