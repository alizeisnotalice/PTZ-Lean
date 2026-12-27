import Caloric.ActualEntropyChunk16

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2176 : ActualEntropyBlock 2176 2192 (5082619/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2176) (len:=16) (E:=(5082619/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2192 : ActualEntropyBlock 2192 2208 (20270511/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2192) (len:=16) (E:=(20270511/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2208 : ActualEntropyBlock 2176 2208 (40600987/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2176 entropy_full_block_2192 (by norm_num) (by norm_num)
theorem entropy_full_block_2208 : ActualEntropyBlock 2208 2224 (20211987/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2208) (len:=16) (E:=(20211987/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2224 : ActualEntropyBlock 2176 2224 (30406487/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2208 entropy_full_block_2208 (by norm_num) (by norm_num)
theorem entropy_full_block_2224 : ActualEntropyBlock 2224 2240 (5038709/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2224) (len:=16) (E:=(5038709/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2240 : ActualEntropyBlock 2176 2240 (8096781/100000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2224 entropy_full_block_2224 (by norm_num) (by norm_num)
theorem entropy_full_block_2240 : ActualEntropyBlock 2240 2256 (20098993/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2240) (len:=16) (E:=(20098993/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2256 : ActualEntropyBlock 2176 2256 (101066803/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2240 entropy_full_block_2240 (by norm_num) (by norm_num)
theorem entropy_full_block_2256 : ActualEntropyBlock 2256 2272 (10022201/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2256) (len:=16) (E:=(10022201/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2272 : ActualEntropyBlock 2176 2272 (24222241/200000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2256 entropy_full_block_2256 (by norm_num) (by norm_num)
theorem entropy_full_block_2272 : ActualEntropyBlock 2272 2288 (9995503/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2272) (len:=16) (E:=(9995503/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2288 : ActualEntropyBlock 2176 2288 (141102211/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2272 entropy_full_block_2272 (by norm_num) (by norm_num)
theorem entropy_full_block_2288 : ActualEntropyBlock 2288 2304 (4984689/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2288) (len:=16) (E:=(4984689/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2304 : ActualEntropyBlock 2176 2304 (161040967/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2288 entropy_full_block_2288 (by norm_num) (by norm_num)
theorem entropy_full_chunk_17: ActualEntropyBlock 2176 2304 (161040967/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2304
end Caloric.Actual
