import Caloric.ActualEntropyChunk61

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7936 : ActualEntropyBlock 7936 7952 (1552941829/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7936) (len:=16) (E:=(1552941829/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7952 : ActualEntropyBlock 7952 7968 (604025191/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7952) (len:=16) (E:=(604025191/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7968 : ActualEntropyBlock 7936 7968 (6126009613/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7936 entropy_full_block_7952 (by norm_num) (by norm_num)
theorem entropy_full_block_7968 : ActualEntropyBlock 7968 7984 (2936585197/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7968) (len:=16) (E:=(2936585197/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7984 : ActualEntropyBlock 7936 7984 (906259481/100000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7968 entropy_full_block_7968 (by norm_num) (by norm_num)
theorem entropy_full_block_7984 : ActualEntropyBlock 7984 8000 (356897177/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7984) (len:=16) (E:=(356897177/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8000 : ActualEntropyBlock 7936 8000 (5958886113/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7984 entropy_full_block_7984 (by norm_num) (by norm_num)
theorem entropy_full_block_8000 : ActualEntropyBlock 8000 8016 (1387911679/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8000) (len:=16) (E:=(1387911679/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8016 : ActualEntropyBlock 7936 8016 (229587431/15625000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8000 entropy_full_block_8000 (by norm_num) (by norm_num)
theorem entropy_full_block_8016 : ActualEntropyBlock 8016 8032 (2698448139/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8016) (len:=16) (E:=(2698448139/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8032 : ActualEntropyBlock 7936 8032 (17392043723/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8016 entropy_full_block_8016 (by norm_num) (by norm_num)
theorem entropy_full_block_8032 : ActualEntropyBlock 8032 8048 (524596183/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8032) (len:=16) (E:=(524596183/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8048 : ActualEntropyBlock 7936 8048 (10007512319/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8032 entropy_full_block_8032 (by norm_num) (by norm_num)
theorem entropy_full_block_8048 : ActualEntropyBlock 8048 8064 (79667331/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8048) (len:=16) (E:=(79667331/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8064 : ActualEntropyBlock 7936 8064 (2256437923/100000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8048 entropy_full_block_8048 (by norm_num) (by norm_num)
theorem entropy_full_chunk_62: ActualEntropyBlock 7936 8064 (2256437923/100000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8064
end Caloric.Actual
