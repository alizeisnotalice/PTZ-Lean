import Caloric.ActualEntropyChunk31

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4096 : ActualEntropyBlock 4096 4112 (112824533/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4096) (len:=16) (E:=(112824533/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4112 : ActualEntropyBlock 4112 4128 (22445761/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4112) (len:=16) (E:=(22445761/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4128 : ActualEntropyBlock 4096 4128 (112526669/250000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4096 entropy_full_block_4112 (by norm_num) (by norm_num)
theorem entropy_full_block_4128 : ActualEntropyBlock 4128 4144 (223301489/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4128) (len:=16) (E:=(223301489/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4144 : ActualEntropyBlock 4096 4144 (134681633/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4128 entropy_full_block_4128 (by norm_num) (by norm_num)
theorem entropy_full_block_4144 : ActualEntropyBlock 4144 4160 (111089333/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4144) (len:=16) (E:=(111089333/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4160 : ActualEntropyBlock 4096 4160 (895586831/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4144 entropy_full_block_4144 (by norm_num) (by norm_num)
theorem entropy_full_block_4160 : ActualEntropyBlock 4160 4176 (221087277/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4160) (len:=16) (E:=(221087277/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4176 : ActualEntropyBlock 4096 4176 (279168527/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4160 entropy_full_block_4160 (by norm_num) (by norm_num)
theorem entropy_full_block_4176 : ActualEntropyBlock 4176 4192 (27503201/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4176) (len:=16) (E:=(27503201/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4192 : ActualEntropyBlock 4096 4192 (334174929/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4176 entropy_full_block_4176 (by norm_num) (by norm_num)
theorem entropy_full_block_4192 : ActualEntropyBlock 4192 4208 (218992083/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4192) (len:=16) (E:=(218992083/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4208 : ActualEntropyBlock 4096 4208 (1555691799/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4192 entropy_full_block_4192 (by norm_num) (by norm_num)
theorem entropy_full_block_4208 : ActualEntropyBlock 4208 4224 (6812039/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4208) (len:=16) (E:=(6812039/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4224 : ActualEntropyBlock 4096 4224 (1773677047/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4208 entropy_full_block_4208 (by norm_num) (by norm_num)
theorem entropy_full_chunk_32: ActualEntropyBlock 4096 4224 (1773677047/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4224
end Caloric.Actual
