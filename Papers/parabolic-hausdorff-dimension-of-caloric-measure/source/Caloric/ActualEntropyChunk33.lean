import Caloric.ActualEntropyChunk32

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4224 : ActualEntropyBlock 4224 4240 (108501879/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4224) (len:=16) (E:=(108501879/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4240 : ActualEntropyBlock 4240 4256 (216046369/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4240) (len:=16) (E:=(216046369/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4256 : ActualEntropyBlock 4224 4256 (433050127/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4224 entropy_full_block_4240 (by norm_num) (by norm_num)
theorem entropy_full_block_4256 : ActualEntropyBlock 4256 4272 (53777981/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4256) (len:=16) (E:=(53777981/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4272 : ActualEntropyBlock 4224 4272 (648162051/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4256 entropy_full_block_4256 (by norm_num) (by norm_num)
theorem entropy_full_block_4272 : ActualEntropyBlock 4272 4288 (214199349/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4272) (len:=16) (E:=(214199349/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4288 : ActualEntropyBlock 4224 4288 (4311807/5000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4272 entropy_full_block_4272 (by norm_num) (by norm_num)
theorem entropy_full_block_4288 : ActualEntropyBlock 4288 4304 (53326911/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4288) (len:=16) (E:=(53326911/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4304 : ActualEntropyBlock 4224 4304 (268917261/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4288 entropy_full_block_4288 (by norm_num) (by norm_num)
theorem entropy_full_block_4304 : ActualEntropyBlock 4304 4320 (1699487/8000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4304) (len:=16) (E:=(1699487/8000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4320 : ActualEntropyBlock 4224 4320 (1288104919/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4304 entropy_full_block_4304 (by norm_num) (by norm_num)
theorem entropy_full_block_4320 : ActualEntropyBlock 4320 4336 (21158317/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4320) (len:=16) (E:=(21158317/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4336 : ActualEntropyBlock 4224 4336 (1499688089/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4320 entropy_full_block_4320 (by norm_num) (by norm_num)
theorem entropy_full_block_4336 : ActualEntropyBlock 4336 4352 (210748713/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4336) (len:=16) (E:=(210748713/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4352 : ActualEntropyBlock 4224 4352 (855218401/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4336 entropy_full_block_4336 (by norm_num) (by norm_num)
theorem entropy_full_chunk_33: ActualEntropyBlock 4224 4352 (855218401/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4352
end Caloric.Actual
