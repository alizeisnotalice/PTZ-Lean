import Caloric.ActualEntropyChunk17

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2304 : ActualEntropyBlock 2304 2320 (19887601/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2304) (len:=16) (E:=(19887601/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2320 : ActualEntropyBlock 2320 2336 (19837499/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2320) (len:=16) (E:=(19837499/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2336 : ActualEntropyBlock 2304 2336 (397251/10000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2304 entropy_full_block_2320 (by norm_num) (by norm_num)
theorem entropy_full_block_2336 : ActualEntropyBlock 2336 2352 (3957681/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2336) (len:=16) (E:=(3957681/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2352 : ActualEntropyBlock 2304 2352 (11902701/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2336 entropy_full_block_2336 (by norm_num) (by norm_num)
theorem entropy_full_block_2352 : ActualEntropyBlock 2352 2368 (19740281/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2352) (len:=16) (E:=(19740281/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2368 : ActualEntropyBlock 2304 2368 (39626893/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2352 entropy_full_block_2352 (by norm_num) (by norm_num)
theorem entropy_full_block_2368 : ActualEntropyBlock 2368 2384 (615409/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2368) (len:=16) (E:=(615409/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2384 : ActualEntropyBlock 2304 2384 (49473437/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2368 entropy_full_block_2368 (by norm_num) (by norm_num)
theorem entropy_full_block_2384 : ActualEntropyBlock 2384 2400 (2455849/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2384) (len:=16) (E:=(2455849/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2400 : ActualEntropyBlock 2304 2400 (59296833/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2384 entropy_full_block_2384 (by norm_num) (by norm_num)
theorem entropy_full_block_2400 : ActualEntropyBlock 2400 2416 (9800679/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2400) (len:=16) (E:=(9800679/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2416 : ActualEntropyBlock 2304 2416 (8637189/62500000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2400 entropy_full_block_2400 (by norm_num) (by norm_num)
theorem entropy_full_block_2416 : ActualEntropyBlock 2416 2432 (4889189/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2416) (len:=16) (E:=(4889189/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2432 : ActualEntropyBlock 2304 2432 (7887589/50000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2416 entropy_full_block_2416 (by norm_num) (by norm_num)
theorem entropy_full_chunk_18: ActualEntropyBlock 2304 2432 (7887589/50000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2432
end Caloric.Actual
