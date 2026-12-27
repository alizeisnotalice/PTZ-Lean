import Caloric.ActualEntropyChunk18

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2432 : ActualEntropyBlock 2432 2448 (4878239/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2432) (len:=16) (E:=(4878239/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2448 : ActualEntropyBlock 2448 2464 (2433741/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2448) (len:=16) (E:=(2433741/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2464 : ActualEntropyBlock 2432 2464 (9745721/250000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2432 entropy_full_block_2448 (by norm_num) (by norm_num)
theorem entropy_full_block_2464 : ActualEntropyBlock 2464 2480 (19427647/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2464) (len:=16) (E:=(19427647/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2480 : ActualEntropyBlock 2432 2480 (58410531/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2464 entropy_full_block_2464 (by norm_num) (by norm_num)
theorem entropy_full_block_2480 : ActualEntropyBlock 2480 2496 (19386087/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2480) (len:=16) (E:=(19386087/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2496 : ActualEntropyBlock 2432 2496 (38898309/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2480 entropy_full_block_2480 (by norm_num) (by norm_num)
theorem entropy_full_block_2496 : ActualEntropyBlock 2496 2512 (19345223/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2496) (len:=16) (E:=(19345223/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2512 : ActualEntropyBlock 2432 2512 (97141841/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2496 entropy_full_block_2496 (by norm_num) (by norm_num)
theorem entropy_full_block_2512 : ActualEntropyBlock 2512 2528 (19305033/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2512) (len:=16) (E:=(19305033/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2528 : ActualEntropyBlock 2432 2528 (58223437/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2512 entropy_full_block_2512 (by norm_num) (by norm_num)
theorem entropy_full_block_2528 : ActualEntropyBlock 2528 2544 (3853099/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2528) (len:=16) (E:=(3853099/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2544 : ActualEntropyBlock 2432 2544 (135712369/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2528 entropy_full_block_2528 (by norm_num) (by norm_num)
theorem entropy_full_block_2544 : ActualEntropyBlock 2544 2560 (4806647/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2544) (len:=16) (E:=(4806647/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2560 : ActualEntropyBlock 2432 2560 (154938957/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2544 entropy_full_block_2544 (by norm_num) (by norm_num)
theorem entropy_full_chunk_19: ActualEntropyBlock 2432 2560 (154938957/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2560
end Caloric.Actual
