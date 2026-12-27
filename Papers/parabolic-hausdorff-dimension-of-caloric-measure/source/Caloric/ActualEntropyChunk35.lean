import Caloric.ActualEntropyChunk34

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4480 : ActualEntropyBlock 4480 4496 (203947497/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4480) (len:=16) (E:=(203947497/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4496 : ActualEntropyBlock 4496 4512 (203260127/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4496) (len:=16) (E:=(203260127/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4512 : ActualEntropyBlock 4480 4512 (50900953/125000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4480 entropy_full_block_4496 (by norm_num) (by norm_num)
theorem entropy_full_block_4512 : ActualEntropyBlock 4512 4528 (101292331/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4512) (len:=16) (E:=(101292331/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4528 : ActualEntropyBlock 4480 4528 (304896143/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4512 entropy_full_block_4512 (by norm_num) (by norm_num)
theorem entropy_full_block_4528 : ActualEntropyBlock 4528 4544 (201920697/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4528) (len:=16) (E:=(201920697/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4544 : ActualEntropyBlock 4480 4544 (811712983/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4528 entropy_full_block_4528 (by norm_num) (by norm_num)
theorem entropy_full_block_4544 : ActualEntropyBlock 4544 4560 (201267847/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4544) (len:=16) (E:=(201267847/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4560 : ActualEntropyBlock 4480 4560 (101298083/100000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4544 entropy_full_block_4544 (by norm_num) (by norm_num)
theorem entropy_full_block_4560 : ActualEntropyBlock 4560 4576 (200625747/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4560) (len:=16) (E:=(200625747/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4576 : ActualEntropyBlock 4480 4576 (1213606577/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4560 entropy_full_block_4560 (by norm_num) (by norm_num)
theorem entropy_full_block_4576 : ActualEntropyBlock 4576 4592 (199994047/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4576) (len:=16) (E:=(199994047/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4592 : ActualEntropyBlock 4480 4592 (88350039/62500000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4576 entropy_full_block_4576 (by norm_num) (by norm_num)
theorem entropy_full_block_4592 : ActualEntropyBlock 4592 4608 (1557597/7812500000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4592) (len:=16) (E:=(1557597/7812500000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4608 : ActualEntropyBlock 4480 4608 (20162163/12500000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4592 entropy_full_block_4592 (by norm_num) (by norm_num)
theorem entropy_full_chunk_35: ActualEntropyBlock 4480 4608 (20162163/12500000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4608
end Caloric.Actual
