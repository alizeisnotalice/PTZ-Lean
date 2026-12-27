import Caloric.ActualEntropyChunk56

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7296 : ActualEntropyBlock 7296 7312 (887317099/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7296) (len:=16) (E:=(887317099/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7312 : ActualEntropyBlock 7312 7328 (3490604097/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7312) (len:=16) (E:=(3490604097/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7328 : ActualEntropyBlock 7296 7328 (7039872493/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7296 entropy_full_block_7312 (by norm_num) (by norm_num)
theorem entropy_full_block_7328 : ActualEntropyBlock 7328 7344 (1716719231/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7328) (len:=16) (E:=(1716719231/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7344 : ActualEntropyBlock 7296 7344 (2094662191/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7328 entropy_full_block_7328 (by norm_num) (by norm_num)
theorem entropy_full_block_7344 : ActualEntropyBlock 7344 7360 (3377702879/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7344) (len:=16) (E:=(3377702879/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7360 : ActualEntropyBlock 7296 7360 (6925506917/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7344 entropy_full_block_7344 (by norm_num) (by norm_num)
theorem entropy_full_block_7360 : ActualEntropyBlock 7360 7376 (1661666707/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7360) (len:=16) (E:=(1661666707/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7376 : ActualEntropyBlock 7296 7376 (1073396703/62500000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7360 entropy_full_block_7360 (by norm_num) (by norm_num)
theorem entropy_full_block_7376 : ActualEntropyBlock 7376 7392 (654054077/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7376) (len:=16) (E:=(654054077/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7392 : ActualEntropyBlock 7296 7392 (20444617633/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7376 entropy_full_block_7376 (by norm_num) (by norm_num)
theorem entropy_full_block_7392 : ActualEntropyBlock 7392 7408 (1609229001/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7392) (len:=16) (E:=(1609229001/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7408 : ActualEntropyBlock 7296 7408 (4732615127/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7392 entropy_full_block_7392 (by norm_num) (by norm_num)
theorem entropy_full_block_7408 : ActualEntropyBlock 7408 7424 (126713761/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7408) (len:=16) (E:=(126713761/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7424 : ActualEntropyBlock 7296 7424 (1341545983/50000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7408 entropy_full_block_7408 (by norm_num) (by norm_num)
theorem entropy_full_chunk_57: ActualEntropyBlock 7296 7424 (1341545983/50000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7424
end Caloric.Actual
