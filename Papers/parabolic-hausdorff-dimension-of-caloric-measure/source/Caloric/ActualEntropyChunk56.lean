import Caloric.ActualEntropyChunk55

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7168 : ActualEntropyBlock 7168 7184 (4082746627/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7168) (len:=16) (E:=(4082746627/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7184 : ActualEntropyBlock 7184 7200 (400887423/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7184) (len:=16) (E:=(400887423/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7200 : ActualEntropyBlock 7168 7200 (8091620857/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7168 entropy_full_block_7184 (by norm_num) (by norm_num)
theorem entropy_full_block_7200 : ActualEntropyBlock 7200 7216 (3937289509/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7200) (len:=16) (E:=(3937289509/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7216 : ActualEntropyBlock 7168 7216 (6014455183/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7200 entropy_full_block_7200 (by norm_num) (by norm_num)
theorem entropy_full_block_7216 : ActualEntropyBlock 7216 7232 (483482877/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7216) (len:=16) (E:=(483482877/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7232 : ActualEntropyBlock 7168 7232 (7948386691/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7216 entropy_full_block_7216 (by norm_num) (by norm_num)
theorem entropy_full_block_7232 : ActualEntropyBlock 7232 7248 (237529757/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7232) (len:=16) (E:=(237529757/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7248 : ActualEntropyBlock 7168 7248 (9848624747/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7232 entropy_full_block_7232 (by norm_num) (by norm_num)
theorem entropy_full_block_7248 : ActualEntropyBlock 7248 7264 (747003959/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7248) (len:=16) (E:=(747003959/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7264 : ActualEntropyBlock 7168 7264 (23432269289/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7248 entropy_full_block_7248 (by norm_num) (by norm_num)
theorem entropy_full_block_7264 : ActualEntropyBlock 7264 7280 (3671393681/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7264) (len:=16) (E:=(3671393681/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7280 : ActualEntropyBlock 7168 7280 (2710366297/100000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7264 entropy_full_block_7264 (by norm_num) (by norm_num)
theorem entropy_full_block_7280 : ActualEntropyBlock 7280 7296 (721901023/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7280) (len:=16) (E:=(721901023/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7296 : ActualEntropyBlock 7168 7296 (6142633617/200000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7280 entropy_full_block_7280 (by norm_num) (by norm_num)
theorem entropy_full_chunk_56: ActualEntropyBlock 7168 7296 (6142633617/200000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7296
end Caloric.Actual
