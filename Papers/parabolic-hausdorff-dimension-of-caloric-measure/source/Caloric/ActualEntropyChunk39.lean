import Caloric.ActualEntropyChunk38

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4992 : ActualEntropyBlock 4992 5008 (70753823/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4992) (len:=16) (E:=(70753823/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5008 : ActualEntropyBlock 5008 5024 (352395043/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5008) (len:=16) (E:=(352395043/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5024 : ActualEntropyBlock 4992 5024 (353082079/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4992 entropy_full_block_5008 (by norm_num) (by norm_num)
theorem entropy_full_block_5024 : ActualEntropyBlock 5024 5040 (175522383/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5024) (len:=16) (E:=(175522383/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5040 : ActualEntropyBlock 4992 5040 (264302231/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5024 entropy_full_block_5024 (by norm_num) (by norm_num)
theorem entropy_full_block_5040 : ActualEntropyBlock 5040 5056 (13988699/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5040) (len:=16) (E:=(13988699/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5056 : ActualEntropyBlock 4992 5056 (1406926399/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5040 entropy_full_block_5040 (by norm_num) (by norm_num)
theorem entropy_full_block_5056 : ActualEntropyBlock 5056 5072 (871031/2500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5056) (len:=16) (E:=(871031/2500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5072 : ActualEntropyBlock 4992 5072 (1755338799/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5056 entropy_full_block_5056 (by norm_num) (by norm_num)
theorem entropy_full_block_5072 : ActualEntropyBlock 5072 5088 (347128809/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5072) (len:=16) (E:=(347128809/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5088 : ActualEntropyBlock 4992 5088 (262808451/125000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5072 entropy_full_block_5072 (by norm_num) (by norm_num)
theorem entropy_full_block_5088 : ActualEntropyBlock 5088 5104 (43233251/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5088) (len:=16) (E:=(43233251/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5104 : ActualEntropyBlock 4992 5104 (153020851/62500000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5088 entropy_full_block_5088 (by norm_num) (by norm_num)
theorem entropy_full_block_5104 : ActualEntropyBlock 5104 5120 (344623333/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5104) (len:=16) (E:=(344623333/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5120 : ActualEntropyBlock 4992 5120 (2792956949/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5104 entropy_full_block_5104 (by norm_num) (by norm_num)
theorem entropy_full_chunk_39: ActualEntropyBlock 4992 5120 (2792956949/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5120
end Caloric.Actual
