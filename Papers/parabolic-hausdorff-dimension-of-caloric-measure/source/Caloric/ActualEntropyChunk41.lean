import Caloric.ActualEntropyChunk40

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5248 : ActualEntropyBlock 5248 5264 (651468507/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5248) (len:=16) (E:=(651468507/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5264 : ActualEntropyBlock 5264 5280 (647644003/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5264) (len:=16) (E:=(647644003/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5280 : ActualEntropyBlock 5248 5280 (129911251/100000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5248 entropy_full_block_5264 (by norm_num) (by norm_num)
theorem entropy_full_block_5280 : ActualEntropyBlock 5280 5296 (643911109/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5280) (len:=16) (E:=(643911109/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5296 : ActualEntropyBlock 5248 5296 (1943023619/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5280 entropy_full_block_5280 (by norm_num) (by norm_num)
theorem entropy_full_block_5296 : ActualEntropyBlock 5296 5312 (32013277/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5296) (len:=16) (E:=(32013277/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5312 : ActualEntropyBlock 5248 5312 (2583289159/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5296 entropy_full_block_5296 (by norm_num) (by norm_num)
theorem entropy_full_block_5312 : ActualEntropyBlock 5312 5328 (127340661/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5312) (len:=16) (E:=(127340661/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5328 : ActualEntropyBlock 5248 5328 (201249529/62500000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5312 entropy_full_block_5312 (by norm_num) (by norm_num)
theorem entropy_full_block_5328 : ActualEntropyBlock 5328 5344 (316610341/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5328) (len:=16) (E:=(316610341/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5344 : ActualEntropyBlock 5248 5344 (1926606573/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5328 entropy_full_block_5328 (by norm_num) (by norm_num)
theorem entropy_full_block_5344 : ActualEntropyBlock 5344 5360 (62981419/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5344) (len:=16) (E:=(62981419/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5360 : ActualEntropyBlock 5248 5360 (560378417/125000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5344 entropy_full_block_5344 (by norm_num) (by norm_num)
theorem entropy_full_block_5360 : ActualEntropyBlock 5360 5376 (313240287/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5360) (len:=16) (E:=(313240287/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5376 : ActualEntropyBlock 5248 5376 (510950791/100000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5360 entropy_full_block_5360 (by norm_num) (by norm_num)
theorem entropy_full_chunk_41: ActualEntropyBlock 5248 5376 (510950791/100000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5376
end Caloric.Actual
