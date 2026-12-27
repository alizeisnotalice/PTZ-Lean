import Caloric.ActualEntropyChunk09

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1280 : ActualEntropyBlock 1280 1296 (1454441/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1280) (len:=16) (E:=(1454441/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1296 : ActualEntropyBlock 1296 1312 (5805227/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1296) (len:=16) (E:=(5805227/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1312 : ActualEntropyBlock 1280 1312 (11622991/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1280 entropy_full_block_1296 (by norm_num) (by norm_num)
theorem entropy_full_block_1312 : ActualEntropyBlock 1312 1328 (5792943/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1312) (len:=16) (E:=(5792943/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1328 : ActualEntropyBlock 1280 1328 (8707967/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1312 entropy_full_block_1312 (by norm_num) (by norm_num)
theorem entropy_full_block_1328 : ActualEntropyBlock 1328 1344 (2890451/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1328) (len:=16) (E:=(2890451/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1344 : ActualEntropyBlock 1280 1344 (5799209/250000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1328 entropy_full_block_1328 (by norm_num) (by norm_num)
theorem entropy_full_block_1344 : ActualEntropyBlock 1344 1360 (2884547/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1344) (len:=16) (E:=(2884547/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1360 : ActualEntropyBlock 1280 1360 (2896593/100000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1344 entropy_full_block_1344 (by norm_num) (by norm_num)
theorem entropy_full_block_1360 : ActualEntropyBlock 1360 1376 (575751/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1360) (len:=16) (E:=(575751/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1376 : ActualEntropyBlock 1280 1376 (434043/12500000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1360 entropy_full_block_1360 (by norm_num) (by norm_num)
theorem entropy_full_block_1376 : ActualEntropyBlock 1376 1392 (5746143/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1376) (len:=16) (E:=(5746143/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1392 : ActualEntropyBlock 1280 1392 (40469583/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1376 entropy_full_block_1376 (by norm_num) (by norm_num)
theorem entropy_full_block_1392 : ActualEntropyBlock 1392 1408 (716873/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1392) (len:=16) (E:=(716873/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1408 : ActualEntropyBlock 1280 1408 (46204567/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1392 entropy_full_block_1392 (by norm_num) (by norm_num)
theorem entropy_full_chunk_10: ActualEntropyBlock 1280 1408 (46204567/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1408
end Caloric.Actual
