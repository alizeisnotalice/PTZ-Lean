import Caloric.ActualEntropyChunk10

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1408 : ActualEntropyBlock 1408 1424 (228961/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1408) (len:=16) (E:=(228961/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1424 : ActualEntropyBlock 1424 1440 (285663/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1424) (len:=16) (E:=(285663/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1440 : ActualEntropyBlock 1408 1440 (2287457/200000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1408 entropy_full_block_1424 (by norm_num) (by norm_num)
theorem entropy_full_block_1440 : ActualEntropyBlock 1440 1456 (2851341/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1440) (len:=16) (E:=(2851341/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1456 : ActualEntropyBlock 1408 1456 (17139967/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1440 entropy_full_block_1440 (by norm_num) (by norm_num)
theorem entropy_full_block_1456 : ActualEntropyBlock 1456 1472 (1423071/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1456) (len:=16) (E:=(1423071/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1472 : ActualEntropyBlock 1408 1472 (22832251/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1456 entropy_full_block_1456 (by norm_num) (by norm_num)
theorem entropy_full_block_1472 : ActualEntropyBlock 1472 1488 (5682061/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1472) (len:=16) (E:=(5682061/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1488 : ActualEntropyBlock 1408 1488 (3564289/125000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1472 entropy_full_block_1472 (by norm_num) (by norm_num)
theorem entropy_full_block_1488 : ActualEntropyBlock 1488 1504 (2836003/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1488) (len:=16) (E:=(2836003/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1504 : ActualEntropyBlock 1408 1504 (17093159/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1488 entropy_full_block_1488 (by norm_num) (by norm_num)
theorem entropy_full_block_1504 : ActualEntropyBlock 1504 1520 (1132423/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1504) (len:=16) (E:=(1132423/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1520 : ActualEntropyBlock 1408 1520 (39848433/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1504 entropy_full_block_1504 (by norm_num) (by norm_num)
theorem entropy_full_block_1520 : ActualEntropyBlock 1520 1536 (5652381/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1520) (len:=16) (E:=(5652381/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1536 : ActualEntropyBlock 1408 1536 (22750407/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1520 entropy_full_block_1520 (by norm_num) (by norm_num)
theorem entropy_full_chunk_11: ActualEntropyBlock 1408 1536 (22750407/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1536
end Caloric.Actual
