import Caloric.ActualEntropyChunk41

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5376 : ActualEntropyBlock 5376 5392 (38951049/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5376) (len:=16) (E:=(38951049/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5392 : ActualEntropyBlock 5392 5408 (124003991/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5392) (len:=16) (E:=(124003991/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5408 : ActualEntropyBlock 5376 5408 (1243236739/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5376 entropy_full_block_5392 (by norm_num) (by norm_num)
theorem entropy_full_block_5408 : ActualEntropyBlock 5408 5424 (308443699/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5408) (len:=16) (E:=(308443699/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5424 : ActualEntropyBlock 5376 5424 (1860124137/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5408 entropy_full_block_5408 (by norm_num) (by norm_num)
theorem entropy_full_block_5424 : ActualEntropyBlock 5424 5440 (30690829/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5424) (len:=16) (E:=(30690829/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5440 : ActualEntropyBlock 5376 5440 (2473940717/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5424 entropy_full_block_5424 (by norm_num) (by norm_num)
theorem entropy_full_block_5440 : ActualEntropyBlock 5440 5456 (152701279/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5440) (len:=16) (E:=(152701279/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5456 : ActualEntropyBlock 5376 5456 (3084745833/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5440 entropy_full_block_5440 (by norm_num) (by norm_num)
theorem entropy_full_block_5456 : ActualEntropyBlock 5456 5472 (303925379/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5456) (len:=16) (E:=(303925379/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5472 : ActualEntropyBlock 5376 5472 (3692596591/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5456 entropy_full_block_5456 (by norm_num) (by norm_num)
theorem entropy_full_block_5472 : ActualEntropyBlock 5472 5488 (604951381/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5472) (len:=16) (E:=(604951381/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5488 : ActualEntropyBlock 5376 5488 (1074386993/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5472 entropy_full_block_5472 (by norm_num) (by norm_num)
theorem entropy_full_block_5488 : ActualEntropyBlock 5488 5504 (602104979/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5488) (len:=16) (E:=(602104979/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5504 : ActualEntropyBlock 5376 5504 (4899652951/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5488 entropy_full_block_5488 (by norm_num) (by norm_num)
theorem entropy_full_chunk_42: ActualEntropyBlock 5376 5504 (4899652951/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5504
end Caloric.Actual
