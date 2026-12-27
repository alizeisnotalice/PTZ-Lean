import Caloric.ActualEntropyChunk22

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2944 : ActualEntropyBlock 2944 2960 (35642769/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2944) (len:=16) (E:=(35642769/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2960 : ActualEntropyBlock 2960 2976 (35556747/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2960) (len:=16) (E:=(35556747/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2976 : ActualEntropyBlock 2944 2976 (17799879/250000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2944 entropy_full_block_2960 (by norm_num) (by norm_num)
theorem entropy_full_block_2976 : ActualEntropyBlock 2976 2992 (4434027/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2976) (len:=16) (E:=(4434027/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2992 : ActualEntropyBlock 2944 2992 (26667933/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2976 entropy_full_block_2976 (by norm_num) (by norm_num)
theorem entropy_full_block_2992 : ActualEntropyBlock 2992 3008 (283113/8000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2992) (len:=16) (E:=(283113/8000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3008 : ActualEntropyBlock 2944 3008 (142060857/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2992 entropy_full_block_2992 (by norm_num) (by norm_num)
theorem entropy_full_block_3008 : ActualEntropyBlock 3008 3024 (8826857/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3008) (len:=16) (E:=(8826857/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3024 : ActualEntropyBlock 2944 3024 (35473657/200000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3008 entropy_full_block_3008 (by norm_num) (by norm_num)
theorem entropy_full_block_3024 : ActualEntropyBlock 3024 3040 (8806769/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3024) (len:=16) (E:=(8806769/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3040 : ActualEntropyBlock 2944 3040 (212595361/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3024 entropy_full_block_3024 (by norm_num) (by norm_num)
theorem entropy_full_block_3040 : ActualEntropyBlock 3040 3056 (35148027/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3040) (len:=16) (E:=(35148027/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3056 : ActualEntropyBlock 2944 3056 (61935847/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3040 entropy_full_block_3040 (by norm_num) (by norm_num)
theorem entropy_full_block_3056 : ActualEntropyBlock 3056 3072 (219189/6250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3056) (len:=16) (E:=(219189/6250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3072 : ActualEntropyBlock 2944 3072 (70703407/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3056 entropy_full_block_3056 (by norm_num) (by norm_num)
theorem entropy_full_chunk_23: ActualEntropyBlock 2944 3072 (70703407/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3072
end Caloric.Actual
