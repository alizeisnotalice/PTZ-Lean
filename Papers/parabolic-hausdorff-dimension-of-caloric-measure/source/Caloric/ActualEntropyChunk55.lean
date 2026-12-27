import Caloric.ActualEntropyChunk54

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7040 : ActualEntropyBlock 7040 7056 (2210945149/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7040) (len:=16) (E:=(2210945149/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7056 : ActualEntropyBlock 7056 7072 (2189459957/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7056) (len:=16) (E:=(2189459957/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7072 : ActualEntropyBlock 7040 7072 (2200202553/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7040 entropy_full_block_7056 (by norm_num) (by norm_num)
theorem entropy_full_block_7072 : ActualEntropyBlock 7072 7088 (542090033/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7072) (len:=16) (E:=(542090033/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7088 : ActualEntropyBlock 7040 7088 (3284382619/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7072 entropy_full_block_7072 (by norm_num) (by norm_num)
theorem entropy_full_block_7088 : ActualEntropyBlock 7088 7104 (2147632729/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7088) (len:=16) (E:=(2147632729/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7104 : ActualEntropyBlock 7040 7104 (8716397967/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7088 entropy_full_block_7088 (by norm_num) (by norm_num)
theorem entropy_full_block_7104 : ActualEntropyBlock 7104 7120 (2127265451/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7104) (len:=16) (E:=(2127265451/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7120 : ActualEntropyBlock 7040 7120 (5421831709/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7104 entropy_full_block_7104 (by norm_num) (by norm_num)
theorem entropy_full_block_7120 : ActualEntropyBlock 7120 7136 (421449321/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7120) (len:=16) (E:=(421449321/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7136 : ActualEntropyBlock 7040 7136 (12950910023/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7120 entropy_full_block_7120 (by norm_num) (by norm_num)
theorem entropy_full_block_7136 : ActualEntropyBlock 7136 7152 (260945633/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7136) (len:=16) (E:=(260945633/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7152 : ActualEntropyBlock 7040 7152 (15038475087/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7136 entropy_full_block_7136 (by norm_num) (by norm_num)
theorem entropy_full_block_7152 : ActualEntropyBlock 7152 7168 (258526279/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7152) (len:=16) (E:=(258526279/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7168 : ActualEntropyBlock 7040 7168 (17106685319/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7152 entropy_full_block_7152 (by norm_num) (by norm_num)
theorem entropy_full_chunk_55: ActualEntropyBlock 7040 7168 (17106685319/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7168
end Caloric.Actual
