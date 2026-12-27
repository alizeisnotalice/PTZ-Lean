import Caloric.ActualEntropyChunk23

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3072 : ActualEntropyBlock 3072 3088 (6995031/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3072) (len:=16) (E:=(6995031/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3088 : ActualEntropyBlock 3088 3104 (69652053/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3088) (len:=16) (E:=(69652053/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3104 : ActualEntropyBlock 3072 3104 (139602363/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3072 entropy_full_block_3088 (by norm_num) (by norm_num)
theorem entropy_full_block_3104 : ActualEntropyBlock 3104 3120 (17340663/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3104) (len:=16) (E:=(17340663/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3120 : ActualEntropyBlock 3072 3120 (41793003/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3104 entropy_full_block_3104 (by norm_num) (by norm_num)
theorem entropy_full_block_3120 : ActualEntropyBlock 3120 3136 (17270399/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3120) (len:=16) (E:=(17270399/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3136 : ActualEntropyBlock 3072 3136 (278046611/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3120 entropy_full_block_3120 (by norm_num) (by norm_num)
theorem entropy_full_block_3136 : ActualEntropyBlock 3136 3152 (34404209/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3136) (len:=16) (E:=(34404209/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3152 : ActualEntropyBlock 3072 3152 (346855029/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3136 entropy_full_block_3136 (by norm_num) (by norm_num)
theorem entropy_full_block_3152 : ActualEntropyBlock 3152 3168 (68542687/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3152) (len:=16) (E:=(68542687/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3168 : ActualEntropyBlock 3072 3168 (103849429/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3152 entropy_full_block_3152 (by norm_num) (by norm_num)
theorem entropy_full_block_3168 : ActualEntropyBlock 3168 3184 (8535501/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3168) (len:=16) (E:=(8535501/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3184 : ActualEntropyBlock 3072 3184 (120920431/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3168 entropy_full_block_3168 (by norm_num) (by norm_num)
theorem entropy_full_block_3184 : ActualEntropyBlock 3184 3200 (4252001/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3184) (len:=16) (E:=(4252001/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3200 : ActualEntropyBlock 3072 3200 (27585687/50000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3184 entropy_full_block_3184 (by norm_num) (by norm_num)
theorem entropy_full_chunk_24: ActualEntropyBlock 3072 3200 (27585687/50000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3200
end Caloric.Actual
