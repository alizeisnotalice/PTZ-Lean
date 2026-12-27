import Caloric.ActualEntropyChunk39

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5120 : ActualEntropyBlock 5120 5136 (68600113/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5120) (len:=16) (E:=(68600113/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5136 : ActualEntropyBlock 5136 5152 (42577649/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5136) (len:=16) (E:=(42577649/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5152 : ActualEntropyBlock 5120 5152 (683621757/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5120 entropy_full_block_5136 (by norm_num) (by norm_num)
theorem entropy_full_block_5152 : ActualEntropyBlock 5152 5168 (338312319/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5152) (len:=16) (E:=(338312319/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5168 : ActualEntropyBlock 5120 5168 (255483519/125000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5152 entropy_full_block_5152 (by norm_num) (by norm_num)
theorem entropy_full_block_5168 : ActualEntropyBlock 5168 5184 (672139777/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5168) (len:=16) (E:=(672139777/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5184 : ActualEntropyBlock 5120 5184 (2716007929/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5168 entropy_full_block_5168 (by norm_num) (by norm_num)
theorem entropy_full_block_5184 : ActualEntropyBlock 5184 5200 (333890183/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5184) (len:=16) (E:=(333890183/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5200 : ActualEntropyBlock 5120 5200 (676757659/200000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5184 entropy_full_block_5184 (by norm_num) (by norm_num)
theorem entropy_full_block_5200 : ActualEntropyBlock 5200 5216 (663539579/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5200) (len:=16) (E:=(663539579/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5216 : ActualEntropyBlock 5120 5216 (2023663937/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5200 entropy_full_block_5200 (by norm_num) (by norm_num)
theorem entropy_full_block_5216 : ActualEntropyBlock 5216 5232 (659411133/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5216) (len:=16) (E:=(659411133/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5232 : ActualEntropyBlock 5120 5232 (4706739007/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5216 entropy_full_block_5216 (by norm_num) (by norm_num)
theorem entropy_full_block_5232 : ActualEntropyBlock 5232 5248 (163847307/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5232) (len:=16) (E:=(163847307/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5248 : ActualEntropyBlock 5120 5248 (1072425647/200000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5232 entropy_full_block_5232 (by norm_num) (by norm_num)
theorem entropy_full_chunk_40: ActualEntropyBlock 5120 5248 (1072425647/200000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5248
end Caloric.Actual
