import Caloric.ActualEntropyChunk08

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1152 : ActualEntropyBlock 1152 1168 (592859/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1152) (len:=16) (E:=(592859/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1168 : ActualEntropyBlock 1168 1184 (5913583/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1168) (len:=16) (E:=(5913583/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1184 : ActualEntropyBlock 1152 1184 (11842173/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1152 entropy_full_block_1168 (by norm_num) (by norm_num)
theorem entropy_full_block_1184 : ActualEntropyBlock 1184 1200 (5898937/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1184) (len:=16) (E:=(5898937/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1200 : ActualEntropyBlock 1152 1200 (1774111/100000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1184 entropy_full_block_1184 (by norm_num) (by norm_num)
theorem entropy_full_block_1200 : ActualEntropyBlock 1200 1216 (1176927/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1200) (len:=16) (E:=(1176927/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1216 : ActualEntropyBlock 1152 1216 (4725149/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1200 entropy_full_block_1200 (by norm_num) (by norm_num)
theorem entropy_full_block_1216 : ActualEntropyBlock 1216 1232 (5870661/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1216) (len:=16) (E:=(5870661/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1232 : ActualEntropyBlock 1152 1232 (14748203/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1216 entropy_full_block_1216 (by norm_num) (by norm_num)
theorem entropy_full_block_1232 : ActualEntropyBlock 1232 1248 (5857/1000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1232) (len:=16) (E:=(5857/1000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1248 : ActualEntropyBlock 1152 1248 (17676703/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1232 entropy_full_block_1232 (by norm_num) (by norm_num)
theorem entropy_full_block_1248 : ActualEntropyBlock 1248 1264 (2921819/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1248) (len:=16) (E:=(2921819/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1264 : ActualEntropyBlock 1152 1264 (10299261/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1248 entropy_full_block_1248 (by norm_num) (by norm_num)
theorem entropy_full_block_1264 : ActualEntropyBlock 1264 1280 (1457641/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1264) (len:=16) (E:=(1457641/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1280 : ActualEntropyBlock 1152 1280 (5878451/125000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1264 entropy_full_block_1264 (by norm_num) (by norm_num)
theorem entropy_full_chunk_9: ActualEntropyBlock 1152 1280 (5878451/125000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1280
end Caloric.Actual
