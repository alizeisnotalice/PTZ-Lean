import Caloric.ActualEntropyChunk47

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6144 : ActualEntropyBlock 6144 6160 (375663331/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6144) (len:=16) (E:=(375663331/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6160 : ActualEntropyBlock 6160 6176 (1859348969/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6160) (len:=16) (E:=(1859348969/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6176 : ActualEntropyBlock 6144 6176 (467208203/125000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6144 entropy_full_block_6160 (by norm_num) (by norm_num)
theorem entropy_full_block_6176 : ActualEntropyBlock 6176 6192 (920472423/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6176) (len:=16) (E:=(920472423/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6192 : ActualEntropyBlock 6144 6192 (557861047/100000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6176 entropy_full_block_6176 (by norm_num) (by norm_num)
theorem entropy_full_block_6192 : ActualEntropyBlock 6192 6208 (911535969/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6192) (len:=16) (E:=(911535969/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6208 : ActualEntropyBlock 6144 6208 (925210301/125000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6192 entropy_full_block_6192 (by norm_num) (by norm_num)
theorem entropy_full_block_6208 : ActualEntropyBlock 6208 6224 (1805700609/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6208) (len:=16) (E:=(1805700609/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6224 : ActualEntropyBlock 6144 6224 (9207383017/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6208 entropy_full_block_6208 (by norm_num) (by norm_num)
theorem entropy_full_block_6224 : ActualEntropyBlock 6224 6240 (894401821/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6224) (len:=16) (E:=(894401821/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6240 : ActualEntropyBlock 6144 6240 (10996186659/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6224 entropy_full_block_6224 (by norm_num) (by norm_num)
theorem entropy_full_block_6240 : ActualEntropyBlock 6240 6256 (1772355979/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6240) (len:=16) (E:=(1772355979/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6256 : ActualEntropyBlock 6144 6256 (6384271319/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6240 entropy_full_block_6240 (by norm_num) (by norm_num)
theorem entropy_full_block_6256 : ActualEntropyBlock 6256 6272 (1756334503/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6256) (len:=16) (E:=(1756334503/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6272 : ActualEntropyBlock 6144 6272 (14524877141/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6256 entropy_full_block_6256 (by norm_num) (by norm_num)
theorem entropy_full_chunk_48: ActualEntropyBlock 6144 6272 (14524877141/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6272
end Caloric.Actual
