import Caloric.ActualEntropyChunk00

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_128 : ActualEntropyBlock 128 144 (1693641/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=128) (len:=16) (E:=(1693641/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_144 : ActualEntropyBlock 144 160 (337977/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=144) (len:=16) (E:=(337977/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_160 : ActualEntropyBlock 128 160 (1691763/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_128 entropy_full_block_144 (by norm_num) (by norm_num)
theorem entropy_full_block_160 : ActualEntropyBlock 160 176 (84311/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=160) (len:=16) (E:=(84311/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_176 : ActualEntropyBlock 128 176 (2534873/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_160 entropy_full_block_160 (by norm_num) (by norm_num)
theorem entropy_full_block_176 : ActualEntropyBlock 176 192 (1682641/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=176) (len:=16) (E:=(1682641/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_192 : ActualEntropyBlock 128 192 (6752387/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_176 entropy_full_block_176 (by norm_num) (by norm_num)
theorem entropy_full_block_192 : ActualEntropyBlock 192 208 (209893/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=192) (len:=16) (E:=(209893/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_208 : ActualEntropyBlock 128 208 (8431531/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_192 entropy_full_block_192 (by norm_num) (by norm_num)
theorem entropy_full_block_208 : ActualEntropyBlock 208 224 (67029/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=208) (len:=16) (E:=(67029/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_224 : ActualEntropyBlock 128 224 (1263407/125000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_208 entropy_full_block_208 (by norm_num) (by norm_num)
theorem entropy_full_block_224 : ActualEntropyBlock 224 240 (836191/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=224) (len:=16) (E:=(836191/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_240 : ActualEntropyBlock 128 240 (5889819/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_224 entropy_full_block_224 (by norm_num) (by norm_num)
theorem entropy_full_block_240 : ActualEntropyBlock 240 256 (166911/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=240) (len:=16) (E:=(166911/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_256 : ActualEntropyBlock 128 256 (3362187/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_240 entropy_full_block_240 (by norm_num) (by norm_num)
theorem entropy_full_chunk_1: ActualEntropyBlock 128 256 (3362187/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_256
end Caloric.Actual
