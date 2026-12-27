import Caloric.ActualEntropyChunk01

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_256 : ActualEntropyBlock 256 272 (1665907/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=256) (len:=16) (E:=(1665907/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_272 : ActualEntropyBlock 272 288 (166277/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=272) (len:=16) (E:=(166277/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_288 : ActualEntropyBlock 256 288 (3328677/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_256 entropy_full_block_272 (by norm_num) (by norm_num)
theorem entropy_full_block_288 : ActualEntropyBlock 288 304 (103731/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=288) (len:=16) (E:=(103731/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_304 : ActualEntropyBlock 256 304 (4988373/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_288 entropy_full_block_288 (by norm_num) (by norm_num)
theorem entropy_full_block_304 : ActualEntropyBlock 304 320 (414171/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=304) (len:=16) (E:=(414171/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_320 : ActualEntropyBlock 256 320 (6645057/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_304 entropy_full_block_304 (by norm_num) (by norm_num)
theorem entropy_full_block_320 : ActualEntropyBlock 320 336 (1653729/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=320) (len:=16) (E:=(1653729/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_336 : ActualEntropyBlock 256 336 (4149393/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_320 entropy_full_block_320 (by norm_num) (by norm_num)
theorem entropy_full_block_336 : ActualEntropyBlock 336 352 (1650831/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=336) (len:=16) (E:=(1650831/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_352 : ActualEntropyBlock 256 352 (9949617/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_336 entropy_full_block_336 (by norm_num) (by norm_num)
theorem entropy_full_block_352 : ActualEntropyBlock 352 368 (1647987/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=352) (len:=16) (E:=(1647987/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_368 : ActualEntropyBlock 256 368 (2899401/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_352 entropy_full_block_352 (by norm_num) (by norm_num)
theorem entropy_full_block_368 : ActualEntropyBlock 368 384 (329039/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=368) (len:=16) (E:=(329039/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_384 : ActualEntropyBlock 256 384 (13242799/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_368 entropy_full_block_368 (by norm_num) (by norm_num)
theorem entropy_full_chunk_2: ActualEntropyBlock 256 384 (13242799/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_384
end Caloric.Actual
