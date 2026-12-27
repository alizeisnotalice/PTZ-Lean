import Caloric.ActualEntropyChunk25

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3328 : ActualEntropyBlock 3328 3344 (16504151/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3328) (len:=16) (E:=(16504151/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3344 : ActualEntropyBlock 3344 3360 (6581637/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3344) (len:=16) (E:=(6581637/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3360 : ActualEntropyBlock 3328 3360 (65916487/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3328 entropy_full_block_3344 (by norm_num) (by norm_num)
theorem entropy_full_block_3360 : ActualEntropyBlock 3360 3376 (13124033/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3360) (len:=16) (E:=(13124033/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3376 : ActualEntropyBlock 3328 3376 (197453139/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3360 entropy_full_block_3360 (by norm_num) (by norm_num)
theorem entropy_full_block_3376 : ActualEntropyBlock 3376 3392 (65427831/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3376) (len:=16) (E:=(65427831/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3392 : ActualEntropyBlock 3328 3392 (26288097/100000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3376 entropy_full_block_3376 (by norm_num) (by norm_num)
theorem entropy_full_block_3392 : ActualEntropyBlock 3392 3408 (32619609/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3392) (len:=16) (E:=(32619609/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3408 : ActualEntropyBlock 3328 3408 (82030047/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3392 entropy_full_block_3392 (by norm_num) (by norm_num)
theorem entropy_full_block_3408 : ActualEntropyBlock 3408 3424 (8131773/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3408) (len:=16) (E:=(8131773/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3424 : ActualEntropyBlock 3328 3424 (98293593/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3408 entropy_full_block_3408 (by norm_num) (by norm_num)
theorem entropy_full_block_3424 : ActualEntropyBlock 3424 3440 (16218149/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3424) (len:=16) (E:=(16218149/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3440 : ActualEntropyBlock 3328 3440 (57255871/125000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3424 entropy_full_block_3424 (by norm_num) (by norm_num)
theorem entropy_full_block_3440 : ActualEntropyBlock 3440 3456 (8086791/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3440) (len:=16) (E:=(8086791/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3456 : ActualEntropyBlock 3328 3456 (32671331/62500000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3440 entropy_full_block_3440 (by norm_num) (by norm_num)
theorem entropy_full_chunk_26: ActualEntropyBlock 3328 3456 (32671331/62500000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3456
end Caloric.Actual
