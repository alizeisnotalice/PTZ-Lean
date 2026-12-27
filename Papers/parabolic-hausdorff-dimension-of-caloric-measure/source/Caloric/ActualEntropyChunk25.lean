import Caloric.ActualEntropyChunk24

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3200 : ActualEntropyBlock 3200 3216 (33893187/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3200) (len:=16) (E:=(33893187/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3216 : ActualEntropyBlock 3216 3232 (6754677/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3216) (len:=16) (E:=(6754677/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3232 : ActualEntropyBlock 3200 3232 (16916643/125000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3200 entropy_full_block_3216 (by norm_num) (by norm_num)
theorem entropy_full_block_3232 : ActualEntropyBlock 3232 3248 (33656457/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3232) (len:=16) (E:=(33656457/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3248 : ActualEntropyBlock 3200 3248 (101323029/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3232 entropy_full_block_3232 (by norm_num) (by norm_num)
theorem entropy_full_block_3248 : ActualEntropyBlock 3248 3264 (67084537/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3248) (len:=16) (E:=(67084537/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3264 : ActualEntropyBlock 3200 3264 (53946119/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3248 entropy_full_block_3248 (by norm_num) (by norm_num)
theorem entropy_full_block_3264 : ActualEntropyBlock 3264 3280 (66861387/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3264) (len:=16) (E:=(66861387/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3280 : ActualEntropyBlock 3200 3280 (168295991/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3264 entropy_full_block_3264 (by norm_num) (by norm_num)
theorem entropy_full_block_3280 : ActualEntropyBlock 3280 3296 (6664323/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3280) (len:=16) (E:=(6664323/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3296 : ActualEntropyBlock 3200 3296 (100808803/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3280 entropy_full_block_3280 (by norm_num) (by norm_num)
theorem entropy_full_block_3296 : ActualEntropyBlock 3296 3312 (66429849/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3296) (len:=16) (E:=(66429849/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3312 : ActualEntropyBlock 3200 3312 (469665061/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3296 entropy_full_block_3296 (by norm_num) (by norm_num)
theorem entropy_full_block_3312 : ActualEntropyBlock 3312 3328 (66221037/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3312) (len:=16) (E:=(66221037/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3328 : ActualEntropyBlock 3200 3328 (267943049/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3312 entropy_full_block_3312 (by norm_num) (by norm_num)
theorem entropy_full_chunk_25: ActualEntropyBlock 3200 3328 (267943049/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3328
end Caloric.Actual
