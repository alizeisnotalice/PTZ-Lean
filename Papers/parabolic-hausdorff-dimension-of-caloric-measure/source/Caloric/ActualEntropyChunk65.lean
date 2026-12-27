import Caloric.ActualEntropyChunk64

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8320 : ActualEntropyBlock 8320 8336 (1145204419/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8320) (len:=16) (E:=(1145204419/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8336 : ActualEntropyBlock 8336 8352 (132996899/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8336) (len:=16) (E:=(132996899/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8352 : ActualEntropyBlock 8320 8352 (2209179611/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8320 entropy_full_block_8336 (by norm_num) (by norm_num)
theorem entropy_full_block_8352 : ActualEntropyBlock 8352 8368 (1971950123/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8352) (len:=16) (E:=(1971950123/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8368 : ActualEntropyBlock 8320 8368 (1278061869/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8352 entropy_full_block_8352 (by norm_num) (by norm_num)
theorem entropy_full_block_8368 : ActualEntropyBlock 8368 8384 (911051669/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8368) (len:=16) (E:=(911051669/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8384 : ActualEntropyBlock 8320 8384 (8212412683/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8368 entropy_full_block_8368 (by norm_num) (by norm_num)
theorem entropy_full_block_8384 : ActualEntropyBlock 8384 8400 (209765601/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8384) (len:=16) (E:=(209765601/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8400 : ActualEntropyBlock 8320 8400 (9890537491/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8384 entropy_full_block_8384 (by norm_num) (by norm_num)
theorem entropy_full_block_8400 : ActualEntropyBlock 8400 8416 (1539747131/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8400) (len:=16) (E:=(1539747131/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8416 : ActualEntropyBlock 8320 8416 (5715142311/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8400 entropy_full_block_8400 (by norm_num) (by norm_num)
theorem entropy_full_block_8416 : ActualEntropyBlock 8416 8432 (87919951/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8416) (len:=16) (E:=(87919951/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8432 : ActualEntropyBlock 8320 8432 (6418501919/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8416 entropy_full_block_8416 (by norm_num) (by norm_num)
theorem entropy_full_block_8432 : ActualEntropyBlock 8432 8448 (639402473/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8432) (len:=16) (E:=(639402473/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8448 : ActualEntropyBlock 8320 8448 (882238049/62500000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8432 entropy_full_block_8432 (by norm_num) (by norm_num)
theorem entropy_full_chunk_65: ActualEntropyBlock 8320 8448 (882238049/62500000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8448
end Caloric.Actual
