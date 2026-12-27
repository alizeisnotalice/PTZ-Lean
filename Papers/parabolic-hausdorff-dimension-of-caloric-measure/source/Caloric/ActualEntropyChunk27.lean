import Caloric.ActualEntropyChunk26

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3456 : ActualEntropyBlock 3456 3472 (64519261/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3456) (len:=16) (E:=(64519261/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3472 : ActualEntropyBlock 3472 3488 (64347281/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3472) (len:=16) (E:=(64347281/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3488 : ActualEntropyBlock 3456 3488 (64433271/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3456 entropy_full_block_3472 (by norm_num) (by norm_num)
theorem entropy_full_block_3488 : ActualEntropyBlock 3488 3504 (64178283/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3488) (len:=16) (E:=(64178283/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3504 : ActualEntropyBlock 3456 3504 (7721793/40000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3488 entropy_full_block_3488 (by norm_num) (by norm_num)
theorem entropy_full_block_3504 : ActualEntropyBlock 3504 3520 (64012163/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3504) (len:=16) (E:=(64012163/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3520 : ActualEntropyBlock 3456 3520 (64264247/250000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3504 entropy_full_block_3504 (by norm_num) (by norm_num)
theorem entropy_full_block_3520 : ActualEntropyBlock 3520 3536 (63848827/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3520) (len:=16) (E:=(63848827/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3536 : ActualEntropyBlock 3456 3536 (64181163/200000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3520 entropy_full_block_3520 (by norm_num) (by norm_num)
theorem entropy_full_block_3536 : ActualEntropyBlock 3536 3552 (63688181/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3536) (len:=16) (E:=(63688181/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3552 : ActualEntropyBlock 3456 3552 (96148499/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3536 entropy_full_block_3536 (by norm_num) (by norm_num)
theorem entropy_full_block_3552 : ActualEntropyBlock 3552 3568 (63530139/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3552) (len:=16) (E:=(63530139/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3568 : ActualEntropyBlock 3456 3568 (89624827/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3552 entropy_full_block_3552 (by norm_num) (by norm_num)
theorem entropy_full_block_3568 : ActualEntropyBlock 3568 3584 (31687309/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3568) (len:=16) (E:=(31687309/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3584 : ActualEntropyBlock 3456 3584 (511498753/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3568 entropy_full_block_3568 (by norm_num) (by norm_num)
theorem entropy_full_chunk_27: ActualEntropyBlock 3456 3584 (511498753/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3584
end Caloric.Actual
