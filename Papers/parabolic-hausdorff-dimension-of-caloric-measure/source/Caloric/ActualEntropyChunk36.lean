import Caloric.ActualEntropyChunk35

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4608 : ActualEntropyBlock 4608 4624 (49643407/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4608) (len:=16) (E:=(49643407/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4624 : ActualEntropyBlock 4624 4640 (394765993/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4624) (len:=16) (E:=(394765993/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4640 : ActualEntropyBlock 4608 4640 (791913249/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4608 entropy_full_block_4624 (by norm_num) (by norm_num)
theorem entropy_full_block_4640 : ActualEntropyBlock 4640 4656 (392455311/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4640) (len:=16) (E:=(392455311/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4656 : ActualEntropyBlock 4608 4656 (14804607/12500000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4640 entropy_full_block_4640 (by norm_num) (by norm_num)
theorem entropy_full_block_4656 : ActualEntropyBlock 4656 4672 (390211147/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4656) (len:=16) (E:=(390211147/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4672 : ActualEntropyBlock 4608 4672 (1574579707/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4656 entropy_full_block_4656 (by norm_num) (by norm_num)
theorem entropy_full_block_4672 : ActualEntropyBlock 4672 4688 (15521191/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4672) (len:=16) (E:=(15521191/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4688 : ActualEntropyBlock 4608 4688 (981304741/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4672 entropy_full_block_4672 (by norm_num) (by norm_num)
theorem entropy_full_block_4688 : ActualEntropyBlock 4688 4704 (6029809/15625000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4688) (len:=16) (E:=(6029809/15625000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4704 : ActualEntropyBlock 4608 4704 (1174258629/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4688 entropy_full_block_4688 (by norm_num) (by norm_num)
theorem entropy_full_block_4704 : ActualEntropyBlock 4704 4720 (95960501/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4704) (len:=16) (E:=(95960501/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4720 : ActualEntropyBlock 4608 4720 (1366179631/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4704 entropy_full_block_4704 (by norm_num) (by norm_num)
theorem entropy_full_block_4720 : ActualEntropyBlock 4720 4736 (190914777/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4720) (len:=16) (E:=(190914777/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4736 : ActualEntropyBlock 4608 4736 (194636801/62500000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4720 entropy_full_block_4720 (by norm_num) (by norm_num)
theorem entropy_full_chunk_36: ActualEntropyBlock 4608 4736 (194636801/62500000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4736
end Caloric.Actual
