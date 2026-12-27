import Caloric.ActualEntropyChunk36

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4736 : ActualEntropyBlock 4736 4752 (189933871/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4736) (len:=16) (E:=(189933871/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4752 : ActualEntropyBlock 4752 4768 (188977041/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4752) (len:=16) (E:=(188977041/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4768 : ActualEntropyBlock 4736 4768 (5920483/7812500000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4736 entropy_full_block_4752 (by norm_num) (by norm_num)
theorem entropy_full_block_4768 : ActualEntropyBlock 4768 4784 (188043133/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4768) (len:=16) (E:=(188043133/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4784 : ActualEntropyBlock 4736 4784 (113390809/100000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4768 entropy_full_block_4768 (by norm_num) (by norm_num)
theorem entropy_full_block_4784 : ActualEntropyBlock 4784 4800 (374262149/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4784) (len:=16) (E:=(374262149/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4800 : ActualEntropyBlock 4736 4800 (1508170239/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4784 entropy_full_block_4784 (by norm_num) (by norm_num)
theorem entropy_full_block_4800 : ActualEntropyBlock 4800 4816 (93119933/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4800) (len:=16) (E:=(93119933/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4816 : ActualEntropyBlock 4736 4816 (1880649971/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4800 entropy_full_block_4800 (by norm_num) (by norm_num)
theorem entropy_full_block_4816 : ActualEntropyBlock 4816 4832 (370737151/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4816) (len:=16) (E:=(370737151/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4832 : ActualEntropyBlock 4736 4832 (1125693561/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4816 entropy_full_block_4816 (by norm_num) (by norm_num)
theorem entropy_full_block_4832 : ActualEntropyBlock 4832 4848 (46129083/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4832) (len:=16) (E:=(46129083/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4848 : ActualEntropyBlock 4736 4848 (1310209893/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4832 entropy_full_block_4832 (by norm_num) (by norm_num)
theorem entropy_full_block_4848 : ActualEntropyBlock 4848 4864 (367364641/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4848) (len:=16) (E:=(367364641/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4864 : ActualEntropyBlock 4736 4864 (2987784427/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4848 entropy_full_block_4848 (by norm_num) (by norm_num)
theorem entropy_full_chunk_37: ActualEntropyBlock 4736 4864 (2987784427/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4864
end Caloric.Actual
