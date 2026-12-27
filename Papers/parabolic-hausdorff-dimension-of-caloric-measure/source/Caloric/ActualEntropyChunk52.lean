import Caloric.ActualEntropyChunk51

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6656 : ActualEntropyBlock 6656 6672 (289423833/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6656) (len:=16) (E:=(289423833/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6672 : ActualEntropyBlock 6672 6688 (2856550627/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6672) (len:=16) (E:=(2856550627/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6688 : ActualEntropyBlock 6656 6688 (5750788957/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6656 entropy_full_block_6672 (by norm_num) (by norm_num)
theorem entropy_full_block_6688 : ActualEntropyBlock 6688 6704 (563998709/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6688) (len:=16) (E:=(563998709/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6704 : ActualEntropyBlock 6656 6704 (4285391251/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6688 entropy_full_block_6688 (by norm_num) (by norm_num)
theorem entropy_full_block_6704 : ActualEntropyBlock 6704 6720 (348062807/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6704) (len:=16) (E:=(348062807/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6720 : ActualEntropyBlock 6656 6720 (5677642479/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6704 entropy_full_block_6704 (by norm_num) (by norm_num)
theorem entropy_full_block_6720 : ActualEntropyBlock 6720 6736 (2750018147/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6720) (len:=16) (E:=(2750018147/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6736 : ActualEntropyBlock 6656 6736 (2821060621/200000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6720 entropy_full_block_6720 (by norm_num) (by norm_num)
theorem entropy_full_block_6736 : ActualEntropyBlock 6736 6752 (679121557/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6736) (len:=16) (E:=(679121557/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6752 : ActualEntropyBlock 6656 6752 (16821789333/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6736 entropy_full_block_6736 (by norm_num) (by norm_num)
theorem entropy_full_block_6752 : ActualEntropyBlock 6752 6768 (167741039/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6752) (len:=16) (E:=(167741039/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6768 : ActualEntropyBlock 6656 6768 (19505645957/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6752 entropy_full_block_6752 (by norm_num) (by norm_num)
theorem entropy_full_block_6768 : ActualEntropyBlock 6768 6784 (2652083127/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6768) (len:=16) (E:=(2652083127/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6784 : ActualEntropyBlock 6656 6784 (5539432271/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6768 entropy_full_block_6768 (by norm_num) (by norm_num)
theorem entropy_full_chunk_52: ActualEntropyBlock 6656 6784 (5539432271/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6784
end Caloric.Actual
