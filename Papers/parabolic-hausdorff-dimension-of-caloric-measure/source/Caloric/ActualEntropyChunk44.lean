import Caloric.ActualEntropyChunk43

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5632 : ActualEntropyBlock 5632 5648 (115547537/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5632) (len:=16) (E:=(115547537/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5648 : ActualEntropyBlock 5648 5664 (1145968841/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5648) (len:=16) (E:=(1145968841/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5664 : ActualEntropyBlock 5632 5664 (2301444211/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5632 entropy_full_block_5648 (by norm_num) (by norm_num)
theorem entropy_full_block_5664 : ActualEntropyBlock 5664 5680 (284186017/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5664) (len:=16) (E:=(284186017/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5680 : ActualEntropyBlock 5632 5680 (3438188279/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5664 entropy_full_block_5664 (by norm_num) (by norm_num)
theorem entropy_full_block_5680 : ActualEntropyBlock 5680 5696 (22555697/20000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5680) (len:=16) (E:=(22555697/20000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5696 : ActualEntropyBlock 5632 5696 (4565973129/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5680 entropy_full_block_5680 (by norm_num) (by norm_num)
theorem entropy_full_block_5696 : ActualEntropyBlock 5696 5712 (139884543/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5696) (len:=16) (E:=(139884543/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5712 : ActualEntropyBlock 5632 5712 (5685049473/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5696 entropy_full_block_5696 (by norm_num) (by norm_num)
theorem entropy_full_block_5712 : ActualEntropyBlock 5712 5728 (27765123/25000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5712) (len:=16) (E:=(27765123/25000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5728 : ActualEntropyBlock 5632 5728 (6795654393/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5712 entropy_full_block_5712 (by norm_num) (by norm_num)
theorem entropy_full_block_5728 : ActualEntropyBlock 5728 5744 (1102358033/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5728) (len:=16) (E:=(1102358033/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5744 : ActualEntropyBlock 5632 5744 (3949006213/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5728 entropy_full_block_5728 (by norm_num) (by norm_num)
theorem entropy_full_block_5744 : ActualEntropyBlock 5744 5760 (136790513/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5744) (len:=16) (E:=(136790513/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5760 : ActualEntropyBlock 5632 5760 (899233653/100000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5744 entropy_full_block_5744 (by norm_num) (by norm_num)
theorem entropy_full_chunk_44: ActualEntropyBlock 5632 5760 (899233653/100000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5760
end Caloric.Actual
