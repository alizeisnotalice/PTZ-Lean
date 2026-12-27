import Caloric.ActualEntropyChunk27

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3584 : ActualEntropyBlock 3584 3600 (63181269/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3584) (len:=16) (E:=(63181269/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3600 : ActualEntropyBlock 3600 3616 (25153283/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3600) (len:=16) (E:=(25153283/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3616 : ActualEntropyBlock 3584 3616 (252128953/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3584 entropy_full_block_3600 (by norm_num) (by norm_num)
theorem entropy_full_block_3616 : ActualEntropyBlock 3616 3632 (125187981/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3616) (len:=16) (E:=(125187981/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3632 : ActualEntropyBlock 3584 3632 (188658467/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3616 entropy_full_block_3616 (by norm_num) (by norm_num)
theorem entropy_full_block_3632 : ActualEntropyBlock 3632 3648 (62313109/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3632) (len:=16) (E:=(62313109/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3648 : ActualEntropyBlock 3584 3648 (31371447/62500000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3632 entropy_full_block_3632 (by norm_num) (by norm_num)
theorem entropy_full_block_3648 : ActualEntropyBlock 3648 3664 (124080189/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3648) (len:=16) (E:=(124080189/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3664 : ActualEntropyBlock 3584 3664 (626023341/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3648 entropy_full_block_3648 (by norm_num) (by norm_num)
theorem entropy_full_block_3664 : ActualEntropyBlock 3664 3680 (123549039/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3664) (len:=16) (E:=(123549039/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3680 : ActualEntropyBlock 3584 3680 (37478619/50000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3664 entropy_full_block_3664 (by norm_num) (by norm_num)
theorem entropy_full_block_3680 : ActualEntropyBlock 3680 3696 (15378997/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3680) (len:=16) (E:=(15378997/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3696 : ActualEntropyBlock 3584 3696 (218151089/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3680 entropy_full_block_3680 (by norm_num) (by norm_num)
theorem entropy_full_block_3696 : ActualEntropyBlock 3696 3712 (122528273/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3696) (len:=16) (E:=(122528273/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3712 : ActualEntropyBlock 3584 3712 (995132629/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3696 entropy_full_block_3696 (by norm_num) (by norm_num)
theorem entropy_full_chunk_28: ActualEntropyBlock 3584 3712 (995132629/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3712
end Caloric.Actual
