import Caloric.ActualEntropyChunk28

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3712 : ActualEntropyBlock 3712 3728 (15254657/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3712) (len:=16) (E:=(15254657/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3728 : ActualEntropyBlock 3728 3744 (60779151/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3728) (len:=16) (E:=(60779151/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3744 : ActualEntropyBlock 3712 3744 (121797779/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3712 entropy_full_block_3728 (by norm_num) (by norm_num)
theorem entropy_full_block_3744 : ActualEntropyBlock 3744 3760 (121090831/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3744) (len:=16) (E:=(121090831/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3760 : ActualEntropyBlock 3712 3760 (364686389/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3744 entropy_full_block_3744 (by norm_num) (by norm_num)
theorem entropy_full_block_3760 : ActualEntropyBlock 3760 3776 (120634307/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3760) (len:=16) (E:=(120634307/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3776 : ActualEntropyBlock 3712 3776 (60665087/125000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3760 entropy_full_block_3760 (by norm_num) (by norm_num)
theorem entropy_full_block_3776 : ActualEntropyBlock 3776 3792 (30047057/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3776) (len:=16) (E:=(30047057/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3792 : ActualEntropyBlock 3712 3792 (151377231/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3776 entropy_full_block_3776 (by norm_num) (by norm_num)
theorem entropy_full_block_3792 : ActualEntropyBlock 3792 3808 (59876063/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3792) (len:=16) (E:=(59876063/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3808 : ActualEntropyBlock 3712 3808 (14505221/20000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3792 entropy_full_block_3792 (by norm_num) (by norm_num)
theorem entropy_full_block_3808 : ActualEntropyBlock 3808 3824 (23865113/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3808) (len:=16) (E:=(23865113/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3824 : ActualEntropyBlock 3712 3824 (168917323/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3808 entropy_full_block_3808 (by norm_num) (by norm_num)
theorem entropy_full_block_3824 : ActualEntropyBlock 3824 3840 (14863517/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3824) (len:=16) (E:=(14863517/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3840 : ActualEntropyBlock 3712 3840 (963494751/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3824 entropy_full_block_3824 (by norm_num) (by norm_num)
theorem entropy_full_chunk_29: ActualEntropyBlock 3712 3840 (963494751/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3840
end Caloric.Actual
