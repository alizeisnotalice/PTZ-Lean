import Caloric.ActualEntropyChunk20

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2688 : ActualEntropyBlock 2688 2704 (9319267/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2688) (len:=16) (E:=(9319267/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2704 : ActualEntropyBlock 2704 2720 (37157203/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2704) (len:=16) (E:=(37157203/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2720 : ActualEntropyBlock 2688 2720 (74434271/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2688 entropy_full_block_2704 (by norm_num) (by norm_num)
theorem entropy_full_block_2720 : ActualEntropyBlock 2720 2736 (7408043/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2720) (len:=16) (E:=(7408043/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2736 : ActualEntropyBlock 2688 2736 (55737243/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2720 entropy_full_block_2720 (by norm_num) (by norm_num)
theorem entropy_full_block_2736 : ActualEntropyBlock 2736 2752 (36925969/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2736) (len:=16) (E:=(36925969/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2752 : ActualEntropyBlock 2688 2752 (29680091/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2736 entropy_full_block_2736 (by norm_num) (by norm_num)
theorem entropy_full_block_2752 : ActualEntropyBlock 2752 2768 (36814339/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2752) (len:=16) (E:=(36814339/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2768 : ActualEntropyBlock 2688 2768 (92607397/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2752 entropy_full_block_2752 (by norm_num) (by norm_num)
theorem entropy_full_block_2768 : ActualEntropyBlock 2768 2784 (4588151/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2768) (len:=16) (E:=(4588151/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2784 : ActualEntropyBlock 2688 2784 (110960001/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2768 entropy_full_block_2768 (by norm_num) (by norm_num)
theorem entropy_full_block_2784 : ActualEntropyBlock 2784 2800 (36598467/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2784) (len:=16) (E:=(36598467/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2800 : ActualEntropyBlock 2688 2800 (258518469/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2784 entropy_full_block_2784 (by norm_num) (by norm_num)
theorem entropy_full_block_2800 : ActualEntropyBlock 2800 2816 (36494013/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2800) (len:=16) (E:=(36494013/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2816 : ActualEntropyBlock 2688 2816 (147506241/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2800 entropy_full_block_2800 (by norm_num) (by norm_num)
theorem entropy_full_chunk_21: ActualEntropyBlock 2688 2816 (147506241/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2816
end Caloric.Actual
