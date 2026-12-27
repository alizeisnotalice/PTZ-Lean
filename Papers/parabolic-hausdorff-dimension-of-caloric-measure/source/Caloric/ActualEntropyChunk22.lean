import Caloric.ActualEntropyChunk21

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2816 : ActualEntropyBlock 2816 2832 (36391751/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2816) (len:=16) (E:=(36391751/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2832 : ActualEntropyBlock 2832 2848 (3629159/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2832) (len:=16) (E:=(3629159/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2848 : ActualEntropyBlock 2816 2848 (72683341/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2816 entropy_full_block_2832 (by norm_num) (by norm_num)
theorem entropy_full_block_2848 : ActualEntropyBlock 2848 2864 (7238689/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2848) (len:=16) (E:=(7238689/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2864 : ActualEntropyBlock 2816 2864 (54438393/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2848 entropy_full_block_2848 (by norm_num) (by norm_num)
theorem entropy_full_block_2864 : ActualEntropyBlock 2864 2880 (36097237/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2864) (len:=16) (E:=(36097237/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2880 : ActualEntropyBlock 2816 2880 (144974023/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2864 entropy_full_block_2864 (by norm_num) (by norm_num)
theorem entropy_full_block_2880 : ActualEntropyBlock 2880 2896 (36002891/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2880) (len:=16) (E:=(36002891/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2896 : ActualEntropyBlock 2816 2896 (90488457/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2880 entropy_full_block_2880 (by norm_num) (by norm_num)
theorem entropy_full_block_2896 : ActualEntropyBlock 2896 2912 (561099/15625000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2896) (len:=16) (E:=(561099/15625000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2912 : ActualEntropyBlock 2816 2912 (867549/4000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2896 entropy_full_block_2896 (by norm_num) (by norm_num)
theorem entropy_full_block_2912 : ActualEntropyBlock 2912 2928 (17909753/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2912) (len:=16) (E:=(17909753/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2928 : ActualEntropyBlock 2816 2928 (63176689/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2912 entropy_full_block_2912 (by norm_num) (by norm_num)
theorem entropy_full_block_2928 : ActualEntropyBlock 2928 2944 (1116573/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2928) (len:=16) (E:=(1116573/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2944 : ActualEntropyBlock 2816 2944 (72109273/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2928 entropy_full_block_2928 (by norm_num) (by norm_num)
theorem entropy_full_chunk_22: ActualEntropyBlock 2816 2944 (72109273/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2944
end Caloric.Actual
