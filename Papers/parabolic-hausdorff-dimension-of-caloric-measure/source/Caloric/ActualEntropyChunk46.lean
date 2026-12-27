import Caloric.ActualEntropyChunk45

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5888 : ActualEntropyBlock 5888 5904 (128758101/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5888) (len:=16) (E:=(128758101/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5904 : ActualEntropyBlock 5904 5920 (1023680483/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5904) (len:=16) (E:=(1023680483/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5920 : ActualEntropyBlock 5888 5920 (2053745291/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5888 entropy_full_block_5904 (by norm_num) (by norm_num)
theorem entropy_full_block_5920 : ActualEntropyBlock 5920 5936 (508712347/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5920) (len:=16) (E:=(508712347/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5936 : ActualEntropyBlock 5888 5936 (614233997/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5920 entropy_full_block_5920 (by norm_num) (by norm_num)
theorem entropy_full_block_5936 : ActualEntropyBlock 5936 5952 (31602887/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5936) (len:=16) (E:=(31602887/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5952 : ActualEntropyBlock 5888 5952 (4082462369/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5936 entropy_full_block_5936 (by norm_num) (by norm_num)
theorem entropy_full_block_5952 : ActualEntropyBlock 5952 5968 (251319697/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5952) (len:=16) (E:=(251319697/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5968 : ActualEntropyBlock 5888 5968 (5087741157/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5952 entropy_full_block_5952 (by norm_num) (by norm_num)
theorem entropy_full_block_5968 : ActualEntropyBlock 5968 5984 (249844853/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5968) (len:=16) (E:=(249844853/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5984 : ActualEntropyBlock 5888 5984 (6087120569/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5968 entropy_full_block_5968 (by norm_num) (by norm_num)
theorem entropy_full_block_5984 : ActualEntropyBlock 5984 6000 (496795007/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5984) (len:=16) (E:=(496795007/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6000 : ActualEntropyBlock 5888 6000 (7080710583/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5984 entropy_full_block_5984 (by norm_num) (by norm_num)
theorem entropy_full_block_6000 : ActualEntropyBlock 6000 6016 (987906583/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6000) (len:=16) (E:=(987906583/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6016 : ActualEntropyBlock 5888 6016 (4034308583/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6000 entropy_full_block_6000 (by norm_num) (by norm_num)
theorem entropy_full_chunk_46: ActualEntropyBlock 5888 6016 (4034308583/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6016
end Caloric.Actual
