import Caloric.ActualEntropyChunk07

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1024 : ActualEntropyBlock 1024 1040 (3032079/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1024) (len:=16) (E:=(3032079/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1040 : ActualEntropyBlock 1040 1056 (1511367/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1040) (len:=16) (E:=(1511367/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1056 : ActualEntropyBlock 1024 1056 (6054813/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1024 entropy_full_block_1040 (by norm_num) (by norm_num)
theorem entropy_full_block_1056 : ActualEntropyBlock 1056 1072 (1205467/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1056) (len:=16) (E:=(1205467/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1072 : ActualEntropyBlock 1024 1072 (18136961/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1056 entropy_full_block_1056 (by norm_num) (by norm_num)
theorem entropy_full_block_1072 : ActualEntropyBlock 1072 1088 (240389/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1072) (len:=16) (E:=(240389/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1088 : ActualEntropyBlock 1024 1088 (12073343/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1072 entropy_full_block_1072 (by norm_num) (by norm_num)
theorem entropy_full_block_1088 : ActualEntropyBlock 1088 1104 (5992611/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1088) (len:=16) (E:=(5992611/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1104 : ActualEntropyBlock 1024 1104 (30139297/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1088 entropy_full_block_1088 (by norm_num) (by norm_num)
theorem entropy_full_block_1104 : ActualEntropyBlock 1104 1120 (1493991/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1104) (len:=16) (E:=(1493991/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1120 : ActualEntropyBlock 1024 1120 (36115261/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1104 entropy_full_block_1104 (by norm_num) (by norm_num)
theorem entropy_full_block_1120 : ActualEntropyBlock 1120 1136 (74497/12500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1120) (len:=16) (E:=(74497/12500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1136 : ActualEntropyBlock 1024 1136 (42075021/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1120 entropy_full_block_1120 (by norm_num) (by norm_num)
theorem entropy_full_block_1136 : ActualEntropyBlock 1136 1152 (742997/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1136) (len:=16) (E:=(742997/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1152 : ActualEntropyBlock 1024 1152 (48018997/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1136 entropy_full_block_1136 (by norm_num) (by norm_num)
theorem entropy_full_chunk_8: ActualEntropyBlock 1024 1152 (48018997/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1152
end Caloric.Actual
