import Caloric.ActualEntropyChunk37

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4864 : ActualEntropyBlock 4864 4880 (73146311/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4864) (len:=16) (E:=(73146311/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4880 : ActualEntropyBlock 4880 4896 (364131971/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4880) (len:=16) (E:=(364131971/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4896 : ActualEntropyBlock 4864 4896 (364931763/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4864 entropy_full_block_4880 (by norm_num) (by norm_num)
theorem entropy_full_block_4896 : ActualEntropyBlock 4896 4912 (362564543/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4896) (len:=16) (E:=(362564543/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4912 : ActualEntropyBlock 4864 4912 (1092428069/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4896 entropy_full_block_4896 (by norm_num) (by norm_num)
theorem entropy_full_block_4912 : ActualEntropyBlock 4912 4928 (361028003/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4912) (len:=16) (E:=(361028003/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4928 : ActualEntropyBlock 4864 4928 (181682009/125000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4912 entropy_full_block_4912 (by norm_num) (by norm_num)
theorem entropy_full_block_4928 : ActualEntropyBlock 4928 4944 (359521157/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4928) (len:=16) (E:=(359521157/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4944 : ActualEntropyBlock 4864 4944 (1812977229/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4928 entropy_full_block_4928 (by norm_num) (by norm_num)
theorem entropy_full_block_4944 : ActualEntropyBlock 4944 4960 (279721/781250000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4944) (len:=16) (E:=(279721/781250000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4960 : ActualEntropyBlock 4864 4960 (2171020109/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4944 entropy_full_block_4944 (by norm_num) (by norm_num)
theorem entropy_full_block_4960 : ActualEntropyBlock 4960 4976 (89148027/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4960) (len:=16) (E:=(89148027/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4976 : ActualEntropyBlock 4864 4976 (2527612217/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4960 entropy_full_block_4960 (by norm_num) (by norm_num)
theorem entropy_full_block_4976 : ActualEntropyBlock 4976 4992 (355167837/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4976) (len:=16) (E:=(355167837/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4992 : ActualEntropyBlock 4864 4992 (1441390027/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4976 entropy_full_block_4976 (by norm_num) (by norm_num)
theorem entropy_full_chunk_38: ActualEntropyBlock 4864 4992 (1441390027/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4992
end Caloric.Actual
