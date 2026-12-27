import Caloric.ActualEntropyChunk53

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6912 : ActualEntropyBlock 6912 6928 (119925413/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6912) (len:=16) (E:=(119925413/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6928 : ActualEntropyBlock 6928 6944 (148336177/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6928) (len:=16) (E:=(148336177/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6944 : ActualEntropyBlock 6912 6944 (1192971773/250000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6912 entropy_full_block_6928 (by norm_num) (by norm_num)
theorem entropy_full_block_6944 : ActualEntropyBlock 6944 6960 (2348768251/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6944) (len:=16) (E:=(2348768251/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6960 : ActualEntropyBlock 6912 6960 (7120655343/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6944 entropy_full_block_6944 (by norm_num) (by norm_num)
theorem entropy_full_block_6960 : ActualEntropyBlock 6960 6976 (581164073/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6960) (len:=16) (E:=(581164073/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6976 : ActualEntropyBlock 6912 6976 (1889062327/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6960 entropy_full_block_6960 (by norm_num) (by norm_num)
theorem entropy_full_block_6976 : ActualEntropyBlock 6976 6992 (71906997/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6976) (len:=16) (E:=(71906997/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6992 : ActualEntropyBlock 6912 6992 (11746335539/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6976 entropy_full_block_6976 (by norm_num) (by norm_num)
theorem entropy_full_block_6992 : ActualEntropyBlock 6992 7008 (2277853111/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6992) (len:=16) (E:=(2277853111/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7008 : ActualEntropyBlock 6912 7008 (280483773/20000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6992 entropy_full_block_6992 (by norm_num) (by norm_num)
theorem entropy_full_block_7008 : ActualEntropyBlock 7008 7024 (2255126941/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7008) (len:=16) (E:=(2255126941/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7024 : ActualEntropyBlock 6912 7024 (16279315591/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7008 entropy_full_block_7008 (by norm_num) (by norm_num)
theorem entropy_full_block_7024 : ActualEntropyBlock 7024 7040 (2232829349/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7024) (len:=16) (E:=(2232829349/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7040 : ActualEntropyBlock 6912 7040 (925607247/50000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7024 entropy_full_block_7024 (by norm_num) (by norm_num)
theorem entropy_full_chunk_54: ActualEntropyBlock 6912 7040 (925607247/50000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7040
end Caloric.Actual
