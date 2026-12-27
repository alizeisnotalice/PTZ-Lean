import Caloric.ActualEntropyChunk06

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_896 : ActualEntropyBlock 896 912 (3073459/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=896) (len:=16) (E:=(3073459/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_912 : ActualEntropyBlock 912 928 (122723/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=912) (len:=16) (E:=(122723/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_928 : ActualEntropyBlock 896 928 (3070767/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_896 entropy_full_block_912 (by norm_num) (by norm_num)
theorem entropy_full_block_928 : ActualEntropyBlock 928 944 (2991/976562500:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=928) (len:=16) (E:=(2991/976562500:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_944 : ActualEntropyBlock 896 944 (4602159/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_928 entropy_full_block_928 (by norm_num) (by norm_num)
theorem entropy_full_block_944 : ActualEntropyBlock 944 960 (3057583/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=944) (len:=16) (E:=(3057583/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_960 : ActualEntropyBlock 896 960 (12261901/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_944 entropy_full_block_944 (by norm_num) (by norm_num)
theorem entropy_full_block_960 : ActualEntropyBlock 960 976 (3052469/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=960) (len:=16) (E:=(3052469/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_976 : ActualEntropyBlock 896 976 (1531437/100000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_960 entropy_full_block_960 (by norm_num) (by norm_num)
theorem entropy_full_block_976 : ActualEntropyBlock 976 992 (38093/12500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=976) (len:=16) (E:=(38093/12500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_992 : ActualEntropyBlock 896 992 (1836181/100000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_976 entropy_full_block_976 (by norm_num) (by norm_num)
theorem entropy_full_block_992 : ActualEntropyBlock 992 1008 (3042493/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=992) (len:=16) (E:=(3042493/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1008 : ActualEntropyBlock 896 1008 (21404303/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_992 entropy_full_block_992 (by norm_num) (by norm_num)
theorem entropy_full_block_1008 : ActualEntropyBlock 1008 1024 (379703/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1008) (len:=16) (E:=(379703/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1024 : ActualEntropyBlock 896 1024 (24441927/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1008 entropy_full_block_1008 (by norm_num) (by norm_num)
theorem entropy_full_chunk_7: ActualEntropyBlock 896 1024 (24441927/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1024
end Caloric.Actual
