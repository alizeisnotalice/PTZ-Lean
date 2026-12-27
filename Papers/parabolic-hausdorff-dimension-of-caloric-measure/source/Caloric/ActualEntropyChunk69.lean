import Caloric.ActualEntropyChunk68

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8832 : ActualEntropyBlock 8832 8848 (-2187839577/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8832) (len:=16) (E:=(-2187839577/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8848 : ActualEntropyBlock 8848 8864 (-58062139/25000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8848) (len:=16) (E:=(-58062139/25000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8864 : ActualEntropyBlock 8832 8864 (-4510325137/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8832 entropy_full_block_8848 (by norm_num) (by norm_num)
theorem entropy_full_block_8864 : ActualEntropyBlock 8864 8880 (-305853871/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8864) (len:=16) (E:=(-305853871/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8880 : ActualEntropyBlock 8832 8880 (-1391431221/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8864 entropy_full_block_8864 (by norm_num) (by norm_num)
theorem entropy_full_block_8880 : ActualEntropyBlock 8880 8896 (-128077847/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8880) (len:=16) (E:=(-128077847/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8896 : ActualEntropyBlock 8832 8896 (-1903742609/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8880 entropy_full_block_8880 (by norm_num) (by norm_num)
theorem entropy_full_block_8896 : ActualEntropyBlock 8896 8912 (-666824237/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8896) (len:=16) (E:=(-666824237/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8912 : ActualEntropyBlock 8832 8912 (-12186009993/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8896 entropy_full_block_8896 (by norm_num) (by norm_num)
theorem entropy_full_block_8912 : ActualEntropyBlock 8912 8928 (-4319751/1562500000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8912) (len:=16) (E:=(-4319751/1562500000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8928 : ActualEntropyBlock 8832 8928 (-14950650633/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8912 entropy_full_block_8912 (by norm_num) (by norm_num)
theorem entropy_full_block_8928 : ActualEntropyBlock 8928 8944 (-2854137303/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8928) (len:=16) (E:=(-2854137303/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8944 : ActualEntropyBlock 8832 8944 (-556399623/31250000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8928 entropy_full_block_8928 (by norm_num) (by norm_num)
theorem entropy_full_block_8944 : ActualEntropyBlock 8944 8960 (-1468149499/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8944) (len:=16) (E:=(-1468149499/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8960 : ActualEntropyBlock 8832 8960 (-10370543467/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8944 entropy_full_block_8944 (by norm_num) (by norm_num)
theorem entropy_full_chunk_69: ActualEntropyBlock 8832 8960 (-10370543467/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8960
end Caloric.Actual
