import Caloric.ActualEntropyChunk52

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6784 : ActualEntropyBlock 6784 6800 (2621123011/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6784) (len:=16) (E:=(2621123011/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6800 : ActualEntropyBlock 6800 6816 (1295468343/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6800) (len:=16) (E:=(1295468343/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6816 : ActualEntropyBlock 6784 6816 (5212059697/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6784 entropy_full_block_6800 (by norm_num) (by norm_num)
theorem entropy_full_block_6816 : ActualEntropyBlock 6816 6832 (2561487403/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6816) (len:=16) (E:=(2561487403/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6832 : ActualEntropyBlock 6784 6832 (77735471/10000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6816 entropy_full_block_6816 (by norm_num) (by norm_num)
theorem entropy_full_block_6832 : ActualEntropyBlock 6832 6848 (506548197/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6832) (len:=16) (E:=(506548197/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6848 : ActualEntropyBlock 6784 6848 (2061257617/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6832 entropy_full_block_6832 (by norm_num) (by norm_num)
theorem entropy_full_block_6848 : ActualEntropyBlock 6848 6864 (313083199/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6848) (len:=16) (E:=(313083199/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6864 : ActualEntropyBlock 6784 6864 (12810953677/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6848 entropy_full_block_6848 (by norm_num) (by norm_num)
theorem entropy_full_block_6864 : ActualEntropyBlock 6864 6880 (619307879/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6864) (len:=16) (E:=(619307879/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6880 : ActualEntropyBlock 6784 6880 (15288185193/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6864 entropy_full_block_6864 (by norm_num) (by norm_num)
theorem entropy_full_block_6880 : ActualEntropyBlock 6880 6896 (245041099/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6880) (len:=16) (E:=(245041099/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6896 : ActualEntropyBlock 6784 6896 (17738596183/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6880 entropy_full_block_6880 (by norm_num) (by norm_num)
theorem entropy_full_block_6896 : ActualEntropyBlock 6896 6912 (303022253/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6896) (len:=16) (E:=(303022253/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6912 : ActualEntropyBlock 6784 6912 (20162774207/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6896 entropy_full_block_6896 (by norm_num) (by norm_num)
theorem entropy_full_chunk_53: ActualEntropyBlock 6784 6912 (20162774207/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6912
end Caloric.Actual
