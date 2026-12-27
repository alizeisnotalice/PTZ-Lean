import Caloric.ActualEntropyChunk13

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1792 : ActualEntropyBlock 1792 1808 (337177/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1792) (len:=16) (E:=(337177/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1808 : ActualEntropyBlock 1808 1824 (10764601/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1808) (len:=16) (E:=(10764601/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1824 : ActualEntropyBlock 1792 1824 (4310853/200000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1792 entropy_full_block_1808 (by norm_num) (by norm_num)
theorem entropy_full_block_1824 : ActualEntropyBlock 1824 1840 (2685011/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1824) (len:=16) (E:=(2685011/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1840 : ActualEntropyBlock 1792 1840 (32294309/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1824 entropy_full_block_1824 (by norm_num) (by norm_num)
theorem entropy_full_block_1840 : ActualEntropyBlock 1840 1856 (2678993/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1840) (len:=16) (E:=(2678993/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1856 : ActualEntropyBlock 1792 1856 (43010281/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1840 entropy_full_block_1840 (by norm_num) (by norm_num)
theorem entropy_full_block_1856 : ActualEntropyBlock 1856 1872 (5346183/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1856) (len:=16) (E:=(5346183/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1872 : ActualEntropyBlock 1792 1872 (53702647/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1856 entropy_full_block_1856 (by norm_num) (by norm_num)
theorem entropy_full_block_1872 : ActualEntropyBlock 1872 1888 (1333651/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1872) (len:=16) (E:=(1333651/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1888 : ActualEntropyBlock 1792 1888 (12874371/200000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1872 entropy_full_block_1872 (by norm_num) (by norm_num)
theorem entropy_full_block_1888 : ActualEntropyBlock 1888 1904 (5323241/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1888) (len:=16) (E:=(5323241/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1904 : ActualEntropyBlock 1792 1904 (75018337/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1888 entropy_full_block_1888 (by norm_num) (by norm_num)
theorem entropy_full_block_1904 : ActualEntropyBlock 1904 1920 (10624173/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1904) (len:=16) (E:=(10624173/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1920 : ActualEntropyBlock 1792 1920 (8564251/100000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1904 entropy_full_block_1904 (by norm_num) (by norm_num)
theorem entropy_full_chunk_14: ActualEntropyBlock 1792 1920 (8564251/100000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1920
end Caloric.Actual
