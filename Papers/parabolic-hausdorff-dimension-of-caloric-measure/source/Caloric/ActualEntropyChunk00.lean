import Caloric.ActualEntropyCertificateConst

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_0 : ActualEntropyBlock 0 16 (1727573/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=0) (len:=16) (E:=(1727573/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_16 : ActualEntropyBlock 16 32 (861447/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=16) (len:=16) (E:=(861447/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_32 : ActualEntropyBlock 0 32 (3450467/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_0 entropy_full_block_16 (by norm_num) (by norm_num)
theorem entropy_full_block_32 : ActualEntropyBlock 32 48 (343671/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=32) (len:=16) (E:=(343671/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_48 : ActualEntropyBlock 0 48 (2584411/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_32 entropy_full_block_32 (by norm_num) (by norm_num)
theorem entropy_full_block_48 : ActualEntropyBlock 48 64 (1713947/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=48) (len:=16) (E:=(1713947/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_64 : ActualEntropyBlock 0 64 (6882769/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_48 entropy_full_block_48 (by norm_num) (by norm_num)
theorem entropy_full_block_64 : ActualEntropyBlock 64 80 (53427/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=64) (len:=16) (E:=(53427/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_80 : ActualEntropyBlock 0 80 (8592433/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_64 entropy_full_block_64 (by norm_num) (by norm_num)
theorem entropy_full_block_80 : ActualEntropyBlock 80 96 (1705497/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=80) (len:=16) (E:=(1705497/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_96 : ActualEntropyBlock 0 96 (1029793/100000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_80 entropy_full_block_80 (by norm_num) (by norm_num)
theorem entropy_full_block_96 : ActualEntropyBlock 96 112 (850721/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=96) (len:=16) (E:=(850721/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_112 : ActualEntropyBlock 0 112 (2999843/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_96 entropy_full_block_96 (by norm_num) (by norm_num)
theorem entropy_full_block_112 : ActualEntropyBlock 112 128 (1697491/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=112) (len:=16) (E:=(1697491/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_128 : ActualEntropyBlock 0 128 (13696863/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_112 entropy_full_block_112 (by norm_num) (by norm_num)
theorem entropy_full_chunk_0: ActualEntropyBlock 0 128 (13696863/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_128
end Caloric.Actual
