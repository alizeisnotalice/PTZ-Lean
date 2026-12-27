import Caloric.ActualEntropyChunk49

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6400 : ActualEntropyBlock 6400 6416 (1628249301/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6400) (len:=16) (E:=(1628249301/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6416 : ActualEntropyBlock 6416 6432 (100970681/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6416) (len:=16) (E:=(100970681/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6432 : ActualEntropyBlock 6400 6432 (3243780197/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6400 entropy_full_block_6416 (by norm_num) (by norm_num)
theorem entropy_full_block_6432 : ActualEntropyBlock 6432 6448 (200383753/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6432) (len:=16) (E:=(200383753/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6448 : ActualEntropyBlock 6400 6448 (4846850221/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6432 entropy_full_block_6432 (by norm_num) (by norm_num)
theorem entropy_full_block_6448 : ActualEntropyBlock 6448 6464 (79542829/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6448) (len:=16) (E:=(79542829/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6464 : ActualEntropyBlock 6400 6464 (6437706801/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6448 entropy_full_block_6448 (by norm_num) (by norm_num)
theorem entropy_full_block_6464 : ActualEntropyBlock 6464 6480 (789440521/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6464) (len:=16) (E:=(789440521/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6480 : ActualEntropyBlock 6400 6480 (8016587843/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6464 entropy_full_block_6464 (by norm_num) (by norm_num)
theorem entropy_full_block_6480 : ActualEntropyBlock 6480 6496 (1567134431/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6480) (len:=16) (E:=(1567134431/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6496 : ActualEntropyBlock 6400 6496 (4791861137/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6480 entropy_full_block_6480 (by norm_num) (by norm_num)
theorem entropy_full_block_6496 : ActualEntropyBlock 6496 6512 (1555608267/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6496) (len:=16) (E:=(1555608267/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6512 : ActualEntropyBlock 6400 6512 (11139330541/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6496 entropy_full_block_6496 (by norm_num) (by norm_num)
theorem entropy_full_block_6512 : ActualEntropyBlock 6512 6528 (308858907/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6512) (len:=16) (E:=(308858907/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6528 : ActualEntropyBlock 6400 6528 (3170906269/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6512 entropy_full_block_6512 (by norm_num) (by norm_num)
theorem entropy_full_chunk_50: ActualEntropyBlock 6400 6528 (3170906269/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6528
end Caloric.Actual
