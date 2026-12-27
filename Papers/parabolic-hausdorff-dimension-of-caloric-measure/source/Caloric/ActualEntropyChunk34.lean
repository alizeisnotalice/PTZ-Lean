import Caloric.ActualEntropyChunk33

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_4352 : ActualEntropyBlock 4352 4368 (209931739/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4352) (len:=16) (E:=(209931739/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_4368 : ActualEntropyBlock 4368 4384 (209131529/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4368) (len:=16) (E:=(209131529/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4384 : ActualEntropyBlock 4352 4384 (104765817/250000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_4352 entropy_full_block_4368 (by norm_num) (by norm_num)
theorem entropy_full_block_4384 : ActualEntropyBlock 4384 4400 (20834741/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4384) (len:=16) (E:=(20834741/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4400 : ActualEntropyBlock 4352 4400 (313705339/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4384 entropy_full_block_4384 (by norm_num) (by norm_num)
theorem entropy_full_block_4400 : ActualEntropyBlock 4400 4416 (51894687/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4400) (len:=16) (E:=(51894687/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4416 : ActualEntropyBlock 4352 4416 (417494713/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4400 entropy_full_block_4400 (by norm_num) (by norm_num)
theorem entropy_full_block_4416 : ActualEntropyBlock 4416 4432 (12926559/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4416) (len:=16) (E:=(12926559/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4432 : ActualEntropyBlock 4352 4432 (104181437/100000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4416 entropy_full_block_4416 (by norm_num) (by norm_num)
theorem entropy_full_block_4432 : ActualEntropyBlock 4432 4448 (41217087/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4432) (len:=16) (E:=(41217087/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4448 : ActualEntropyBlock 4352 4448 (249579961/200000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4432 entropy_full_block_4432 (by norm_num) (by norm_num)
theorem entropy_full_block_4448 : ActualEntropyBlock 4448 4464 (25669961/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4448) (len:=16) (E:=(25669961/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4464 : ActualEntropyBlock 4352 4464 (1453259493/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4448 entropy_full_block_4448 (by norm_num) (by norm_num)
theorem entropy_full_block_4464 : ActualEntropyBlock 4464 4480 (204647201/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4464) (len:=16) (E:=(204647201/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4480 : ActualEntropyBlock 4352 4480 (828953347/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4464 entropy_full_block_4464 (by norm_num) (by norm_num)
theorem entropy_full_chunk_34: ActualEntropyBlock 4352 4480 (828953347/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4480
end Caloric.Actual
