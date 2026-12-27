import Caloric.ActualEntropyChunk19

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_2560 : ActualEntropyBlock 2560 2576 (59937/1562500000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2560) (len:=16) (E:=(59937/1562500000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_2576 : ActualEntropyBlock 2576 2592 (19105227/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2576) (len:=16) (E:=(19105227/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2592 : ActualEntropyBlock 2560 2592 (38285067/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_2560 entropy_full_block_2576 (by norm_num) (by norm_num)
theorem entropy_full_block_2592 : ActualEntropyBlock 2592 2608 (19032831/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2592) (len:=16) (E:=(19032831/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2608 : ActualEntropyBlock 2560 2608 (28658949/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2592 entropy_full_block_2592 (by norm_num) (by norm_num)
theorem entropy_full_block_2608 : ActualEntropyBlock 2608 2624 (4740631/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2608) (len:=16) (E:=(4740631/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2624 : ActualEntropyBlock 2560 2624 (38140211/250000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2608 entropy_full_block_2608 (by norm_num) (by norm_num)
theorem entropy_full_block_2624 : ActualEntropyBlock 2624 2640 (37788377/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2624) (len:=16) (E:=(37788377/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2640 : ActualEntropyBlock 2560 2640 (190349221/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2624 entropy_full_block_2624 (by norm_num) (by norm_num)
theorem entropy_full_block_2640 : ActualEntropyBlock 2640 2656 (18827717/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2640) (len:=16) (E:=(18827717/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2656 : ActualEntropyBlock 2560 2656 (45600931/200000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2640 entropy_full_block_2640 (by norm_num) (by norm_num)
theorem entropy_full_block_2656 : ActualEntropyBlock 2656 2672 (37526021/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2656) (len:=16) (E:=(37526021/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2672 : ActualEntropyBlock 2560 2672 (66382669/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2656 entropy_full_block_2656 (by norm_num) (by norm_num)
theorem entropy_full_block_2672 : ActualEntropyBlock 2672 2688 (7479991/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2672) (len:=16) (E:=(7479991/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2688 : ActualEntropyBlock 2560 2688 (302930631/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2672 entropy_full_block_2672 (by norm_num) (by norm_num)
theorem entropy_full_chunk_20: ActualEntropyBlock 2560 2688 (302930631/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2688
end Caloric.Actual
