import Caloric.ActualEntropyChunk65

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8448 : ActualEntropyBlock 8448 8464 (288945493/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8448) (len:=16) (E:=(288945493/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8464 : ActualEntropyBlock 8464 8480 (1037440631/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8464) (len:=16) (E:=(1037440631/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8480 : ActualEntropyBlock 8448 8480 (2193222603/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8448 entropy_full_block_8464 (by norm_num) (by norm_num)
theorem entropy_full_block_8480 : ActualEntropyBlock 8480 8496 (923582977/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8480) (len:=16) (E:=(923582977/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8496 : ActualEntropyBlock 8448 8496 (155840279/50000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8480 entropy_full_block_8480 (by norm_num) (by norm_num)
theorem entropy_full_block_8496 : ActualEntropyBlock 8496 8512 (162804379/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8496) (len:=16) (E:=(162804379/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8512 : ActualEntropyBlock 8448 8512 (157233099/40000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8496 entropy_full_block_8496 (by norm_num) (by norm_num)
theorem entropy_full_block_8512 : ActualEntropyBlock 8512 8528 (708580311/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8512) (len:=16) (E:=(708580311/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8528 : ActualEntropyBlock 8448 8528 (2319703893/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8512 entropy_full_block_8512 (by norm_num) (by norm_num)
theorem entropy_full_block_8528 : ActualEntropyBlock 8528 8544 (151772617/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8528) (len:=16) (E:=(151772617/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8544 : ActualEntropyBlock 8448 8544 (2623249127/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8528 entropy_full_block_8528 (by norm_num) (by norm_num)
theorem entropy_full_block_8544 : ActualEntropyBlock 8544 8560 (509393273/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8544) (len:=16) (E:=(509393273/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8560 : ActualEntropyBlock 8448 8560 (5755891527/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8544 entropy_full_block_8544 (by norm_num) (by norm_num)
theorem entropy_full_block_8560 : ActualEntropyBlock 8560 8576 (415337697/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8560) (len:=16) (E:=(415337697/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8576 : ActualEntropyBlock 8448 8576 (771403653/125000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8560 entropy_full_block_8560 (by norm_num) (by norm_num)
theorem entropy_full_chunk_66: ActualEntropyBlock 8448 8576 (771403653/125000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8576
end Caloric.Actual
