import Caloric.ActualEntropyChunk50

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6528 : ActualEntropyBlock 6528 6544 (30663713/20000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6528) (len:=16) (E:=(30663713/20000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6544 : ActualEntropyBlock 6544 6560 (380568607/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6544) (len:=16) (E:=(380568607/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6560 : ActualEntropyBlock 6528 6560 (1527730039/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6528 entropy_full_block_6544 (by norm_num) (by norm_num)
theorem entropy_full_block_6560 : ActualEntropyBlock 6560 6576 (1511554057/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6560) (len:=16) (E:=(1511554057/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6576 : ActualEntropyBlock 6528 6576 (913402827/200000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6560 entropy_full_block_6560 (by norm_num) (by norm_num)
theorem entropy_full_block_6576 : ActualEntropyBlock 6576 6592 (750509037/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6576) (len:=16) (E:=(750509037/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6592 : ActualEntropyBlock 6528 6592 (6068032209/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6576 entropy_full_block_6576 (by norm_num) (by norm_num)
theorem entropy_full_block_6592 : ActualEntropyBlock 6592 6608 (1490660339/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6592) (len:=16) (E:=(1490660339/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6608 : ActualEntropyBlock 6528 6608 (1889673137/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6592 entropy_full_block_6592 (by norm_num) (by norm_num)
theorem entropy_full_block_6608 : ActualEntropyBlock 6608 6624 (740237507/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6608) (len:=16) (E:=(740237507/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6624 : ActualEntropyBlock 6528 6624 (4519583781/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6608 entropy_full_block_6608 (by norm_num) (by norm_num)
theorem entropy_full_block_6624 : ActualEntropyBlock 6624 6640 (735228273/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6624) (len:=16) (E:=(735228273/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6640 : ActualEntropyBlock 6528 6640 (2627406027/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6624 entropy_full_block_6624 (by norm_num) (by norm_num)
theorem entropy_full_block_6640 : ActualEntropyBlock 6640 6656 (1460599647/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6640) (len:=16) (E:=(1460599647/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6656 : ActualEntropyBlock 6528 6656 (2394044751/200000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6640 entropy_full_block_6640 (by norm_num) (by norm_num)
theorem entropy_full_chunk_51: ActualEntropyBlock 6528 6656 (2394044751/200000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6656
end Caloric.Actual
