import Caloric.ActualEntropyChunk04

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_640 : ActualEntropyBlock 640 656 (793947/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=640) (len:=16) (E:=(793947/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_656 : ActualEntropyBlock 656 672 (3168281/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=656) (len:=16) (E:=(3168281/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_672 : ActualEntropyBlock 640 672 (6344069/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_640 entropy_full_block_656 (by norm_num) (by norm_num)
theorem entropy_full_block_672 : ActualEntropyBlock 672 688 (1580477/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=672) (len:=16) (E:=(1580477/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_688 : ActualEntropyBlock 640 688 (9505023/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_672 entropy_full_block_672 (by norm_num) (by norm_num)
theorem entropy_full_block_688 : ActualEntropyBlock 688 704 (3153799/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=688) (len:=16) (E:=(3153799/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_704 : ActualEntropyBlock 640 704 (6329411/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_688 entropy_full_block_688 (by norm_num) (by norm_num)
theorem entropy_full_block_704 : ActualEntropyBlock 704 720 (3146809/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=704) (len:=16) (E:=(3146809/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_720 : ActualEntropyBlock 640 720 (15805631/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_704 entropy_full_block_704 (by norm_num) (by norm_num)
theorem entropy_full_block_720 : ActualEntropyBlock 720 736 (125599/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=720) (len:=16) (E:=(125599/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_736 : ActualEntropyBlock 640 736 (9472803/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_720 entropy_full_block_720 (by norm_num) (by norm_num)
theorem entropy_full_block_736 : ActualEntropyBlock 736 752 (3133291/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=736) (len:=16) (E:=(3133291/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_752 : ActualEntropyBlock 640 752 (22078897/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_736 entropy_full_block_736 (by norm_num) (by norm_num)
theorem entropy_full_block_752 : ActualEntropyBlock 752 768 (3126751/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=752) (len:=16) (E:=(3126751/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_768 : ActualEntropyBlock 640 768 (1575353/62500000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_752 entropy_full_block_752 (by norm_num) (by norm_num)
theorem entropy_full_chunk_5: ActualEntropyBlock 640 768 (1575353/62500000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_768
end Caloric.Actual
