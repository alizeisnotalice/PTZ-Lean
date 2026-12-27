import Caloric.ActualEntropyChunk05

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_768 : ActualEntropyBlock 768 784 (780087/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=768) (len:=16) (E:=(780087/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_784 : ActualEntropyBlock 784 800 (3114077/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=784) (len:=16) (E:=(3114077/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_800 : ActualEntropyBlock 768 800 (249377/40000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_768 entropy_full_block_784 (by norm_num) (by norm_num)
theorem entropy_full_block_800 : ActualEntropyBlock 800 816 (776983/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=800) (len:=16) (E:=(776983/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_816 : ActualEntropyBlock 768 816 (9342357/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_800 entropy_full_block_800 (by norm_num) (by norm_num)
theorem entropy_full_block_816 : ActualEntropyBlock 816 832 (3101909/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=816) (len:=16) (E:=(3101909/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_832 : ActualEntropyBlock 768 832 (6222133/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_816 entropy_full_block_816 (by norm_num) (by norm_num)
theorem entropy_full_block_832 : ActualEntropyBlock 832 848 (1548001/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=832) (len:=16) (E:=(1548001/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_848 : ActualEntropyBlock 768 848 (3885067/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_832 entropy_full_block_832 (by norm_num) (by norm_num)
theorem entropy_full_block_848 : ActualEntropyBlock 848 864 (96569/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=848) (len:=16) (E:=(96569/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_864 : ActualEntropyBlock 768 864 (4657619/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_848 entropy_full_block_848 (by norm_num) (by norm_num)
theorem entropy_full_block_864 : ActualEntropyBlock 864 880 (1542261/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=864) (len:=16) (E:=(1542261/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_880 : ActualEntropyBlock 768 880 (10857499/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_864 entropy_full_block_864 (by norm_num) (by norm_num)
theorem entropy_full_block_880 : ActualEntropyBlock 880 896 (3078941/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=880) (len:=16) (E:=(3078941/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_896 : ActualEntropyBlock 768 896 (24793939/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_880 entropy_full_block_880 (by norm_num) (by norm_num)
theorem entropy_full_chunk_6: ActualEntropyBlock 768 896 (24793939/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_896
end Caloric.Actual
