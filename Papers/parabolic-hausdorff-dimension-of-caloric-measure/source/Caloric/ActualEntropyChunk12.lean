import Caloric.ActualEntropyChunk11

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1536 : ActualEntropyBlock 1536 1552 (11282183/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1536) (len:=16) (E:=(11282183/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1552 : ActualEntropyBlock 1552 1568 (2811207/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1552) (len:=16) (E:=(2811207/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1568 : ActualEntropyBlock 1536 1568 (22527011/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1536 entropy_full_block_1552 (by norm_num) (by norm_num)
theorem entropy_full_block_1568 : ActualEntropyBlock 1568 1584 (2241717/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1568) (len:=16) (E:=(2241717/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1584 : ActualEntropyBlock 1536 1584 (8433899/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1568 entropy_full_block_1568 (by norm_num) (by norm_num)
theorem entropy_full_block_1584 : ActualEntropyBlock 1584 1600 (2793347/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1584) (len:=16) (E:=(2793347/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1600 : ActualEntropyBlock 1536 1600 (5613623/125000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1584 entropy_full_block_1584 (by norm_num) (by norm_num)
theorem entropy_full_block_1600 : ActualEntropyBlock 1600 1616 (11139179/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1600) (len:=16) (E:=(11139179/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1616 : ActualEntropyBlock 1536 1616 (56048163/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1600 entropy_full_block_1600 (by norm_num) (by norm_num)
theorem entropy_full_block_1616 : ActualEntropyBlock 1616 1632 (2221181/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1616) (len:=16) (E:=(2221181/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1632 : ActualEntropyBlock 1536 1632 (16788517/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1616 entropy_full_block_1616 (by norm_num) (by norm_num)
theorem entropy_full_block_1632 : ActualEntropyBlock 1632 1648 (2214703/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1632) (len:=16) (E:=(2214703/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1648 : ActualEntropyBlock 1536 1648 (78227583/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1632 entropy_full_block_1632 (by norm_num) (by norm_num)
theorem entropy_full_block_1648 : ActualEntropyBlock 1648 1664 (2760491/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1648) (len:=16) (E:=(2760491/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1664 : ActualEntropyBlock 1536 1664 (89269547/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1648 entropy_full_block_1648 (by norm_num) (by norm_num)
theorem entropy_full_chunk_12: ActualEntropyBlock 1536 1664 (89269547/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1664
end Caloric.Actual
