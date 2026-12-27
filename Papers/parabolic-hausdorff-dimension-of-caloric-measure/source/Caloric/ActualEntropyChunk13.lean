import Caloric.ActualEntropyChunk12

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1664 : ActualEntropyBlock 1664 1680 (11011209/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1664) (len:=16) (E:=(11011209/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1680 : ActualEntropyBlock 1680 1696 (10981211/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1680) (len:=16) (E:=(10981211/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1696 : ActualEntropyBlock 1664 1696 (1099621/50000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1664 entropy_full_block_1680 (by norm_num) (by norm_num)
theorem entropy_full_block_1696 : ActualEntropyBlock 1696 1712 (5475967/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1696) (len:=16) (E:=(5475967/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1712 : ActualEntropyBlock 1664 1712 (16472177/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1696 entropy_full_block_1696 (by norm_num) (by norm_num)
theorem entropy_full_block_1712 : ActualEntropyBlock 1712 1728 (682709/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1712) (len:=16) (E:=(682709/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1728 : ActualEntropyBlock 1664 1728 (21933849/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1712 entropy_full_block_1712 (by norm_num) (by norm_num)
theorem entropy_full_block_1728 : ActualEntropyBlock 1728 1744 (10895409/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1728) (len:=16) (E:=(10895409/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1744 : ActualEntropyBlock 1664 1744 (54763107/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1728 entropy_full_block_1728 (by norm_num) (by norm_num)
theorem entropy_full_block_1744 : ActualEntropyBlock 1744 1760 (108681/10000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1744) (len:=16) (E:=(108681/10000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1760 : ActualEntropyBlock 1664 1760 (65631207/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1744 entropy_full_block_1744 (by norm_num) (by norm_num)
theorem entropy_full_block_1760 : ActualEntropyBlock 1760 1776 (1084139/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1760) (len:=16) (E:=(1084139/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1776 : ActualEntropyBlock 1664 1776 (76472597/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1760 entropy_full_block_1760 (by norm_num) (by norm_num)
theorem entropy_full_block_1776 : ActualEntropyBlock 1776 1792 (2703813/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1776) (len:=16) (E:=(2703813/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1792 : ActualEntropyBlock 1664 1792 (87287849/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1776 entropy_full_block_1776 (by norm_num) (by norm_num)
theorem entropy_full_chunk_13: ActualEntropyBlock 1664 1792 (87287849/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_1792
end Caloric.Actual
