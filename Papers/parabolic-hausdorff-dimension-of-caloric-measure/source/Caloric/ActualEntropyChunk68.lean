import Caloric.ActualEntropyChunk67

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8704 : ActualEntropyBlock 8704 8720 (-638468609/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8704) (len:=16) (E:=(-638468609/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8720 : ActualEntropyBlock 8720 8736 (-177488427/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8720) (len:=16) (E:=(-177488427/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8736 : ActualEntropyBlock 8704 8736 (-190738843/125000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8704 entropy_full_block_8720 (by norm_num) (by norm_num)
theorem entropy_full_block_8736 : ActualEntropyBlock 8736 8752 (-279577389/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8736) (len:=16) (E:=(-279577389/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8752 : ActualEntropyBlock 8704 8752 (-26442203/10000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8736 entropy_full_block_8736 (by norm_num) (by norm_num)
theorem entropy_full_block_8752 : ActualEntropyBlock 8752 8768 (-666170421/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8752) (len:=16) (E:=(-666170421/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8768 : ActualEntropyBlock 8704 8768 (-1988280571/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8752 entropy_full_block_8752 (by norm_num) (by norm_num)
theorem entropy_full_block_8768 : ActualEntropyBlock 8768 8784 (-1530704663/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8768) (len:=16) (E:=(-1530704663/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8784 : ActualEntropyBlock 8704 8784 (-1101453161/200000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8768 entropy_full_block_8768 (by norm_num) (by norm_num)
theorem entropy_full_block_8784 : ActualEntropyBlock 8784 8800 (-857239193/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8784) (len:=16) (E:=(-857239193/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8800 : ActualEntropyBlock 8704 8800 (-7221744191/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8784 entropy_full_block_8784 (by norm_num) (by norm_num)
theorem entropy_full_block_8800 : ActualEntropyBlock 8800 8816 (-942328413/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8800) (len:=16) (E:=(-942328413/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8816 : ActualEntropyBlock 8704 8816 (-9106401017/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8800 entropy_full_block_8800 (by norm_num) (by norm_num)
theorem entropy_full_block_8816 : ActualEntropyBlock 8816 8832 (-2042159933/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8816) (len:=16) (E:=(-2042159933/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8832 : ActualEntropyBlock 8704 8832 (-222971219/20000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8816 entropy_full_block_8816 (by norm_num) (by norm_num)
theorem entropy_full_chunk_68: ActualEntropyBlock 8704 8832 (-222971219/20000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8832
end Caloric.Actual
