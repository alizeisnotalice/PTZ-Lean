import Caloric.ActualEntropyChunk59

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7680 : ActualEntropyBlock 7680 7696 (4874574239/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7680) (len:=16) (E:=(4874574239/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7696 : ActualEntropyBlock 7696 7712 (4735865247/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7696) (len:=16) (E:=(4735865247/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7712 : ActualEntropyBlock 7680 7712 (4805219743/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7680 entropy_full_block_7696 (by norm_num) (by norm_num)
theorem entropy_full_block_7712 : ActualEntropyBlock 7712 7728 (4601875123/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7712) (len:=16) (E:=(4601875123/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7728 : ActualEntropyBlock 7680 7728 (14212314609/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7712 entropy_full_block_7712 (by norm_num) (by norm_num)
theorem entropy_full_block_7728 : ActualEntropyBlock 7728 7744 (44723417/10000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7728) (len:=16) (E:=(44723417/10000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7744 : ActualEntropyBlock 7680 7744 (18684656309/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7728 entropy_full_block_7728 (by norm_num) (by norm_num)
theorem entropy_full_block_7744 : ActualEntropyBlock 7744 7760 (543378059/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7744) (len:=16) (E:=(543378059/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7760 : ActualEntropyBlock 7680 7760 (23031680781/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7744 entropy_full_block_7744 (by norm_num) (by norm_num)
theorem entropy_full_block_7760 : ActualEntropyBlock 7760 7776 (16902809/4000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7760) (len:=16) (E:=(16902809/4000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7776 : ActualEntropyBlock 7680 7776 (27257383031/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7760 entropy_full_block_7760 (by norm_num) (by norm_num)
theorem entropy_full_block_7776 : ActualEntropyBlock 7776 7792 (32865369/8000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7776) (len:=16) (E:=(32865369/8000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7792 : ActualEntropyBlock 7680 7792 (7841388539/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7776 entropy_full_block_7776 (by norm_num) (by norm_num)
theorem entropy_full_block_7792 : ActualEntropyBlock 7792 7808 (3994242693/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7792) (len:=16) (E:=(3994242693/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7808 : ActualEntropyBlock 7680 7808 (35359796849/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7792 entropy_full_block_7792 (by norm_num) (by norm_num)
theorem entropy_full_chunk_60: ActualEntropyBlock 7680 7808 (35359796849/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7808
end Caloric.Actual
