import Caloric.ActualEntropyChunk42

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5504 : ActualEntropyBlock 5504 5520 (149827413/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5504) (len:=16) (E:=(149827413/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5520 : ActualEntropyBlock 5520 5536 (596563601/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5520) (len:=16) (E:=(596563601/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5536 : ActualEntropyBlock 5504 5536 (1195873253/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5504 entropy_full_block_5520 (by norm_num) (by norm_num)
theorem entropy_full_block_5536 : ActualEntropyBlock 5536 5552 (3711657/6250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5536) (len:=16) (E:=(3711657/6250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5552 : ActualEntropyBlock 5504 5552 (1789738373/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5536 entropy_full_block_5536 (by norm_num) (by norm_num)
theorem entropy_full_block_5552 : ActualEntropyBlock 5552 5568 (36950787/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5552) (len:=16) (E:=(36950787/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5568 : ActualEntropyBlock 5504 5568 (476190193/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5552 entropy_full_block_5552 (by norm_num) (by norm_num)
theorem entropy_full_block_5568 : ActualEntropyBlock 5568 5584 (588604479/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5568) (len:=16) (E:=(588604479/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5584 : ActualEntropyBlock 5504 5584 (742388861/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5568 entropy_full_block_5568 (by norm_num) (by norm_num)
theorem entropy_full_block_5584 : ActualEntropyBlock 5584 5600 (586039319/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5584) (len:=16) (E:=(586039319/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5600 : ActualEntropyBlock 5504 5600 (3555594763/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5584 entropy_full_block_5584 (by norm_num) (by norm_num)
theorem entropy_full_block_5600 : ActualEntropyBlock 5600 5616 (145878931/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5600) (len:=16) (E:=(145878931/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5616 : ActualEntropyBlock 5504 5616 (4139110487/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5600 entropy_full_block_5600 (by norm_num) (by norm_num)
theorem entropy_full_block_5616 : ActualEntropyBlock 5616 5632 (36314523/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5616) (len:=16) (E:=(36314523/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5632 : ActualEntropyBlock 5504 5632 (944028571/200000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5616 entropy_full_block_5616 (by norm_num) (by norm_num)
theorem entropy_full_chunk_43: ActualEntropyBlock 5504 5632 (944028571/200000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5632
end Caloric.Actual
