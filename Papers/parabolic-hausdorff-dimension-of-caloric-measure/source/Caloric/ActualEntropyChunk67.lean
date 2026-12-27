import Caloric.ActualEntropyChunk66

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8576 : ActualEntropyBlock 8576 8592 (81195059/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8576) (len:=16) (E:=(81195059/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8592 : ActualEntropyBlock 8592 8608 (237584409/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8592) (len:=16) (E:=(237584409/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8608 : ActualEntropyBlock 8576 8608 (112472929/200000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8576 entropy_full_block_8592 (by norm_num) (by norm_num)
theorem entropy_full_block_8608 : ActualEntropyBlock 8608 8624 (153620307/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8608) (len:=16) (E:=(153620307/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8624 : ActualEntropyBlock 8576 8624 (89498119/125000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8608 entropy_full_block_8608 (by norm_num) (by norm_num)
theorem entropy_full_block_8624 : ActualEntropyBlock 8624 8640 (36382087/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8624) (len:=16) (E:=(36382087/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8640 : ActualEntropyBlock 8576 8640 (394374563/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8624 entropy_full_block_8624 (by norm_num) (by norm_num)
theorem entropy_full_block_8640 : ActualEntropyBlock 8640 8656 (-204079/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8640) (len:=16) (E:=(-204079/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8656 : ActualEntropyBlock 8576 8656 (783647151/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8640 entropy_full_block_8640 (by norm_num) (by norm_num)
theorem entropy_full_block_8656 : ActualEntropyBlock 8656 8672 (-80090707/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8656) (len:=16) (E:=(-80090707/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8672 : ActualEntropyBlock 8576 8672 (175889111/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8656 entropy_full_block_8656 (by norm_num) (by norm_num)
theorem entropy_full_block_8672 : ActualEntropyBlock 8672 8688 (-30461899/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8672) (len:=16) (E:=(-30461899/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8688 : ActualEntropyBlock 8576 8688 (551246949/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8672 entropy_full_block_8672 (by norm_num) (by norm_num)
theorem entropy_full_block_8688 : ActualEntropyBlock 8688 8704 (-11093051/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8688) (len:=16) (E:=(-11093051/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8704 : ActualEntropyBlock 8576 8704 (329385929/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8688 entropy_full_block_8688 (by norm_num) (by norm_num)
theorem entropy_full_chunk_67: ActualEntropyBlock 8576 8704 (329385929/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8704
end Caloric.Actual
