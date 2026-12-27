import Caloric.ActualEntropyChunk46

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6016 : ActualEntropyBlock 6016 6032 (39293013/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6016) (len:=16) (E:=(39293013/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6032 : ActualEntropyBlock 6032 6048 (488421323/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6032) (len:=16) (E:=(488421323/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6048 : ActualEntropyBlock 6016 6048 (1959167971/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6016 entropy_full_block_6032 (by norm_num) (by norm_num)
theorem entropy_full_block_6048 : ActualEntropyBlock 6048 6064 (485727569/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6048) (len:=16) (E:=(485727569/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6064 : ActualEntropyBlock 6016 6064 (2930623109/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6048 entropy_full_block_6048 (by norm_num) (by norm_num)
theorem entropy_full_block_6064 : ActualEntropyBlock 6064 6080 (966159567/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6064) (len:=16) (E:=(966159567/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6080 : ActualEntropyBlock 6016 6080 (974195669/250000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6064 entropy_full_block_6064 (by norm_num) (by norm_num)
theorem entropy_full_block_6080 : ActualEntropyBlock 6080 6096 (960952863/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6080) (len:=16) (E:=(960952863/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6096 : ActualEntropyBlock 6016 6096 (4857735539/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6080 entropy_full_block_6080 (by norm_num) (by norm_num)
theorem entropy_full_block_6096 : ActualEntropyBlock 6096 6112 (119479013/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6096) (len:=16) (E:=(119479013/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6112 : ActualEntropyBlock 6016 6112 (5813567643/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6096 entropy_full_block_6096 (by norm_num) (by norm_num)
theorem entropy_full_block_6112 : ActualEntropyBlock 6112 6128 (475397257/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6112) (len:=16) (E:=(475397257/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6128 : ActualEntropyBlock 6016 6128 (6764362157/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6112 entropy_full_block_6112 (by norm_num) (by norm_num)
theorem entropy_full_block_6128 : ActualEntropyBlock 6128 6144 (945837447/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6128) (len:=16) (E:=(945837447/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6144 : ActualEntropyBlock 6016 6144 (1927549901/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6128 entropy_full_block_6128 (by norm_num) (by norm_num)
theorem entropy_full_chunk_47: ActualEntropyBlock 6016 6144 (1927549901/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6144
end Caloric.Actual
