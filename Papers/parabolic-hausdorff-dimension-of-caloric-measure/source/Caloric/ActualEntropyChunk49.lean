import Caloric.ActualEntropyChunk48

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_6272 : ActualEntropyBlock 6272 6288 (870358919/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6272) (len:=16) (E:=(870358919/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_6288 : ActualEntropyBlock 6288 6304 (1725486179/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6288) (len:=16) (E:=(1725486179/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6304 : ActualEntropyBlock 6272 6304 (3466204017/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_6272 entropy_full_block_6288 (by norm_num) (by norm_num)
theorem entropy_full_block_6304 : ActualEntropyBlock 6304 6320 (1710621147/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6304) (len:=16) (E:=(1710621147/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6320 : ActualEntropyBlock 6272 6320 (1294206291/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6304 entropy_full_block_6304 (by norm_num) (by norm_num)
theorem entropy_full_block_6320 : ActualEntropyBlock 6320 6336 (1696105647/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6320) (len:=16) (E:=(1696105647/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6336 : ActualEntropyBlock 6272 6336 (6872930811/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6320 entropy_full_block_6320 (by norm_num) (by norm_num)
theorem entropy_full_block_6336 : ActualEntropyBlock 6336 6352 (840961879/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6336) (len:=16) (E:=(840961879/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6352 : ActualEntropyBlock 6272 6352 (8554854569/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6336 entropy_full_block_6336 (by norm_num) (by norm_num)
theorem entropy_full_block_6352 : ActualEntropyBlock 6352 6368 (104253789/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6352) (len:=16) (E:=(104253789/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6368 : ActualEntropyBlock 6272 6368 (10222915193/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6352 entropy_full_block_6352 (by norm_num) (by norm_num)
theorem entropy_full_block_6368 : ActualEntropyBlock 6368 6384 (827251181/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6368) (len:=16) (E:=(827251181/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6384 : ActualEntropyBlock 6272 6384 (2375483511/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6368 entropy_full_block_6368 (by norm_num) (by norm_num)
theorem entropy_full_block_6384 : ActualEntropyBlock 6384 6400 (82061799/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=6384) (len:=16) (E:=(82061799/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_6400 : ActualEntropyBlock 6272 6400 (2703730707/200000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_6384 entropy_full_block_6384 (by norm_num) (by norm_num)
theorem entropy_full_chunk_49: ActualEntropyBlock 6272 6400 (2703730707/200000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_6400
end Caloric.Actual
