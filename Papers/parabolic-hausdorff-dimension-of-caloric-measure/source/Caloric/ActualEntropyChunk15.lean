import Caloric.ActualEntropyChunk14

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_1920 : ActualEntropyBlock 1920 1936 (1325283/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1920) (len:=16) (E:=(1325283/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_1936 : ActualEntropyBlock 1936 1952 (5290371/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1936) (len:=16) (E:=(5290371/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1952 : ActualEntropyBlock 1920 1952 (10591503/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_1920 entropy_full_block_1936 (by norm_num) (by norm_num)
theorem entropy_full_block_1952 : ActualEntropyBlock 1952 1968 (10559593/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1952) (len:=16) (E:=(10559593/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1968 : ActualEntropyBlock 1920 1968 (31742599/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1952 entropy_full_block_1952 (by norm_num) (by norm_num)
theorem entropy_full_block_1968 : ActualEntropyBlock 1968 1984 (5269403/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1968) (len:=16) (E:=(5269403/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_1984 : ActualEntropyBlock 1920 1984 (8456281/200000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1968 entropy_full_block_1968 (by norm_num) (by norm_num)
theorem entropy_full_block_1984 : ActualEntropyBlock 1984 2000 (10518367/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=1984) (len:=16) (E:=(10518367/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2000 : ActualEntropyBlock 1920 2000 (13199943/250000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_1984 entropy_full_block_1984 (by norm_num) (by norm_num)
theorem entropy_full_block_2000 : ActualEntropyBlock 2000 2016 (1312283/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2000) (len:=16) (E:=(1312283/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2016 : ActualEntropyBlock 1920 2016 (15824509/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2000 entropy_full_block_2000 (by norm_num) (by norm_num)
theorem entropy_full_block_2016 : ActualEntropyBlock 2016 2032 (1309811/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2016) (len:=16) (E:=(1309811/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2032 : ActualEntropyBlock 1920 2032 (18444131/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2016 entropy_full_block_2016 (by norm_num) (by norm_num)
theorem entropy_full_block_2032 : ActualEntropyBlock 2032 2048 (2614757/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=2032) (len:=16) (E:=(2614757/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_2048 : ActualEntropyBlock 1920 2048 (2632361/31250000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_2032 entropy_full_block_2032 (by norm_num) (by norm_num)
theorem entropy_full_chunk_15: ActualEntropyBlock 1920 2048 (2632361/31250000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_2048
end Caloric.Actual
