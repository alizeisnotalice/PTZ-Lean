import Caloric.ActualEntropyChunk30

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3968 : ActualEntropyBlock 3968 3984 (4620241/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3968) (len:=16) (E:=(4620241/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3984 : ActualEntropyBlock 3984 4000 (575811/5000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3984) (len:=16) (E:=(575811/5000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4000 : ActualEntropyBlock 3968 4000 (9226729/40000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3968 entropy_full_block_3984 (by norm_num) (by norm_num)
theorem entropy_full_block_4000 : ActualEntropyBlock 4000 4016 (114824331/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4000) (len:=16) (E:=(114824331/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4016 : ActualEntropyBlock 3968 4016 (86373139/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4000 entropy_full_block_4000 (by norm_num) (by norm_num)
theorem entropy_full_block_4016 : ActualEntropyBlock 4016 4032 (114492217/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4016) (len:=16) (E:=(114492217/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4032 : ActualEntropyBlock 3968 4032 (459984773/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4016 entropy_full_block_4016 (by norm_num) (by norm_num)
theorem entropy_full_block_4032 : ActualEntropyBlock 4032 4048 (3567677/31250000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4032) (len:=16) (E:=(3567677/31250000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4048 : ActualEntropyBlock 3968 4048 (574150437/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4032 entropy_full_block_4032 (by norm_num) (by norm_num)
theorem entropy_full_block_4048 : ActualEntropyBlock 4048 4064 (113844489/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4048) (len:=16) (E:=(113844489/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4064 : ActualEntropyBlock 3968 4064 (343997463/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4048 entropy_full_block_4048 (by norm_num) (by norm_num)
theorem entropy_full_block_4064 : ActualEntropyBlock 4064 4080 (56764259/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4064) (len:=16) (E:=(56764259/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4080 : ActualEntropyBlock 3968 4080 (200380861/250000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4064 entropy_full_block_4064 (by norm_num) (by norm_num)
theorem entropy_full_block_4080 : ActualEntropyBlock 4080 4096 (22643517/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=4080) (len:=16) (E:=(22643517/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_4096 : ActualEntropyBlock 3968 4096 (914741029/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_4080 entropy_full_block_4080 (by norm_num) (by norm_num)
theorem entropy_full_chunk_31: ActualEntropyBlock 3968 4096 (914741029/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_4096
end Caloric.Actual
