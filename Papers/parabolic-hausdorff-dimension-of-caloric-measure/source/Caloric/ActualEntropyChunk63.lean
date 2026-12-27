import Caloric.ActualEntropyChunk62

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8064 : ActualEntropyBlock 8064 8080 (2477505561/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8064) (len:=16) (E:=(2477505561/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8080 : ActualEntropyBlock 8080 8096 (481474691/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8080) (len:=16) (E:=(481474691/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8096 : ActualEntropyBlock 8064 8096 (610609877/125000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8064 entropy_full_block_8080 (by norm_num) (by norm_num)
theorem entropy_full_block_8096 : ActualEntropyBlock 8096 8112 (584725231/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8096) (len:=16) (E:=(584725231/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8112 : ActualEntropyBlock 8064 8112 (361188997/50000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8096 entropy_full_block_8096 (by norm_num) (by norm_num)
theorem entropy_full_block_8112 : ActualEntropyBlock 8112 8128 (2272033437/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8112) (len:=16) (E:=(2272033437/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8128 : ActualEntropyBlock 8064 8128 (9495813377/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8112 entropy_full_block_8112 (by norm_num) (by norm_num)
theorem entropy_full_block_8128 : ActualEntropyBlock 8128 8144 (220671909/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8128) (len:=16) (E:=(220671909/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8144 : ActualEntropyBlock 8064 8144 (11702532467/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8128 entropy_full_block_8128 (by norm_num) (by norm_num)
theorem entropy_full_block_8144 : ActualEntropyBlock 8144 8160 (1071454219/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8144) (len:=16) (E:=(1071454219/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8160 : ActualEntropyBlock 8064 8160 (2769088181/200000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8144 entropy_full_block_8144 (by norm_num) (by norm_num)
theorem entropy_full_block_8160 : ActualEntropyBlock 8160 8176 (104027717/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8160) (len:=16) (E:=(104027717/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8176 : ActualEntropyBlock 8064 8176 (3185199049/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8160 entropy_full_block_8160 (by norm_num) (by norm_num)
theorem entropy_full_block_8176 : ActualEntropyBlock 8176 8192 (201961181/100000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8176) (len:=16) (E:=(201961181/100000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8192 : ActualEntropyBlock 8064 8192 (3589121411/200000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8176 entropy_full_block_8176 (by norm_num) (by norm_num)
theorem entropy_full_chunk_63: ActualEntropyBlock 8064 8192 (3589121411/200000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8192
end Caloric.Actual
