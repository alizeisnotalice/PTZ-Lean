import Caloric.ActualEntropyChunk79

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_10240 : ActualEntropyBlock 10240 10256 (-1796852407/125000000000:ℚ) (113892866123/25000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10240) (len:=16) (E:=(-1796852407/125000000000:ℚ)) (D:=(113892866123/25000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_10256 : ActualEntropyBlock 10256 10272 (-7102233507/500000000000:ℚ) (2394488587389/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10256) (len:=16) (E:=(-7102233507/500000000000:ℚ)) (D:=(2394488587389/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10272 : ActualEntropyBlock 10240 10272 (-2857928627/100000000000:ℚ) (4672345909849/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_10240 entropy_full_block_10256 (by norm_num) (by norm_num)
theorem entropy_full_block_10272 : ActualEntropyBlock 10272 10288 (-1756291953/125000000000:ℚ) (1256271725619/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10272) (len:=16) (E:=(-1756291953/125000000000:ℚ)) (D:=(1256271725619/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10288 : ActualEntropyBlock 10240 10288 (-21314810947/500000000000:ℚ) (7184889361087/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10272 entropy_full_block_10272 (by norm_num) (by norm_num)
theorem entropy_full_block_10288 : ActualEntropyBlock 10288 10304 (-2782163607/200000000000:ℚ) (526395915509/100000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10288) (len:=16) (E:=(-2782163607/200000000000:ℚ)) (D:=(526395915509/100000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10304 : ActualEntropyBlock 10240 10304 (-56540439929/1000000000000:ℚ) (1227108617329/62500000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10288 entropy_full_block_10288 (by norm_num) (by norm_num)
theorem entropy_full_block_10304 : ActualEntropyBlock 10304 10320 (-6892239323/500000000000:ℚ) (688189269429/125000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10304) (len:=16) (E:=(-6892239323/500000000000:ℚ)) (D:=(688189269429/125000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10320 : ActualEntropyBlock 10240 10320 (-2812996743/40000000000:ℚ) (3142406504087/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10304 entropy_full_block_10304 (by norm_num) (by norm_num)
theorem entropy_full_block_10320 : ActualEntropyBlock 10320 10336 (-13670034731/1000000000000:ℚ) (5749676613081/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10320) (len:=16) (E:=(-13670034731/1000000000000:ℚ)) (D:=(5749676613081/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10336 : ActualEntropyBlock 10240 10336 (-41997476653/500000000000:ℚ) (30888928645777/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10320 entropy_full_block_10320 (by norm_num) (by norm_num)
theorem entropy_full_block_10336 : ActualEntropyBlock 10336 10352 (-1356633969/100000000000:ℚ) (5996375355769/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10336) (len:=16) (E:=(-1356633969/100000000000:ℚ)) (D:=(5996375355769/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10352 : ActualEntropyBlock 10240 10352 (-24390323249/250000000000:ℚ) (18442652000773/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10336 entropy_full_block_10336 (by norm_num) (by norm_num)
theorem entropy_full_block_10352 : ActualEntropyBlock 10352 10368 (-1684046001/125000000000:ℚ) (3122771501727/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10352) (len:=16) (E:=(-1684046001/125000000000:ℚ)) (D:=(3122771501727/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10368 : ActualEntropyBlock 10240 10368 (-27758415251/250000000000:ℚ) (8626169401/200000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10352 entropy_full_block_10352 (by norm_num) (by norm_num)
theorem entropy_full_chunk_80: ActualEntropyBlock 10240 10368 (-27758415251/250000000000:ℚ) (8626169401/200000000:ℚ) := entropy_full_until_10368
end Caloric.Actual
