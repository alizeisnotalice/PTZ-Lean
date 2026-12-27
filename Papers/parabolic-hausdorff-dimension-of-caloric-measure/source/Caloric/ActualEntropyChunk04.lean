import Caloric.ActualEntropyChunk03

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_512 : ActualEntropyBlock 512 528 (810903/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=512) (len:=16) (E:=(810903/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_528 : ActualEntropyBlock 528 544 (3234261/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=528) (len:=16) (E:=(3234261/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_544 : ActualEntropyBlock 512 544 (6477873/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_512 entropy_full_block_528 (by norm_num) (by norm_num)
theorem entropy_full_block_544 : ActualEntropyBlock 544 560 (3225189/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=544) (len:=16) (E:=(3225189/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_560 : ActualEntropyBlock 512 560 (4851531/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_544 entropy_full_block_544 (by norm_num) (by norm_num)
theorem entropy_full_block_560 : ActualEntropyBlock 560 576 (3216379/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=560) (len:=16) (E:=(3216379/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_576 : ActualEntropyBlock 512 576 (12919441/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_560 entropy_full_block_560 (by norm_num) (by norm_num)
theorem entropy_full_block_576 : ActualEntropyBlock 576 592 (400977/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=576) (len:=16) (E:=(400977/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_592 : ActualEntropyBlock 512 592 (16127257/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_576 entropy_full_block_576 (by norm_num) (by norm_num)
theorem entropy_full_block_592 : ActualEntropyBlock 592 608 (6249/1953125000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=592) (len:=16) (E:=(6249/1953125000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_608 : ActualEntropyBlock 512 608 (3865349/200000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_592 entropy_full_block_592 (by norm_num) (by norm_num)
theorem entropy_full_block_608 : ActualEntropyBlock 608 624 (3191381/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=608) (len:=16) (E:=(3191381/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_624 : ActualEntropyBlock 512 624 (11259063/500000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_608 entropy_full_block_608 (by norm_num) (by norm_num)
theorem entropy_full_block_624 : ActualEntropyBlock 624 640 (636697/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=624) (len:=16) (E:=(636697/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_640 : ActualEntropyBlock 512 640 (25701611/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_624 entropy_full_block_624 (by norm_num) (by norm_num)
theorem entropy_full_chunk_4: ActualEntropyBlock 512 640 (25701611/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_640
end Caloric.Actual
