import Caloric.ActualEntropyChunk63

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8192 : ActualEntropyBlock 8192 8208 (3867329719/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8192) (len:=16) (E:=(3867329719/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8208 : ActualEntropyBlock 8208 8224 (727827799/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8208) (len:=16) (E:=(727827799/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8224 : ActualEntropyBlock 8192 8224 (3753234357/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8192 entropy_full_block_8208 (by norm_num) (by norm_num)
theorem entropy_full_block_8224 : ActualEntropyBlock 8224 8240 (3420835589/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8224) (len:=16) (E:=(3420835589/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8240 : ActualEntropyBlock 8192 8240 (10927304303/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8224 entropy_full_block_8224 (by norm_num) (by norm_num)
theorem entropy_full_block_8240 : ActualEntropyBlock 8240 8256 (1605932203/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8240) (len:=16) (E:=(1605932203/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8256 : ActualEntropyBlock 8192 8256 (14139168709/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8240 entropy_full_block_8240 (by norm_num) (by norm_num)
theorem entropy_full_block_8256 : ActualEntropyBlock 8256 8272 (3011714531/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8256) (len:=16) (E:=(3011714531/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8272 : ActualEntropyBlock 8192 8272 (428772081/25000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8256 entropy_full_block_8256 (by norm_num) (by norm_num)
theorem entropy_full_block_8272 : ActualEntropyBlock 8272 8288 (2819914519/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8272) (len:=16) (E:=(2819914519/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8288 : ActualEntropyBlock 8192 8288 (19970797759/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8272 entropy_full_block_8272 (by norm_num) (by norm_num)
theorem entropy_full_block_8288 : ActualEntropyBlock 8288 8304 (329503537/125000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8288) (len:=16) (E:=(329503537/125000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8304 : ActualEntropyBlock 8192 8304 (4521365211/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8288 entropy_full_block_8288 (by norm_num) (by norm_num)
theorem entropy_full_block_8304 : ActualEntropyBlock 8304 8320 (614912899/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8304) (len:=16) (E:=(614912899/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8320 : ActualEntropyBlock 8192 8320 (25066477651/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8304 entropy_full_block_8304 (by norm_num) (by norm_num)
theorem entropy_full_chunk_64: ActualEntropyBlock 8192 8320 (25066477651/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_8320
end Caloric.Actual
