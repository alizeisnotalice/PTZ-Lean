import Caloric.ActualEntropyChunk57

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7424 : ActualEntropyBlock 7424 7440 (124735179/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7424) (len:=16) (E:=(124735179/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7440 : ActualEntropyBlock 7440 7456 (3070018363/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7440) (len:=16) (E:=(3070018363/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7456 : ActualEntropyBlock 7424 7456 (3094198919/500000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7424 entropy_full_block_7440 (by norm_num) (by norm_num)
theorem entropy_full_block_7456 : ActualEntropyBlock 7456 7472 (3022717451/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7456) (len:=16) (E:=(3022717451/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7472 : ActualEntropyBlock 7424 7472 (9211115289/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7456 entropy_full_block_7456 (by norm_num) (by norm_num)
theorem entropy_full_block_7472 : ActualEntropyBlock 7472 7488 (744109009/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7472) (len:=16) (E:=(744109009/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7488 : ActualEntropyBlock 7424 7488 (487502053/40000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7472 entropy_full_block_7472 (by norm_num) (by norm_num)
theorem entropy_full_block_7488 : ActualEntropyBlock 7488 7504 (2931135757/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7488) (len:=16) (E:=(2931135757/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7504 : ActualEntropyBlock 7424 7504 (7559343541/500000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7488 entropy_full_block_7488 (by norm_num) (by norm_num)
theorem entropy_full_block_7504 : ActualEntropyBlock 7504 7520 (2886780411/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7504) (len:=16) (E:=(2886780411/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7520 : ActualEntropyBlock 7424 7520 (18005467493/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7504 entropy_full_block_7504 (by norm_num) (by norm_num)
theorem entropy_full_block_7520 : ActualEntropyBlock 7520 7536 (1421667901/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7520) (len:=16) (E:=(1421667901/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7536 : ActualEntropyBlock 7424 7536 (4169760659/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7520 entropy_full_block_7520 (by norm_num) (by norm_num)
theorem entropy_full_block_7536 : ActualEntropyBlock 7536 7552 (2800769587/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7536) (len:=16) (E:=(2800769587/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7552 : ActualEntropyBlock 7424 7552 (11824786441/500000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7536 entropy_full_block_7536 (by norm_num) (by norm_num)
theorem entropy_full_chunk_58: ActualEntropyBlock 7424 7552 (11824786441/500000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7552
end Caloric.Actual
