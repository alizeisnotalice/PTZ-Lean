import Caloric.ActualEntropyChunk73

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9472 : ActualEntropyBlock 9472 9488 (-6525796277/1000000000000:ℚ) (160282254581/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9472) (len:=16) (E:=(-6525796277/1000000000000:ℚ)) (D:=(160282254581/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9488 : ActualEntropyBlock 9488 9504 (-1614686919/250000000000:ℚ) (168872367083/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9488) (len:=16) (E:=(-1614686919/250000000000:ℚ)) (D:=(168872367083/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9504 : ActualEntropyBlock 9472 9504 (-12984543953/1000000000000:ℚ) (10286081927/31250000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9472 entropy_full_block_9488 (by norm_num) (by norm_num)
theorem entropy_full_block_9504 : ActualEntropyBlock 9504 9520 (-6391277883/1000000000000:ℚ) (22198142683/125000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9504) (len:=16) (E:=(-6391277883/1000000000000:ℚ)) (D:=(22198142683/125000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9520 : ActualEntropyBlock 9472 9520 (-4843955459/250000000000:ℚ) (63342470391/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9504 entropy_full_block_9504 (by norm_num) (by norm_num)
theorem entropy_full_block_9520 : ActualEntropyBlock 9520 9536 (-24701683/3906250000:ℚ) (186418230163/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9520) (len:=16) (E:=(-24701683/3906250000:ℚ)) (D:=(186418230163/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9536 : ActualEntropyBlock 9472 9536 (-6424863171/250000000000:ℚ) (693157993291/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9520 entropy_full_block_9520 (by norm_num) (by norm_num)
theorem entropy_full_block_9536 : ActualEntropyBlock 9536 9552 (-6256019051/1000000000000:ℚ) (610529263/3125000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9536) (len:=16) (E:=(-6256019051/1000000000000:ℚ)) (D:=(610529263/3125000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9552 : ActualEntropyBlock 9472 9552 (-6391094347/200000000000:ℚ) (888527357451/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9536 entropy_full_block_9536 (by norm_num) (by norm_num)
theorem entropy_full_block_9552 : ActualEntropyBlock 9552 9568 (-618862709/100000000000:ℚ) (204436349581/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9552) (len:=16) (E:=(-618862709/100000000000:ℚ)) (D:=(204436349581/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9568 : ActualEntropyBlock 9472 9568 (-1525763953/40000000000:ℚ) (136620463379/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9552 entropy_full_block_9552 (by norm_num) (by norm_num)
theorem entropy_full_block_9568 : ActualEntropyBlock 9568 9584 (-6121614851/1000000000000:ℚ) (213617064467/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9568) (len:=16) (E:=(-6121614851/1000000000000:ℚ)) (D:=(213617064467/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9584 : ActualEntropyBlock 9472 9584 (-11066428419/250000000000:ℚ) (1306580771499/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9568 entropy_full_block_9568 (by norm_num) (by norm_num)
theorem entropy_full_block_9584 : ActualEntropyBlock 9584 9600 (-605512033/100000000000:ℚ) (222909455703/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9584) (len:=16) (E:=(-605512033/100000000000:ℚ)) (D:=(222909455703/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9600 : ActualEntropyBlock 9472 9600 (-25160417003/500000000000:ℚ) (764745113601/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9584 entropy_full_block_9584 (by norm_num) (by norm_num)
theorem entropy_full_chunk_74: ActualEntropyBlock 9472 9600 (-25160417003/500000000000:ℚ) (764745113601/500000000000:ℚ) := entropy_full_until_9600
end Caloric.Actual
