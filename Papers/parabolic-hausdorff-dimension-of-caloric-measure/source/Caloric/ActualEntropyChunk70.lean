import Caloric.ActualEntropyChunk69

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_8960 : ActualEntropyBlock 8960 8976 (-602320679/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8960) (len:=16) (E:=(-602320679/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_8976 : ActualEntropyBlock 8976 8992 (-616099271/200000000000:ℚ) (12354111/100000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8976) (len:=16) (E:=(-616099271/200000000000:ℚ)) (D:=(12354111/100000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_8992 : ActualEntropyBlock 8960 8992 (-24368399/4000000000:ℚ) (123541111/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_8960 entropy_full_block_8976 (by norm_num) (by norm_num)
theorem entropy_full_block_8992 : ActualEntropyBlock 8992 9008 (-3142885587/1000000000000:ℚ) (1121804309/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=8992) (len:=16) (E:=(-3142885587/1000000000000:ℚ)) (D:=(1121804309/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9008 : ActualEntropyBlock 8960 9008 (-9234985337/1000000000000:ℚ) (62267271/50000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_8992 entropy_full_block_8992 (by norm_num) (by norm_num)
theorem entropy_full_block_9008 : ActualEntropyBlock 9008 9024 (-5118679/1600000000:ℚ) (2311840699/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9008) (len:=16) (E:=(-5118679/1600000000:ℚ)) (D:=(2311840699/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9024 : ActualEntropyBlock 8960 9024 (-388567491/31250000000:ℚ) (3557186119/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9008 entropy_full_block_9008 (by norm_num) (by norm_num)
theorem entropy_full_block_9024 : ActualEntropyBlock 9024 9040 (-406284939/125000000000:ℚ) (1764392033/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9024) (len:=16) (E:=(-406284939/125000000000:ℚ)) (D:=(1764392033/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9040 : ActualEntropyBlock 8960 9040 (-1960554903/125000000000:ℚ) (1417194037/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9024 entropy_full_block_9024 (by norm_num) (by norm_num)
theorem entropy_full_block_9040 : ActualEntropyBlock 9040 9056 (-3296537187/1000000000000:ℚ) (4772244117/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9040) (len:=16) (E:=(-3296537187/1000000000000:ℚ)) (D:=(4772244117/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9056 : ActualEntropyBlock 8960 9056 (-18980976411/1000000000000:ℚ) (5929107151/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9040 entropy_full_block_9040 (by norm_num) (by norm_num)
theorem entropy_full_block_9056 : ActualEntropyBlock 9056 9072 (-133530479/40000000000:ℚ) (755230129/125000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9056) (len:=16) (E:=(-133530479/40000000000:ℚ)) (D:=(755230129/125000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9072 : ActualEntropyBlock 8960 9072 (-11159619193/500000000000:ℚ) (8950027667/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9056 entropy_full_block_9056 (by norm_num) (by norm_num)
theorem entropy_full_block_9072 : ActualEntropyBlock 9072 9088 (-1687874167/500000000000:ℚ) (366860247/50000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9072) (len:=16) (E:=(-1687874167/500000000000:ℚ)) (D:=(366860247/50000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9088 : ActualEntropyBlock 8960 9088 (-160593667/6250000000:ℚ) (12618630137/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9072 entropy_full_block_9072 (by norm_num) (by norm_num)
theorem entropy_full_chunk_70: ActualEntropyBlock 8960 9088 (-160593667/6250000000:ℚ) (12618630137/500000000000:ℚ) := entropy_full_until_9088
end Caloric.Actual
