import Caloric.ActualEntropyChunk77

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9984 : ActualEntropyBlock 9984 10000 (-1670746409/200000000000:ℚ) (1375863207247/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9984) (len:=16) (E:=(-1670746409/200000000000:ℚ)) (D:=(1375863207247/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_10000 : ActualEntropyBlock 10000 10016 (-8251838913/1000000000000:ℚ) (1427044840289/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10000) (len:=16) (E:=(-8251838913/1000000000000:ℚ)) (D:=(1427044840289/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10016 : ActualEntropyBlock 9984 10016 (-8302785479/500000000000:ℚ) (175181752971/62500000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9984 entropy_full_block_10000 (by norm_num) (by norm_num)
theorem entropy_full_block_10016 : ActualEntropyBlock 10016 10032 (-8155093721/1000000000000:ℚ) (147871255873/100000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10016) (len:=16) (E:=(-8155093721/1000000000000:ℚ)) (D:=(147871255873/100000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10032 : ActualEntropyBlock 9984 10032 (-24760664679/1000000000000:ℚ) (2140810303133/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10016 entropy_full_block_10016 (by norm_num) (by norm_num)
theorem entropy_full_block_10032 : ActualEntropyBlock 10032 10048 (-806323503/100000000000:ℚ) (382714106473/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10032) (len:=16) (E:=(-806323503/100000000000:ℚ)) (D:=(382714106473/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10048 : ActualEntropyBlock 9984 10048 (-32823899709/1000000000000:ℚ) (2906238516079/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10032 entropy_full_block_10032 (by norm_num) (by norm_num)
theorem entropy_full_block_10048 : ActualEntropyBlock 10048 10064 (-3988006351/500000000000:ℚ) (1583466898849/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10048) (len:=16) (E:=(-3988006351/500000000000:ℚ)) (D:=(1583466898849/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10064 : ActualEntropyBlock 9984 10064 (-40799912411/1000000000000:ℚ) (7395943931007/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10048 entropy_full_block_10048 (by norm_num) (by norm_num)
theorem entropy_full_block_10064 : ActualEntropyBlock 10064 10080 (-3946593957/500000000000:ℚ) (1636534805813/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10064) (len:=16) (E:=(-3946593957/500000000000:ℚ)) (D:=(1636534805813/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10080 : ActualEntropyBlock 9984 10080 (-1947724013/40000000000:ℚ) (451623936841/50000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10064 entropy_full_block_10064 (by norm_num) (by norm_num)
theorem entropy_full_block_10080 : ActualEntropyBlock 10080 10096 (-390726653/50000000000:ℚ) (422512831397/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10080) (len:=16) (E:=(-390726653/50000000000:ℚ)) (D:=(422512831397/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10096 : ActualEntropyBlock 9984 10096 (-11301526677/200000000000:ℚ) (1340316257801/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10080 entropy_full_block_10080 (by norm_num) (by norm_num)
theorem entropy_full_block_10096 : ActualEntropyBlock 10096 10112 (-3869915773/500000000000:ℚ) (1744007968097/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10096) (len:=16) (E:=(-3869915773/500000000000:ℚ)) (D:=(1744007968097/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10112 : ActualEntropyBlock 9984 10112 (-64247464931/1000000000000:ℚ) (2493307606101/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10096 entropy_full_block_10096 (by norm_num) (by norm_num)
theorem entropy_full_chunk_78: ActualEntropyBlock 9984 10112 (-64247464931/1000000000000:ℚ) (2493307606101/200000000000:ℚ) := entropy_full_until_10112
end Caloric.Actual
