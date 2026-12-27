import Caloric.ActualEntropyChunk71

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9216 : ActualEntropyBlock 9216 9232 (-7130046417/1000000000000:ℚ) (20903534867/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9216) (len:=16) (E:=(-7130046417/1000000000000:ℚ)) (D:=(20903534867/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9232 : ActualEntropyBlock 9232 9248 (-3576486769/500000000000:ℚ) (9606908419/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9232) (len:=16) (E:=(-3576486769/500000000000:ℚ)) (D:=(9606908419/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9248 : ActualEntropyBlock 9216 9248 (-2856603991/200000000000:ℚ) (89841611829/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9216 entropy_full_block_9232 (by norm_num) (by norm_num)
theorem entropy_full_block_9248 : ActualEntropyBlock 9248 9264 (-223797663/31250000000:ℚ) (54436621107/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9248) (len:=16) (E:=(-223797663/31250000000:ℚ)) (D:=(54436621107/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9264 : ActualEntropyBlock 9216 9264 (-21444545171/1000000000000:ℚ) (18034779117/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9248 entropy_full_block_9248 (by norm_num) (by norm_num)
theorem entropy_full_block_9264 : ActualEntropyBlock 9264 9280 (-1431522913/200000000000:ℚ) (61009026991/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9264) (len:=16) (E:=(-1431522913/200000000000:ℚ)) (D:=(61009026991/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9280 : ActualEntropyBlock 9216 9280 (-3575269967/125000000000:ℚ) (205287259927/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9264 entropy_full_block_9264 (by norm_num) (by norm_num)
theorem entropy_full_block_9280 : ActualEntropyBlock 9280 9296 (-1428585479/200000000000:ℚ) (1693691361/25000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9280) (len:=16) (E:=(-1428585479/200000000000:ℚ)) (D:=(1693691361/25000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9296 : ActualEntropyBlock 9216 9296 (-35745087131/1000000000000:ℚ) (273034914367/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9280 entropy_full_block_9280 (by norm_num) (by norm_num)
theorem entropy_full_block_9296 : ActualEntropyBlock 9296 9312 (-222467173/31250000000:ℚ) (74648562451/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9296) (len:=16) (E:=(-222467173/31250000000:ℚ)) (D:=(74648562451/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9312 : ActualEntropyBlock 9216 9312 (-42864036667/1000000000000:ℚ) (173841738409/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9296 entropy_full_block_9296 (by norm_num) (by norm_num)
theorem entropy_full_block_9312 : ActualEntropyBlock 9312 9328 (-885873839/125000000000:ℚ) (81707965137/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9312) (len:=16) (E:=(-885873839/125000000000:ℚ)) (D:=(81707965137/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9328 : ActualEntropyBlock 9216 9328 (-49951027379/1000000000000:ℚ) (85878288391/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9312 entropy_full_block_9312 (by norm_num) (by norm_num)
theorem entropy_full_block_9328 : ActualEntropyBlock 9328 9344 (-3524102723/500000000000:ℚ) (11115277919/125000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9328) (len:=16) (E:=(-3524102723/500000000000:ℚ)) (D:=(11115277919/125000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9344 : ActualEntropyBlock 9216 9344 (-2279969313/40000000000:ℚ) (518313665307/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9328 entropy_full_block_9328 (by norm_num) (by norm_num)
theorem entropy_full_chunk_72: ActualEntropyBlock 9216 9344 (-2279969313/40000000000:ℚ) (518313665307/1000000000000:ℚ) := entropy_full_until_9344
end Caloric.Actual
