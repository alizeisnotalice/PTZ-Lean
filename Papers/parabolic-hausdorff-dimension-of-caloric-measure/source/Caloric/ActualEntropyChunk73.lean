import Caloric.ActualEntropyChunk72

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9344 : ActualEntropyBlock 9344 9360 (-7003611379/1000000000000:ℚ) (48143918507/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9344) (len:=16) (E:=(-7003611379/1000000000000:ℚ)) (D:=(48143918507/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9360 : ActualEntropyBlock 9360 9376 (-6954105341/1000000000000:ℚ) (6487589877/62500000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9360) (len:=16) (E:=(-6954105341/1000000000000:ℚ)) (D:=(6487589877/62500000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9376 : ActualEntropyBlock 9344 9376 (-174471459/12500000000:ℚ) (100044637523/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9344 entropy_full_block_9360 (by norm_num) (by norm_num)
theorem entropy_full_block_9376 : ActualEntropyBlock 9376 9392 (-1725119369/250000000000:ℚ) (1741559121/15625000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9376) (len:=16) (E:=(-1725119369/250000000000:ℚ)) (D:=(1741559121/15625000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9392 : ActualEntropyBlock 9344 9392 (-5214548549/250000000000:ℚ) (31154905879/100000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9376 entropy_full_block_9376 (by norm_num) (by norm_num)
theorem entropy_full_block_9392 : ActualEntropyBlock 9392 9408 (-427713979/62500000000:ℚ) (4770390033/40000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9392) (len:=16) (E:=(-427713979/62500000000:ℚ)) (D:=(4770390033/40000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9408 : ActualEntropyBlock 9344 9408 (-1385080893/50000000000:ℚ) (86161761923/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9392 entropy_full_block_9392 (by norm_num) (by norm_num)
theorem entropy_full_block_9408 : ActualEntropyBlock 9408 9424 (-6783556447/1000000000000:ℚ) (7949895599/62500000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9408) (len:=16) (E:=(-6783556447/1000000000000:ℚ)) (D:=(7949895599/62500000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9424 : ActualEntropyBlock 9344 9424 (-34485174307/1000000000000:ℚ) (558007139199/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9408 entropy_full_block_9408 (by norm_num) (by norm_num)
theorem entropy_full_block_9424 : ActualEntropyBlock 9424 9440 (-6721414667/1000000000000:ℚ) (1056817333/7812500000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9424) (len:=16) (E:=(-6721414667/1000000000000:ℚ)) (D:=(1056817333/7812500000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9440 : ActualEntropyBlock 9344 9440 (-20603294487/500000000000:ℚ) (693279757823/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9424 entropy_full_block_9424 (by norm_num) (by norm_num)
theorem entropy_full_block_9440 : ActualEntropyBlock 9440 9456 (-1331494391/200000000000:ℚ) (143479819829/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9440) (len:=16) (E:=(-1331494391/200000000000:ℚ)) (D:=(143479819829/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9456 : ActualEntropyBlock 9344 9456 (-47864060929/1000000000000:ℚ) (209189894413/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9440 entropy_full_block_9440 (by norm_num) (by norm_num)
theorem entropy_full_block_9456 : ActualEntropyBlock 9456 9472 (-3296072111/500000000000:ℚ) (37954308409/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9456) (len:=16) (E:=(-3296072111/500000000000:ℚ)) (D:=(37954308409/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9472 : ActualEntropyBlock 9344 9472 (-54456205151/1000000000000:ℚ) (123572101411/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9456 entropy_full_block_9456 (by norm_num) (by norm_num)
theorem entropy_full_chunk_73: ActualEntropyBlock 9344 9472 (-54456205151/1000000000000:ℚ) (123572101411/125000000000:ℚ) := entropy_full_until_9472
end Caloric.Actual
