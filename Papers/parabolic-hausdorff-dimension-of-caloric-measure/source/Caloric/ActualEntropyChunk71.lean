import Caloric.ActualEntropyChunk70

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9088 : ActualEntropyBlock 9088 9104 (-3409271983/1000000000000:ℚ) (1731595089/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9088) (len:=16) (E:=(-3409271983/1000000000000:ℚ)) (D:=(1731595089/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9104 : ActualEntropyBlock 9104 9120 (-1719545583/500000000000:ℚ) (10003801177/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9104) (len:=16) (E:=(-1719545583/500000000000:ℚ)) (D:=(10003801177/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9120 : ActualEntropyBlock 9088 9120 (-6848363149/1000000000000:ℚ) (9330888311/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9088 entropy_full_block_9104 (by norm_num) (by norm_num)
theorem entropy_full_block_9120 : ActualEntropyBlock 9120 9136 (-1732723917/500000000000:ℚ) (2843584849/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9120) (len:=16) (E:=(-1732723917/500000000000:ℚ)) (D:=(2843584849/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9136 : ActualEntropyBlock 9088 9136 (-10313810983/1000000000000:ℚ) (15018058009/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9120 entropy_full_block_9120 (by norm_num) (by norm_num)
theorem entropy_full_block_9136 : ActualEntropyBlock 9136 9152 (-872142181/250000000000:ℚ) (1276925561/100000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9136) (len:=16) (E:=(-872142181/250000000000:ℚ)) (D:=(1276925561/100000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9152 : ActualEntropyBlock 9088 9152 (-13802379707/1000000000000:ℚ) (10701342907/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9136 entropy_full_block_9136 (by norm_num) (by norm_num)
theorem entropy_full_block_9152 : ActualEntropyBlock 9152 9168 (-856608/244140625:ℚ) (354705581/25000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9152) (len:=16) (E:=(-856608/244140625:ℚ)) (D:=(354705581/25000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9168 : ActualEntropyBlock 9088 9168 (-692441843/40000000000:ℚ) (14248398717/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9152 entropy_full_block_9152 (by norm_num) (by norm_num)
theorem entropy_full_block_9168 : ActualEntropyBlock 9168 9184 (-141037601/40000000000:ℚ) (15630923293/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9168) (len:=16) (E:=(-141037601/40000000000:ℚ)) (D:=(15630923293/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9184 : ActualEntropyBlock 9088 9184 (-208369861/10000000000:ℚ) (72624518161/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9168 entropy_full_block_9168 (by norm_num) (by norm_num)
theorem entropy_full_block_9184 : ActualEntropyBlock 9184 9200 (-110643017/31250000000:ℚ) (8548522037/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9184) (len:=16) (E:=(-110643017/31250000000:ℚ)) (D:=(8548522037/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9200 : ActualEntropyBlock 9088 9200 (-6094390661/250000000000:ℚ) (17944312447/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9184 entropy_full_block_9184 (by norm_num) (by norm_num)
theorem entropy_full_block_9200 : ActualEntropyBlock 9200 9216 (-888187793/250000000000:ℚ) (2323285113/125000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9200) (len:=16) (E:=(-888187793/250000000000:ℚ)) (D:=(2323285113/125000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9216 : ActualEntropyBlock 9088 9216 (-3491289227/125000000000:ℚ) (108307843139/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9200 entropy_full_block_9200 (by norm_num) (by norm_num)
theorem entropy_full_chunk_71: ActualEntropyBlock 9088 9216 (-3491289227/125000000000:ℚ) (108307843139/1000000000000:ℚ) := entropy_full_until_9216
end Caloric.Actual
