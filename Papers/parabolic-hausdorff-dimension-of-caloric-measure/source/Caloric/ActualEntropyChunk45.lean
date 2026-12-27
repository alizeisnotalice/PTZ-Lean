import Caloric.ActualEntropyChunk44

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_5760 : ActualEntropyBlock 5760 5776 (1086492433/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5760) (len:=16) (E:=(1086492433/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_5776 : ActualEntropyBlock 5776 5792 (67428319/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5776) (len:=16) (E:=(67428319/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5792 : ActualEntropyBlock 5760 5792 (2165345537/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_5760 entropy_full_block_5776 (by norm_num) (by norm_num)
theorem entropy_full_block_5792 : ActualEntropyBlock 5792 5808 (214279383/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5792) (len:=16) (E:=(214279383/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5808 : ActualEntropyBlock 5760 5808 (809185613/250000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5792 entropy_full_block_5792 (by norm_num) (by norm_num)
theorem entropy_full_block_5808 : ActualEntropyBlock 5808 5824 (266028827/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5808) (len:=16) (E:=(266028827/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5824 : ActualEntropyBlock 5760 5824 (26880361/6250000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5808 entropy_full_block_5808 (by norm_num) (by norm_num)
theorem entropy_full_block_5824 : ActualEntropyBlock 5824 5840 (211400063/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5824) (len:=16) (E:=(211400063/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5840 : ActualEntropyBlock 5760 5840 (214314323/40000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5824 entropy_full_block_5824 (by norm_num) (by norm_num)
theorem entropy_full_block_5840 : ActualEntropyBlock 5840 5856 (1050044497/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5840) (len:=16) (E:=(1050044497/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5856 : ActualEntropyBlock 5760 5856 (1601975643/250000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5840 entropy_full_block_5840 (by norm_num) (by norm_num)
theorem entropy_full_block_5856 : ActualEntropyBlock 5856 5872 (1043240907/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5856) (len:=16) (E:=(1043240907/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5872 : ActualEntropyBlock 5760 5872 (7451143479/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5856 entropy_full_block_5856 (by norm_num) (by norm_num)
theorem entropy_full_block_5872 : ActualEntropyBlock 5872 5888 (518291521/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=5872) (len:=16) (E:=(518291521/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_5888 : ActualEntropyBlock 5760 5888 (8487726521/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_5872 entropy_full_block_5872 (by norm_num) (by norm_num)
theorem entropy_full_chunk_45: ActualEntropyBlock 5760 5888 (8487726521/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_5888
end Caloric.Actual
