import Caloric.ActualEntropyChunk60

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7808 : ActualEntropyBlock 7808 7824 (1941871251/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7808) (len:=16) (E:=(1941871251/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7824 : ActualEntropyBlock 7824 7840 (1888254347/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7824) (len:=16) (E:=(1888254347/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7840 : ActualEntropyBlock 7808 7840 (1915062799/250000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7808 entropy_full_block_7824 (by norm_num) (by norm_num)
theorem entropy_full_block_7840 : ActualEntropyBlock 7840 7856 (918097701/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7840) (len:=16) (E:=(918097701/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7856 : ActualEntropyBlock 7808 7856 (5666321/500000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7840 entropy_full_block_7840 (by norm_num) (by norm_num)
theorem entropy_full_block_7856 : ActualEntropyBlock 7856 7872 (3571248699/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7856) (len:=16) (E:=(3571248699/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7872 : ActualEntropyBlock 7808 7872 (14903890699/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7856 entropy_full_block_7856 (by norm_num) (by norm_num)
theorem entropy_full_block_7872 : ActualEntropyBlock 7872 7888 (86823791/25000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7872) (len:=16) (E:=(86823791/25000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7888 : ActualEntropyBlock 7808 7888 (18376842339/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7872 entropy_full_block_7872 (by norm_num) (by norm_num)
theorem entropy_full_block_7888 : ActualEntropyBlock 7888 7904 (3377377451/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7888) (len:=16) (E:=(3377377451/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7904 : ActualEntropyBlock 7808 7904 (2175421979/100000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7888 entropy_full_block_7888 (by norm_num) (by norm_num)
theorem entropy_full_block_7904 : ActualEntropyBlock 7904 7920 (3284411769/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7904) (len:=16) (E:=(3284411769/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7920 : ActualEntropyBlock 7808 7920 (25038631559/1000000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7904 entropy_full_block_7904 (by norm_num) (by norm_num)
theorem entropy_full_block_7920 : ActualEntropyBlock 7920 7936 (798486847/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7920) (len:=16) (E:=(798486847/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7936 : ActualEntropyBlock 7808 7936 (28232578947/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7920 entropy_full_block_7920 (by norm_num) (by norm_num)
theorem entropy_full_chunk_61: ActualEntropyBlock 7808 7936 (28232578947/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7936
end Caloric.Actual
