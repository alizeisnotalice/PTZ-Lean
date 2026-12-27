import Caloric.ActualEntropyChunk29

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_3840 : ActualEntropyBlock 3840 3856 (118499457/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3840) (len:=16) (E:=(118499457/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_3856 : ActualEntropyBlock 3856 3872 (118099167/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3856) (len:=16) (E:=(118099167/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3872 : ActualEntropyBlock 3840 3872 (7393707/31250000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_3840 entropy_full_block_3856 (by norm_num) (by norm_num)
theorem entropy_full_block_3872 : ActualEntropyBlock 3872 3888 (117706929/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3872) (len:=16) (E:=(117706929/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3888 : ActualEntropyBlock 3840 3888 (354305553/1000000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3872 entropy_full_block_3872 (by norm_num) (by norm_num)
theorem entropy_full_block_3888 : ActualEntropyBlock 3888 3904 (58661213/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3888) (len:=16) (E:=(58661213/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3904 : ActualEntropyBlock 3840 3904 (471627979/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3888 entropy_full_block_3888 (by norm_num) (by norm_num)
theorem entropy_full_block_3904 : ActualEntropyBlock 3904 3920 (58472679/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3904) (len:=16) (E:=(58472679/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3920 : ActualEntropyBlock 3840 3920 (588573337/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3904 entropy_full_block_3904 (by norm_num) (by norm_num)
theorem entropy_full_block_3920 : ActualEntropyBlock 3920 3936 (116575443/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3920) (len:=16) (E:=(116575443/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3936 : ActualEntropyBlock 3840 3936 (35257439/50000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3920 entropy_full_block_3920 (by norm_num) (by norm_num)
theorem entropy_full_block_3936 : ActualEntropyBlock 3936 3952 (23242483/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3936) (len:=16) (E:=(23242483/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3952 : ActualEntropyBlock 3840 3952 (164272239/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3936 entropy_full_block_3936 (by norm_num) (by norm_num)
theorem entropy_full_block_3952 : ActualEntropyBlock 3952 3968 (57928011/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=3952) (len:=16) (E:=(57928011/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_3968 : ActualEntropyBlock 3840 3968 (937217217/1000000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_3952 entropy_full_block_3952 (by norm_num) (by norm_num)
theorem entropy_full_chunk_30: ActualEntropyBlock 3840 3968 (937217217/1000000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_3968
end Caloric.Actual
