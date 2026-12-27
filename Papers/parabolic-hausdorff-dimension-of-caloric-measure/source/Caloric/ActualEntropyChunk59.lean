import Caloric.ActualEntropyChunk58

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_7552 : ActualEntropyBlock 7552 7568 (55181023/20000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7552) (len:=16) (E:=(55181023/20000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_7568 : ActualEntropyBlock 7568 7584 (108726059/40000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7568) (len:=16) (E:=(108726059/40000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7584 : ActualEntropyBlock 7552 7584 (43817621/8000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_7552 entropy_full_block_7568 (by norm_num) (by norm_num)
theorem entropy_full_block_7584 : ActualEntropyBlock 7584 7600 (2678043037/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7584) (len:=16) (E:=(2678043037/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7600 : ActualEntropyBlock 7552 7600 (4077622831/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7584 entropy_full_block_7584 (by norm_num) (by norm_num)
theorem entropy_full_block_7600 : ActualEntropyBlock 7600 7616 (527739941/200000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7600) (len:=16) (E:=(527739941/200000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7616 : ActualEntropyBlock 7552 7616 (10793945367/1000000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7600 entropy_full_block_7600 (by norm_num) (by norm_num)
theorem entropy_full_block_7616 : ActualEntropyBlock 7616 7632 (650024161/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7616) (len:=16) (E:=(650024161/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7632 : ActualEntropyBlock 7552 7632 (13394042011/1000000000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7616 entropy_full_block_7616 (by norm_num) (by norm_num)
theorem entropy_full_block_7632 : ActualEntropyBlock 7632 7648 (2562210231/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7632) (len:=16) (E:=(2562210231/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7648 : ActualEntropyBlock 7552 7648 (7978126121/500000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7632 entropy_full_block_7632 (by norm_num) (by norm_num)
theorem entropy_full_block_7648 : ActualEntropyBlock 7648 7664 (1262508989/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7648) (len:=16) (E:=(1262508989/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7664 : ActualEntropyBlock 7552 7664 (924063511/50000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7648 entropy_full_block_7648 (by norm_num) (by norm_num)
theorem entropy_full_block_7664 : ActualEntropyBlock 7664 7680 (124424923/50000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=7664) (len:=16) (E:=(124424923/50000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_7680 : ActualEntropyBlock 7552 7680 (524244217/25000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_7664 entropy_full_block_7664 (by norm_num) (by norm_num)
theorem entropy_full_chunk_59: ActualEntropyBlock 7552 7680 (524244217/25000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_7680
end Caloric.Actual
