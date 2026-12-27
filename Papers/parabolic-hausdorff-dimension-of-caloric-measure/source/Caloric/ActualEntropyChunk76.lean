import Caloric.ActualEntropyChunk75

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9728 : ActualEntropyBlock 9728 9744 (-1365434207/125000000000:ℚ) (126633168251/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9728) (len:=16) (E:=(-1365434207/125000000000:ℚ)) (D:=(126633168251/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9744 : ActualEntropyBlock 9744 9760 (-5350081301/500000000000:ℚ) (42173442171/62500000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9744) (len:=16) (E:=(-5350081301/500000000000:ℚ)) (D:=(42173442171/62500000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9760 : ActualEntropyBlock 9728 9760 (-10811818129/500000000000:ℚ) (1307940915991/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9728 entropy_full_block_9744 (by norm_num) (by norm_num)
theorem entropy_full_block_9760 : ActualEntropyBlock 9760 9776 (-1310753697/125000000000:ℚ) (717110613297/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9760) (len:=16) (E:=(-1310753697/125000000000:ℚ)) (D:=(717110613297/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9776 : ActualEntropyBlock 9728 9776 (-16054832917/500000000000:ℚ) (253131441161/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9760 entropy_full_block_9760 (by norm_num) (by norm_num)
theorem entropy_full_block_9776 : ActualEntropyBlock 9776 9792 (-10281086219/1000000000000:ℚ) (380075508039/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9776) (len:=16) (E:=(-10281086219/1000000000000:ℚ)) (D:=(380075508039/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9792 : ActualEntropyBlock 9728 9792 (-42390752053/1000000000000:ℚ) (1392601272683/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9776 entropy_full_block_9776 (by norm_num) (by norm_num)
theorem entropy_full_block_9792 : ActualEntropyBlock 9792 9808 (-10085244923/1000000000000:ℚ) (803876008871/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9792) (len:=16) (E:=(-10085244923/1000000000000:ℚ)) (D:=(803876008871/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9808 : ActualEntropyBlock 9728 9808 (-3279749811/62500000000:ℚ) (3589078554237/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9792 entropy_full_block_9792 (by norm_num) (by norm_num)
theorem entropy_full_block_9808 : ActualEntropyBlock 9808 9824 (-4949171711/500000000000:ℚ) (848266397857/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9808) (len:=16) (E:=(-4949171711/500000000000:ℚ)) (D:=(848266397857/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9824 : ActualEntropyBlock 9728 9824 (-31187170199/500000000000:ℚ) (2218672476047/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9808 entropy_full_block_9808 (by norm_num) (by norm_num)
theorem entropy_full_block_9824 : ActualEntropyBlock 9824 9840 (-38880657/4000000000:ℚ) (178660798197/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9824) (len:=16) (E:=(-38880657/4000000000:ℚ)) (D:=(178660798197/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9840 : ActualEntropyBlock 9728 9840 (-9011813081/125000000000:ℚ) (5330648943079/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9824 entropy_full_block_9824 (by norm_num) (by norm_num)
theorem entropy_full_block_9840 : ActualEntropyBlock 9840 9856 (-238761253/25000000000:ℚ) (469485763089/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9840) (len:=16) (E:=(-238761253/25000000000:ℚ)) (D:=(469485763089/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9856 : ActualEntropyBlock 9728 9856 (-5102809673/62500000000:ℚ) (6269620469257/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9840 entropy_full_block_9840 (by norm_num) (by norm_num)
theorem entropy_full_chunk_76: ActualEntropyBlock 9728 9856 (-5102809673/62500000000:ℚ) (6269620469257/1000000000000:ℚ) := entropy_full_until_9856
end Caloric.Actual
