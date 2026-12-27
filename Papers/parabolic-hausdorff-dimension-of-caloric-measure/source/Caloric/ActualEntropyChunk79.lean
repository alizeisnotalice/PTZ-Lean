import Caloric.ActualEntropyChunk78

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_10112 : ActualEntropyBlock 10112 10128 (-95860969/12500000000:ℚ) (899198278293/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10112) (len:=16) (E:=(-95860969/12500000000:ℚ)) (D:=(899198278293/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_10128 : ActualEntropyBlock 10128 10144 (-3800737777/500000000000:ℚ) (28956393917/15625000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10128) (len:=16) (E:=(-3800737777/500000000000:ℚ)) (D:=(28956393917/15625000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10144 : ActualEntropyBlock 10112 10144 (-7635176537/500000000000:ℚ) (1825802883637/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_10112 entropy_full_block_10128 (by norm_num) (by norm_num)
theorem entropy_full_block_10144 : ActualEntropyBlock 10144 10160 (-7537440279/1000000000000:ℚ) (477109582749/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10144) (len:=16) (E:=(-7537440279/1000000000000:ℚ)) (D:=(477109582749/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10160 : ActualEntropyBlock 10112 10160 (-22807793353/1000000000000:ℚ) (556004409827/100000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10144 entropy_full_block_10144 (by norm_num) (by norm_num)
theorem entropy_full_block_10160 : ActualEntropyBlock 10160 10176 (-1495319201/200000000000:ℚ) (491019146121/250000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10160) (len:=16) (E:=(-1495319201/200000000000:ℚ)) (D:=(491019146121/250000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10176 : ActualEntropyBlock 10112 10176 (-15142194679/500000000000:ℚ) (3762060341377/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10160 entropy_full_block_10160 (by norm_num) (by norm_num)
theorem entropy_full_block_10176 : ActualEntropyBlock 10176 10192 (-3709388159/500000000000:ℚ) (1010058445547/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10176) (len:=16) (E:=(-3709388159/500000000000:ℚ)) (D:=(1010058445547/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10192 : ActualEntropyBlock 10112 10192 (-9425791419/250000000000:ℚ) (1193029696731/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10176 entropy_full_block_10176 (by norm_num) (by norm_num)
theorem entropy_full_block_10192 : ActualEntropyBlock 10192 10208 (-294552947/40000000000:ℚ) (2076552410711/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10192) (len:=16) (E:=(-294552947/40000000000:ℚ)) (D:=(2076552410711/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10208 : ActualEntropyBlock 10112 10208 (-45066989351/1000000000000:ℚ) (11620789984559/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10192 entropy_full_block_10192 (by norm_num) (by norm_num)
theorem entropy_full_block_10208 : ActualEntropyBlock 10208 10224 (-7311589/1000000000:ℚ) (2133376531603/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10208) (len:=16) (E:=(-7311589/1000000000:ℚ)) (D:=(2133376531603/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10224 : ActualEntropyBlock 10112 10224 (-52378578351/1000000000000:ℚ) (6877083258081/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10208 entropy_full_block_10208 (by norm_num) (by norm_num)
theorem entropy_full_block_10224 : ActualEntropyBlock 10224 10240 (-7261931273/1000000000000:ℚ) (2190582859311/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=10224) (len:=16) (E:=(-7261931273/1000000000000:ℚ)) (D:=(2190582859311/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_10240 : ActualEntropyBlock 10112 10240 (-7455063703/125000000000:ℚ) (15944749375473/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_10224 entropy_full_block_10224 (by norm_num) (by norm_num)
theorem entropy_full_chunk_79: ActualEntropyBlock 10112 10240 (-7455063703/125000000000:ℚ) (15944749375473/1000000000000:ℚ) := entropy_full_until_10240
end Caloric.Actual
