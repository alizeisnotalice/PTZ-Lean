import Caloric.ActualEntropyChunk76

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9856 : ActualEntropyBlock 9856 9872 (-469445803/50000000000:ℚ) (985252605751/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9856) (len:=16) (E:=(-469445803/50000000000:ℚ)) (D:=(985252605751/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9872 : ActualEntropyBlock 9872 9888 (-9235258953/1000000000000:ℚ) (516065818243/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9872) (len:=16) (E:=(-9235258953/1000000000000:ℚ)) (D:=(516065818243/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9888 : ActualEntropyBlock 9856 9888 (-18624175013/1000000000000:ℚ) (2017384242237/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9856 entropy_full_block_9872 (by norm_num) (by norm_num)
theorem entropy_full_block_9888 : ActualEntropyBlock 9888 9904 (-2272291253/250000000000:ℚ) (215918754941/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9888) (len:=16) (E:=(-2272291253/250000000000:ℚ)) (D:=(215918754941/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9904 : ActualEntropyBlock 9856 9904 (-1108533601/40000000000:ℚ) (1548489008471/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9888 entropy_full_block_9888 (by norm_num) (by norm_num)
theorem entropy_full_block_9904 : ActualEntropyBlock 9904 9920 (-1790063121/200000000000:ℚ) (1127624875997/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9904) (len:=16) (E:=(-1790063121/200000000000:ℚ)) (D:=(1127624875997/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9920 : ActualEntropyBlock 9856 9920 (-3666365563/100000000000:ℚ) (4224602892939/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9904 entropy_full_block_9904 (by norm_num) (by norm_num)
theorem entropy_full_block_9920 : ActualEntropyBlock 9920 9936 (-4409195881/500000000000:ℚ) (1176211448999/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9920) (len:=16) (E:=(-4409195881/500000000000:ℚ)) (D:=(1176211448999/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9936 : ActualEntropyBlock 9856 9936 (-1421313981/31250000000:ℚ) (2700407170969/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9920 entropy_full_block_9920 (by norm_num) (by norm_num)
theorem entropy_full_block_9936 : ActualEntropyBlock 9936 9952 (-2173269407/250000000000:ℚ) (612670306517/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9936) (len:=16) (E:=(-2173269407/250000000000:ℚ)) (D:=(612670306517/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9952 : ActualEntropyBlock 9856 9952 (-2708756251/50000000000:ℚ) (1656538738743/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9936 entropy_full_block_9936 (by norm_num) (by norm_num)
theorem entropy_full_block_9952 : ActualEntropyBlock 9952 9968 (-8574063081/1000000000000:ℚ) (1275000059133/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9952) (len:=16) (E:=(-8574063081/1000000000000:ℚ)) (D:=(1275000059133/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9968 : ActualEntropyBlock 9856 9968 (-62749188101/1000000000000:ℚ) (1580231002821/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9952 entropy_full_block_9952 (by norm_num) (by norm_num)
theorem entropy_full_block_9968 : ActualEntropyBlock 9968 9984 (-8461045673/1000000000000:ℚ) (265035602809/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9968) (len:=16) (E:=(-8461045673/1000000000000:ℚ)) (D:=(265035602809/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9984 : ActualEntropyBlock 9856 9984 (-35605116887/500000000000:ℚ) (184526660563/20000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9968 entropy_full_block_9968 (by norm_num) (by norm_num)
theorem entropy_full_chunk_77: ActualEntropyBlock 9856 9984 (-35605116887/500000000000:ℚ) (184526660563/20000000000:ℚ) := entropy_full_until_9984
end Caloric.Actual
