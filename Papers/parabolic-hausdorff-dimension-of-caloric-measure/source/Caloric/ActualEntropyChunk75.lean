import Caloric.ActualEntropyChunk74

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_9600 : ActualEntropyBlock 9600 9616 (-2994631063/500000000000:ℚ) (14519471007/62500000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9600) (len:=16) (E:=(-2994631063/500000000000:ℚ)) (D:=(14519471007/62500000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_9616 : ActualEntropyBlock 9616 9632 (-296207083/50000000000:ℚ) (9672855267/40000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9616) (len:=16) (E:=(-296207083/50000000000:ℚ)) (D:=(9672855267/40000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9632 : ActualEntropyBlock 9600 9632 (-5956701893/500000000000:ℚ) (474132917787/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_9600 entropy_full_block_9616 (by norm_num) (by norm_num)
theorem entropy_full_block_9632 : ActualEntropyBlock 9632 9648 (-292992257/50000000000:ℚ) (125718564451/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9632) (len:=16) (E:=(-292992257/50000000000:ℚ)) (D:=(125718564451/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9648 : ActualEntropyBlock 9600 9648 (-8886624463/500000000000:ℚ) (725570046689/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9632 entropy_full_block_9632 (by norm_num) (by norm_num)
theorem entropy_full_block_9648 : ActualEntropyBlock 9648 9664 (-5796445311/1000000000000:ℚ) (261156972311/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9648) (len:=16) (E:=(-5796445311/1000000000000:ℚ)) (D:=(261156972311/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9664 : ActualEntropyBlock 9600 9664 (-23569694237/1000000000000:ℚ) (986727019/1000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9648 entropy_full_block_9648 (by norm_num) (by norm_num)
theorem entropy_full_block_9664 : ActualEntropyBlock 9664 9680 (-5734003003/1000000000000:ℚ) (54195832411/200000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9664) (len:=16) (E:=(-5734003003/1000000000000:ℚ)) (D:=(54195832411/200000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9680 : ActualEntropyBlock 9600 9680 (-732592431/25000000000:ℚ) (251541236211/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9664 entropy_full_block_9664 (by norm_num) (by norm_num)
theorem entropy_full_block_9680 : ActualEntropyBlock 9680 9696 (-1134513703/200000000000:ℚ) (280902001633/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9680) (len:=16) (E:=(-1134513703/200000000000:ℚ)) (D:=(280902001633/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9696 : ActualEntropyBlock 9600 9696 (-6995253151/200000000000:ℚ) (48081505709/31250000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9680 entropy_full_block_9680 (by norm_num) (by norm_num)
theorem entropy_full_block_9696 : ActualEntropyBlock 9696 9712 (-140304571/25000000000:ℚ) (145461922867/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9696) (len:=16) (E:=(-140304571/25000000000:ℚ)) (D:=(145461922867/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9712 : ActualEntropyBlock 9600 9712 (-8117689719/200000000000:ℚ) (914766014211/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9696 entropy_full_block_9696 (by norm_num) (by norm_num)
theorem entropy_full_block_9712 : ActualEntropyBlock 9712 9728 (-5552878753/1000000000000:ℚ) (150521549083/500000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=9712) (len:=16) (E:=(-5552878753/1000000000000:ℚ)) (D:=(150521549083/500000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_9728 : ActualEntropyBlock 9600 9728 (-11535331837/250000000000:ℚ) (532643781647/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_9712 entropy_full_block_9712 (by norm_num) (by norm_num)
theorem entropy_full_chunk_75: ActualEntropyBlock 9600 9728 (-11535331837/250000000000:ℚ) (532643781647/250000000000:ℚ) := entropy_full_until_9728
end Caloric.Actual
