import Caloric.ActualEntropyChunk02

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_full_block_384 : ActualEntropyBlock 384 400 (1642453/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=384) (len:=16) (E:=(1642453/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_block_400 : ActualEntropyBlock 400 416 (20497/12500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=400) (len:=16) (E:=(20497/12500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_416 : ActualEntropyBlock 384 416 (3282213/1000000000000:ℚ) (1/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_block_384 entropy_full_block_400 (by norm_num) (by norm_num)
theorem entropy_full_block_416 : ActualEntropyBlock 416 432 (1637113/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=416) (len:=16) (E:=(1637113/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_432 : ActualEntropyBlock 384 432 (2459663/500000000000:ℚ) (3/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_416 entropy_full_block_416 (by norm_num) (by norm_num)
theorem entropy_full_block_432 : ActualEntropyBlock 432 448 (102157/62500000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=432) (len:=16) (E:=(102157/62500000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_448 : ActualEntropyBlock 384 448 (3276919/500000000000:ℚ) (1/250000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_432 entropy_full_block_432 (by norm_num) (by norm_num)
theorem entropy_full_block_448 : ActualEntropyBlock 448 464 (815977/500000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=448) (len:=16) (E:=(815977/500000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_464 : ActualEntropyBlock 384 464 (127903/15625000000:ℚ) (1/200000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_448 entropy_full_block_448 (by norm_num) (by norm_num)
theorem entropy_full_block_464 : ActualEntropyBlock 464 480 (1629439/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=464) (len:=16) (E:=(1629439/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_480 : ActualEntropyBlock 384 480 (9815231/1000000000000:ℚ) (3/500000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_464 entropy_full_block_464 (by norm_num) (by norm_num)
theorem entropy_full_block_480 : ActualEntropyBlock 480 496 (406741/250000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=480) (len:=16) (E:=(406741/250000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_496 : ActualEntropyBlock 384 496 (2288439/200000000000:ℚ) (7/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_480 entropy_full_block_480 (by norm_num) (by norm_num)
theorem entropy_full_block_496 : ActualEntropyBlock 496 512 (1624529/1000000000000:ℚ) (1/1000000000000:ℚ) := by
  exact actual_cert_block_final entropy_full_const_OK.1 entropy_full_const_OK.2
    (s:=496) (len:=16) (E:=(1624529/1000000000000:ℚ)) (D:=(1/1000000000000:ℚ)) (by decide +kernel)

theorem entropy_full_until_512 : ActualEntropyBlock 384 512 (3266681/250000000000:ℚ) (1/125000000000:ℚ) := by
  exact actual_blocks_join entropy_full_until_496 entropy_full_block_496 (by norm_num) (by norm_num)
theorem entropy_full_chunk_3: ActualEntropyBlock 384 512 (3266681/250000000000:ℚ) (1/125000000000:ℚ) := entropy_full_until_512
end Caloric.Actual
