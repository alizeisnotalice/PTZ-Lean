import AcuteSets.RatBlock1000
import AcuteSets.RatBlock1100
import AcuteSets.RatBlock1200
import AcuteSets.RatBlock1300
import AcuteSets.RatBlock1400
import AcuteSets.RatBlock1500
import AcuteSets.RatBlock1600
import AcuteSets.RatBlock1700
import AcuteSets.RatBlock1800
import AcuteSets.RatBlock1900

namespace AcuteSets.Certificate

theorem original_total : blockSum 1000 999 = 271339862 := by
  have hs : blockSum 1000 999 = blockSum 1000 100 + blockSum 1100 100 + blockSum 1200 100 + blockSum 1300 100 + blockSum 1400 100 + blockSum 1500 100 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by
    calc
      blockSum 1000 999 = blockSum 1000 900 + blockSum 1900 99 := by rw [← blockSum_append 1000 900 99]
      _ = blockSum 1000 800 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 800 100]
      _ = blockSum 1000 700 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 700 100]
      _ = blockSum 1000 600 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 600 100]
      _ = blockSum 1000 500 + blockSum 1500 100 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 500 100]
      _ = blockSum 1000 400 + blockSum 1400 100 + blockSum 1500 100 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 400 100]
      _ = blockSum 1000 300 + blockSum 1300 100 + blockSum 1400 100 + blockSum 1500 100 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 300 100]
      _ = blockSum 1000 200 + blockSum 1200 100 + blockSum 1300 100 + blockSum 1400 100 + blockSum 1500 100 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 200 100]
      _ = blockSum 1000 100 + blockSum 1100 100 + blockSum 1200 100 + blockSum 1300 100 + blockSum 1400 100 + blockSum 1500 100 + blockSum 1600 100 + blockSum 1700 100 + blockSum 1800 100 + blockSum 1900 99 := by rw [← blockSum_append 1000 100 100]
  rw [hs,block_1000,block_1100,block_1200,block_1300,block_1400,block_1500,block_1600,block_1700,block_1800,block_1900]; norm_num

def gain : ℚ := (blockSum 1000 999 : ℚ)/(2000*10^8)
def loss : ℚ := t*t*(1/2-q*q*(1/2-4*q/15)+(134/1000)*t/(1-t))
def upper : ℚ := 2*δ*(1+t/5)+t*t/16

theorem gain_value : gain = 135669931/100000000000 := by
  unfold gain; rw [original_total]; norm_num
theorem loss_value : loss = 90799/312000000 := by norm_num [loss,t,q]
theorem upper_value : upper = 3341/3200000 := by norm_num [upper,δ,t]
theorem exact_surplus : gain-loss-upper = 84296059/3900000000000 := by
  rw [gain_value,loss_value,upper_value]; norm_num
theorem strict_budget_contradiction : loss+upper < gain := by
  have hs := exact_surplus
  norm_num at hs
  linarith

end AcuteSets.Certificate
