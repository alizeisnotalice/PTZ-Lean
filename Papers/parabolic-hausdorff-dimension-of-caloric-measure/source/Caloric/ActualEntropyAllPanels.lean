import Caloric.ActualEntropyChunk80

namespace Caloric.Actual
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem entropy_all_to_256 : ActualEntropyBlock 0 256 (27145611/1000000000000:ℚ) (1/62500000000:ℚ) := by
  exact actual_blocks_join entropy_full_chunk_0 entropy_full_chunk_1 (by norm_num) (by norm_num)
theorem entropy_all_to_384 : ActualEntropyBlock 0 384 (4038841/100000000000:ℚ) (3/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_256 entropy_full_chunk_2 (by norm_num) (by norm_num)
theorem entropy_all_to_512 : ActualEntropyBlock 0 512 (26727567/500000000000:ℚ) (1/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_384 entropy_full_chunk_3 (by norm_num) (by norm_num)
theorem entropy_all_to_640 : ActualEntropyBlock 0 640 (15831349/200000000000:ℚ) (1/25000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_512 entropy_full_chunk_4 (by norm_num) (by norm_num)
theorem entropy_all_to_768 : ActualEntropyBlock 0 768 (104362393/1000000000000:ℚ) (3/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_640 entropy_full_chunk_5 (by norm_num) (by norm_num)
theorem entropy_all_to_896 : ActualEntropyBlock 0 896 (32289083/250000000000:ℚ) (7/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_768 entropy_full_chunk_6 (by norm_num) (by norm_num)
theorem entropy_all_to_1024 : ActualEntropyBlock 0 1024 (153598259/1000000000000:ℚ) (1/15625000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_896 entropy_full_chunk_7 (by norm_num) (by norm_num)
theorem entropy_all_to_1152 : ActualEntropyBlock 0 1152 (25202157/125000000000:ℚ) (9/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1024 entropy_full_chunk_8 (by norm_num) (by norm_num)
theorem entropy_all_to_1280 : ActualEntropyBlock 0 1280 (971269/3906250000:ℚ) (1/12500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1152 entropy_full_chunk_9 (by norm_num) (by norm_num)
theorem entropy_all_to_1408 : ActualEntropyBlock 0 1408 (294849431/1000000000000:ℚ) (11/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1280 entropy_full_chunk_10 (by norm_num) (by norm_num)
theorem entropy_all_to_1536 : ActualEntropyBlock 0 1536 (68070049/200000000000:ℚ) (3/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1408 entropy_full_chunk_11 (by norm_num) (by norm_num)
theorem entropy_all_to_1664 : ActualEntropyBlock 0 1664 (26851237/62500000000:ℚ) (13/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1536 entropy_full_chunk_12 (by norm_num) (by norm_num)
theorem entropy_all_to_1792 : ActualEntropyBlock 0 1792 (516907641/1000000000000:ℚ) (7/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1664 entropy_full_chunk_13 (by norm_num) (by norm_num)
theorem entropy_all_to_1920 : ActualEntropyBlock 0 1920 (602550151/1000000000000:ℚ) (3/25000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1792 entropy_full_chunk_14 (by norm_num) (by norm_num)
theorem entropy_all_to_2048 : ActualEntropyBlock 0 2048 (686785703/1000000000000:ℚ) (1/7812500000:ℚ) := by
  exact actual_blocks_join entropy_all_to_1920 entropy_full_chunk_15 (by norm_num) (by norm_num)
theorem entropy_all_to_2176 : ActualEntropyBlock 0 2176 (170357581/200000000000:ℚ) (17/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2048 entropy_full_chunk_16 (by norm_num) (by norm_num)
theorem entropy_all_to_2304 : ActualEntropyBlock 0 2304 (126603609/125000000000:ℚ) (9/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2176 entropy_full_chunk_17 (by norm_num) (by norm_num)
theorem entropy_all_to_2432 : ActualEntropyBlock 0 2432 (292645163/250000000000:ℚ) (19/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2304 entropy_full_chunk_18 (by norm_num) (by norm_num)
theorem entropy_all_to_2560 : ActualEntropyBlock 0 2560 (1325519609/1000000000000:ℚ) (1/6250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2432 entropy_full_chunk_19 (by norm_num) (by norm_num)
theorem entropy_all_to_2688 : ActualEntropyBlock 0 2688 (5088907/3125000000:ℚ) (21/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2560 entropy_full_chunk_20 (by norm_num) (by norm_num)
theorem entropy_all_to_2816 : ActualEntropyBlock 0 2816 (961731361/500000000000:ℚ) (11/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2688 entropy_full_chunk_21 (by norm_num) (by norm_num)
theorem entropy_all_to_2944 : ActualEntropyBlock 0 2944 (1105949907/500000000000:ℚ) (23/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2816 entropy_full_chunk_22 (by norm_num) (by norm_num)
theorem entropy_all_to_3072 : ActualEntropyBlock 0 3072 (1247356721/500000000000:ℚ) (3/15625000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_2944 entropy_full_chunk_23 (by norm_num) (by norm_num)
theorem entropy_all_to_3200 : ActualEntropyBlock 0 3200 (1523213591/500000000000:ℚ) (1/5000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3072 entropy_full_chunk_24 (by norm_num) (by norm_num)
theorem entropy_all_to_3328 : ActualEntropyBlock 0 3328 (11194729/3125000000:ℚ) (13/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3200 entropy_full_chunk_25 (by norm_num) (by norm_num)
theorem entropy_all_to_3456 : ActualEntropyBlock 0 3456 (256565911/62500000000:ℚ) (27/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3328 entropy_full_chunk_26 (by norm_num) (by norm_num)
theorem entropy_all_to_3584 : ActualEntropyBlock 0 3584 (4616553329/1000000000000:ℚ) (7/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3456 entropy_full_chunk_27 (by norm_num) (by norm_num)
theorem entropy_all_to_3712 : ActualEntropyBlock 0 3712 (2805842979/500000000000:ℚ) (29/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3584 entropy_full_chunk_28 (by norm_num) (by norm_num)
theorem entropy_all_to_3840 : ActualEntropyBlock 0 3840 (6575180709/1000000000000:ℚ) (3/12500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3712 entropy_full_chunk_29 (by norm_num) (by norm_num)
theorem entropy_all_to_3968 : ActualEntropyBlock 0 3968 (3756198963/500000000000:ℚ) (31/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3840 entropy_full_chunk_30 (by norm_num) (by norm_num)
theorem entropy_all_to_4096 : ActualEntropyBlock 0 4096 (1685427791/200000000000:ℚ) (1/3906250000:ℚ) := by
  exact actual_blocks_join entropy_all_to_3968 entropy_full_chunk_31 (by norm_num) (by norm_num)
theorem entropy_all_to_4224 : ActualEntropyBlock 0 4224 (5100408001/500000000000:ℚ) (33/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4096 entropy_full_chunk_32 (by norm_num) (by norm_num)
theorem entropy_all_to_4352 : ActualEntropyBlock 0 4352 (2977813201/250000000000:ℚ) (17/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4224 entropy_full_chunk_33 (by norm_num) (by norm_num)
theorem entropy_all_to_4480 : ActualEntropyBlock 0 4480 (6784579749/500000000000:ℚ) (7/25000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4352 entropy_full_chunk_34 (by norm_num) (by norm_num)
theorem entropy_all_to_4608 : ActualEntropyBlock 0 4608 (7591066269/500000000000:ℚ) (9/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4480 entropy_full_chunk_35 (by norm_num) (by norm_num)
theorem entropy_all_to_4736 : ActualEntropyBlock 0 4736 (9148160677/500000000000:ℚ) (37/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4608 entropy_full_chunk_36 (by norm_num) (by norm_num)
theorem entropy_all_to_4864 : ActualEntropyBlock 0 4864 (21284105781/1000000000000:ℚ) (19/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4736 entropy_full_chunk_37 (by norm_num) (by norm_num)
theorem entropy_all_to_4992 : ActualEntropyBlock 0 4992 (4833377167/200000000000:ℚ) (39/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4864 entropy_full_chunk_38 (by norm_num) (by norm_num)
theorem entropy_all_to_5120 : ActualEntropyBlock 0 5120 (842495087/31250000000:ℚ) (1/3125000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_4992 entropy_full_chunk_39 (by norm_num) (by norm_num)
theorem entropy_all_to_5248 : ActualEntropyBlock 0 5248 (32321971019/1000000000000:ℚ) (41/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5120 entropy_full_chunk_40 (by norm_num) (by norm_num)
theorem entropy_all_to_5376 : ActualEntropyBlock 0 5376 (37431478929/1000000000000:ℚ) (21/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5248 entropy_full_chunk_41 (by norm_num) (by norm_num)
theorem entropy_all_to_5504 : ActualEntropyBlock 0 5504 (1058278297/25000000000:ℚ) (43/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5376 entropy_full_chunk_42 (by norm_num) (by norm_num)
theorem entropy_all_to_5632 : ActualEntropyBlock 0 5632 (9410254947/200000000000:ℚ) (11/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5504 entropy_full_chunk_43 (by norm_num) (by norm_num)
theorem entropy_all_to_5760 : ActualEntropyBlock 0 5760 (11208722253/200000000000:ℚ) (9/25000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5632 entropy_full_chunk_44 (by norm_num) (by norm_num)
theorem entropy_all_to_5888 : ActualEntropyBlock 0 5888 (32265668893/500000000000:ℚ) (23/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5760 entropy_full_chunk_45 (by norm_num) (by norm_num)
theorem entropy_all_to_6016 : ActualEntropyBlock 0 6016 (9074994369/125000000000:ℚ) (47/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_5888 entropy_full_chunk_46 (by norm_num) (by norm_num)
theorem entropy_all_to_6144 : ActualEntropyBlock 0 6144 (20077538639/250000000000:ℚ) (3/7812500000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6016 entropy_full_chunk_47 (by norm_num) (by norm_num)
theorem entropy_all_to_6272 : ActualEntropyBlock 0 6272 (94835031697/1000000000000:ℚ) (49/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6144 entropy_full_chunk_48 (by norm_num) (by norm_num)
theorem entropy_all_to_6400 : ActualEntropyBlock 0 6400 (6772105327/62500000000:ℚ) (1/2500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6272 entropy_full_chunk_49 (by norm_num) (by norm_num)
theorem entropy_all_to_6528 : ActualEntropyBlock 0 6528 (30259327577/250000000000:ℚ) (51/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6400 entropy_full_chunk_50 (by norm_num) (by norm_num)
theorem entropy_all_to_6656 : ActualEntropyBlock 0 6656 (133007534063/1000000000000:ℚ) (13/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6528 entropy_full_chunk_51 (by norm_num) (by norm_num)
theorem entropy_all_to_6784 : ActualEntropyBlock 0 6784 (155165263147/1000000000000:ℚ) (53/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6656 entropy_full_chunk_52 (by norm_num) (by norm_num)
theorem entropy_all_to_6912 : ActualEntropyBlock 0 6912 (87664018677/500000000000:ℚ) (27/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6784 entropy_full_chunk_53 (by norm_num) (by norm_num)
theorem entropy_all_to_7040 : ActualEntropyBlock 0 7040 (96920091147/500000000000:ℚ) (11/25000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_6912 entropy_full_chunk_54 (by norm_num) (by norm_num)
theorem entropy_all_to_7168 : ActualEntropyBlock 0 7168 (210946867613/1000000000000:ℚ) (7/15625000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7040 entropy_full_chunk_55 (by norm_num) (by norm_num)
theorem entropy_all_to_7296 : ActualEntropyBlock 0 7296 (120830017849/500000000000:ℚ) (57/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7168 entropy_full_chunk_56 (by norm_num) (by norm_num)
theorem entropy_all_to_7424 : ActualEntropyBlock 0 7424 (134245477679/500000000000:ℚ) (29/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7296 entropy_full_chunk_57 (by norm_num) (by norm_num)
theorem entropy_all_to_7552 : ActualEntropyBlock 0 7552 (3651756603/12500000000:ℚ) (59/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7424 entropy_full_chunk_58 (by norm_num) (by norm_num)
theorem entropy_all_to_7680 : ActualEntropyBlock 0 7680 (7827757423/25000000000:ℚ) (3/6250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7552 entropy_full_chunk_59 (by norm_num) (by norm_num)
theorem entropy_all_to_7808 : ActualEntropyBlock 0 7808 (348470093769/1000000000000:ℚ) (61/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7680 entropy_full_chunk_60 (by norm_num) (by norm_num)
theorem entropy_all_to_7936 : ActualEntropyBlock 0 7936 (94175668179/250000000000:ℚ) (31/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7808 entropy_full_chunk_61 (by norm_num) (by norm_num)
theorem entropy_all_to_8064 : ActualEntropyBlock 0 8064 (199633525973/500000000000:ℚ) (63/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_7936 entropy_full_chunk_62 (by norm_num) (by norm_num)
theorem entropy_all_to_8192 : ActualEntropyBlock 0 8192 (417212659001/1000000000000:ℚ) (1/1953125000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8064 entropy_full_chunk_63 (by norm_num) (by norm_num)
theorem entropy_all_to_8320 : ActualEntropyBlock 0 8320 (110569784163/250000000000:ℚ) (13/25000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8192 entropy_full_chunk_64 (by norm_num) (by norm_num)
theorem entropy_all_to_8448 : ActualEntropyBlock 0 8448 (114098736359/250000000000:ℚ) (33/62500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8320 entropy_full_chunk_65 (by norm_num) (by norm_num)
theorem entropy_all_to_8576 : ActualEntropyBlock 0 8576 (23128308733/50000000000:ℚ) (67/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8448 entropy_full_chunk_66 (by norm_num) (by norm_num)
theorem entropy_all_to_8704 : ActualEntropyBlock 0 8704 (462895560589/1000000000000:ℚ) (17/31250000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8576 entropy_full_chunk_67 (by norm_num) (by norm_num)
theorem entropy_all_to_8832 : ActualEntropyBlock 0 8832 (451746999639/1000000000000:ℚ) (69/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8704 entropy_full_chunk_68 (by norm_num) (by norm_num)
theorem entropy_all_to_8960 : ActualEntropyBlock 0 8960 (86201182541/200000000000:ℚ) (7/12500000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8832 entropy_full_chunk_69 (by norm_num) (by norm_num)
theorem entropy_all_to_9088 : ActualEntropyBlock 0 9088 (81062185197/200000000000:ℚ) (12618630417/500000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_8960 entropy_full_chunk_70 (by norm_num) (by norm_num)
theorem entropy_all_to_9216 : ActualEntropyBlock 0 9216 (377380612169/1000000000000:ℚ) (133545103973/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9088 entropy_full_chunk_71 (by norm_num) (by norm_num)
theorem entropy_all_to_9344 : ActualEntropyBlock 0 9344 (20023836209/62500000000:ℚ) (1018529327/1562500000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9216 entropy_full_chunk_72 (by norm_num) (by norm_num)
theorem entropy_all_to_9472 : ActualEntropyBlock 0 9472 (265925174193/1000000000000:ℚ) (205054447571/125000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9344 entropy_full_chunk_73 (by norm_num) (by norm_num)
theorem entropy_all_to_9600 : ActualEntropyBlock 0 9600 (215604340187/1000000000000:ℚ) (316992580777/100000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9472 entropy_full_chunk_74 (by norm_num) (by norm_num)
theorem entropy_all_to_9728 : ActualEntropyBlock 0 9728 (169463012839/1000000000000:ℚ) (2650250467179/500000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9600 entropy_full_chunk_75 (by norm_num) (by norm_num)
theorem entropy_all_to_9856 : ActualEntropyBlock 0 9856 (87818058071/1000000000000:ℚ) (2314024280723/200000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9728 entropy_full_chunk_76 (by norm_num) (by norm_num)
theorem entropy_all_to_9984 : ActualEntropyBlock 0 9984 (16607824297/1000000000000:ℚ) (4159290886353/200000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9856 entropy_full_chunk_77 (by norm_num) (by norm_num)
theorem entropy_all_to_10112 : ActualEntropyBlock 0 10112 (-23819820317/500000000000:ℚ) (3326299246227/100000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_9984 entropy_full_chunk_78 (by norm_num) (by norm_num)
theorem entropy_all_to_10240 : ActualEntropyBlock 0 10240 (-53640075129/500000000000:ℚ) (49207741837743/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_10112 entropy_full_chunk_79 (by norm_num) (by norm_num)
theorem entropy_all_to_10368 : ActualEntropyBlock 0 10368 (-109156905631/500000000000:ℚ) (92338588842743/1000000000000:ℚ) := by
  exact actual_blocks_join entropy_all_to_10240 entropy_full_chunk_80 (by norm_num) (by norm_num)
theorem entropy_all_panels: ActualEntropyBlock 0 10368 (-109156905631/500000000000:ℚ) (92338588842743/1000000000000:ℚ) := entropy_all_to_10368
end Caloric.Actual
