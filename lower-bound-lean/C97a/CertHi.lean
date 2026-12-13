module

public import C97a.CertHiCore
public import C97a.CertHi0
public import C97a.CertHi1
public import C97a.CertHi2
public import C97a.CertHi3
public import C97a.CertHi4
public import C97a.CertHi5
public import C97a.CertHi6
public import C97a.CertHi7

@[expose] public section

open Real Finset

namespace ErdosC97a

private lemma hiGroup_0 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (0 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (0 + 0) = 320 from rfl]; exact hiChunk_0
  | 1 => rw [show 320 + 8 * (0 + 1) = 328 from rfl]; exact hiChunk_1
  | 2 => rw [show 320 + 8 * (0 + 2) = 336 from rfl]; exact hiChunk_2
  | 3 => rw [show 320 + 8 * (0 + 3) = 344 from rfl]; exact hiChunk_3
  | 4 => rw [show 320 + 8 * (0 + 4) = 352 from rfl]; exact hiChunk_4
  | 5 => rw [show 320 + 8 * (0 + 5) = 360 from rfl]; exact hiChunk_5
  | 6 => rw [show 320 + 8 * (0 + 6) = 368 from rfl]; exact hiChunk_6
  | 7 => rw [show 320 + 8 * (0 + 7) = 376 from rfl]; exact hiChunk_7
  | 8 => rw [show 320 + 8 * (0 + 8) = 384 from rfl]; exact hiChunk_8
  | 9 => rw [show 320 + 8 * (0 + 9) = 392 from rfl]; exact hiChunk_9
  | 10 => rw [show 320 + 8 * (0 + 10) = 400 from rfl]; exact hiChunk_10
  | 11 => rw [show 320 + 8 * (0 + 11) = 408 from rfl]; exact hiChunk_11
  | 12 => rw [show 320 + 8 * (0 + 12) = 416 from rfl]; exact hiChunk_12
  | 13 => rw [show 320 + 8 * (0 + 13) = 424 from rfl]; exact hiChunk_13
  | 14 => rw [show 320 + 8 * (0 + 14) = 432 from rfl]; exact hiChunk_14
  | 15 => rw [show 320 + 8 * (0 + 15) = 440 from rfl]; exact hiChunk_15
  | 16 => rw [show 320 + 8 * (0 + 16) = 448 from rfl]; exact hiChunk_16
  | 17 => rw [show 320 + 8 * (0 + 17) = 456 from rfl]; exact hiChunk_17
  | 18 => rw [show 320 + 8 * (0 + 18) = 464 from rfl]; exact hiChunk_18
  | 19 => rw [show 320 + 8 * (0 + 19) = 472 from rfl]; exact hiChunk_19
  | 20 => rw [show 320 + 8 * (0 + 20) = 480 from rfl]; exact hiChunk_20
  | 21 => rw [show 320 + 8 * (0 + 21) = 488 from rfl]; exact hiChunk_21
  | 22 => rw [show 320 + 8 * (0 + 22) = 496 from rfl]; exact hiChunk_22
  | 23 => rw [show 320 + 8 * (0 + 23) = 504 from rfl]; exact hiChunk_23
  | 24 => rw [show 320 + 8 * (0 + 24) = 512 from rfl]; exact hiChunk_24
  | 25 => rw [show 320 + 8 * (0 + 25) = 520 from rfl]; exact hiChunk_25
  | 26 => rw [show 320 + 8 * (0 + 26) = 528 from rfl]; exact hiChunk_26
  | k + 27 => omega

private lemma hiGroup_1 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (27 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (27 + 0) = 536 from rfl]; exact hiChunk_27
  | 1 => rw [show 320 + 8 * (27 + 1) = 544 from rfl]; exact hiChunk_28
  | 2 => rw [show 320 + 8 * (27 + 2) = 552 from rfl]; exact hiChunk_29
  | 3 => rw [show 320 + 8 * (27 + 3) = 560 from rfl]; exact hiChunk_30
  | 4 => rw [show 320 + 8 * (27 + 4) = 568 from rfl]; exact hiChunk_31
  | 5 => rw [show 320 + 8 * (27 + 5) = 576 from rfl]; exact hiChunk_32
  | 6 => rw [show 320 + 8 * (27 + 6) = 584 from rfl]; exact hiChunk_33
  | 7 => rw [show 320 + 8 * (27 + 7) = 592 from rfl]; exact hiChunk_34
  | 8 => rw [show 320 + 8 * (27 + 8) = 600 from rfl]; exact hiChunk_35
  | 9 => rw [show 320 + 8 * (27 + 9) = 608 from rfl]; exact hiChunk_36
  | 10 => rw [show 320 + 8 * (27 + 10) = 616 from rfl]; exact hiChunk_37
  | 11 => rw [show 320 + 8 * (27 + 11) = 624 from rfl]; exact hiChunk_38
  | 12 => rw [show 320 + 8 * (27 + 12) = 632 from rfl]; exact hiChunk_39
  | 13 => rw [show 320 + 8 * (27 + 13) = 640 from rfl]; exact hiChunk_40
  | 14 => rw [show 320 + 8 * (27 + 14) = 648 from rfl]; exact hiChunk_41
  | 15 => rw [show 320 + 8 * (27 + 15) = 656 from rfl]; exact hiChunk_42
  | 16 => rw [show 320 + 8 * (27 + 16) = 664 from rfl]; exact hiChunk_43
  | 17 => rw [show 320 + 8 * (27 + 17) = 672 from rfl]; exact hiChunk_44
  | 18 => rw [show 320 + 8 * (27 + 18) = 680 from rfl]; exact hiChunk_45
  | 19 => rw [show 320 + 8 * (27 + 19) = 688 from rfl]; exact hiChunk_46
  | 20 => rw [show 320 + 8 * (27 + 20) = 696 from rfl]; exact hiChunk_47
  | 21 => rw [show 320 + 8 * (27 + 21) = 704 from rfl]; exact hiChunk_48
  | 22 => rw [show 320 + 8 * (27 + 22) = 712 from rfl]; exact hiChunk_49
  | 23 => rw [show 320 + 8 * (27 + 23) = 720 from rfl]; exact hiChunk_50
  | 24 => rw [show 320 + 8 * (27 + 24) = 728 from rfl]; exact hiChunk_51
  | 25 => rw [show 320 + 8 * (27 + 25) = 736 from rfl]; exact hiChunk_52
  | 26 => rw [show 320 + 8 * (27 + 26) = 744 from rfl]; exact hiChunk_53
  | k + 27 => omega

private lemma hiGroup_2 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (54 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (54 + 0) = 752 from rfl]; exact hiChunk_54
  | 1 => rw [show 320 + 8 * (54 + 1) = 760 from rfl]; exact hiChunk_55
  | 2 => rw [show 320 + 8 * (54 + 2) = 768 from rfl]; exact hiChunk_56
  | 3 => rw [show 320 + 8 * (54 + 3) = 776 from rfl]; exact hiChunk_57
  | 4 => rw [show 320 + 8 * (54 + 4) = 784 from rfl]; exact hiChunk_58
  | 5 => rw [show 320 + 8 * (54 + 5) = 792 from rfl]; exact hiChunk_59
  | 6 => rw [show 320 + 8 * (54 + 6) = 800 from rfl]; exact hiChunk_60
  | 7 => rw [show 320 + 8 * (54 + 7) = 808 from rfl]; exact hiChunk_61
  | 8 => rw [show 320 + 8 * (54 + 8) = 816 from rfl]; exact hiChunk_62
  | 9 => rw [show 320 + 8 * (54 + 9) = 824 from rfl]; exact hiChunk_63
  | 10 => rw [show 320 + 8 * (54 + 10) = 832 from rfl]; exact hiChunk_64
  | 11 => rw [show 320 + 8 * (54 + 11) = 840 from rfl]; exact hiChunk_65
  | 12 => rw [show 320 + 8 * (54 + 12) = 848 from rfl]; exact hiChunk_66
  | 13 => rw [show 320 + 8 * (54 + 13) = 856 from rfl]; exact hiChunk_67
  | 14 => rw [show 320 + 8 * (54 + 14) = 864 from rfl]; exact hiChunk_68
  | 15 => rw [show 320 + 8 * (54 + 15) = 872 from rfl]; exact hiChunk_69
  | 16 => rw [show 320 + 8 * (54 + 16) = 880 from rfl]; exact hiChunk_70
  | 17 => rw [show 320 + 8 * (54 + 17) = 888 from rfl]; exact hiChunk_71
  | 18 => rw [show 320 + 8 * (54 + 18) = 896 from rfl]; exact hiChunk_72
  | 19 => rw [show 320 + 8 * (54 + 19) = 904 from rfl]; exact hiChunk_73
  | 20 => rw [show 320 + 8 * (54 + 20) = 912 from rfl]; exact hiChunk_74
  | 21 => rw [show 320 + 8 * (54 + 21) = 920 from rfl]; exact hiChunk_75
  | 22 => rw [show 320 + 8 * (54 + 22) = 928 from rfl]; exact hiChunk_76
  | 23 => rw [show 320 + 8 * (54 + 23) = 936 from rfl]; exact hiChunk_77
  | 24 => rw [show 320 + 8 * (54 + 24) = 944 from rfl]; exact hiChunk_78
  | 25 => rw [show 320 + 8 * (54 + 25) = 952 from rfl]; exact hiChunk_79
  | 26 => rw [show 320 + 8 * (54 + 26) = 960 from rfl]; exact hiChunk_80
  | k + 27 => omega

private lemma hiGroup_3 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (81 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (81 + 0) = 968 from rfl]; exact hiChunk_81
  | 1 => rw [show 320 + 8 * (81 + 1) = 976 from rfl]; exact hiChunk_82
  | 2 => rw [show 320 + 8 * (81 + 2) = 984 from rfl]; exact hiChunk_83
  | 3 => rw [show 320 + 8 * (81 + 3) = 992 from rfl]; exact hiChunk_84
  | 4 => rw [show 320 + 8 * (81 + 4) = 1000 from rfl]; exact hiChunk_85
  | 5 => rw [show 320 + 8 * (81 + 5) = 1008 from rfl]; exact hiChunk_86
  | 6 => rw [show 320 + 8 * (81 + 6) = 1016 from rfl]; exact hiChunk_87
  | 7 => rw [show 320 + 8 * (81 + 7) = 1024 from rfl]; exact hiChunk_88
  | 8 => rw [show 320 + 8 * (81 + 8) = 1032 from rfl]; exact hiChunk_89
  | 9 => rw [show 320 + 8 * (81 + 9) = 1040 from rfl]; exact hiChunk_90
  | 10 => rw [show 320 + 8 * (81 + 10) = 1048 from rfl]; exact hiChunk_91
  | 11 => rw [show 320 + 8 * (81 + 11) = 1056 from rfl]; exact hiChunk_92
  | 12 => rw [show 320 + 8 * (81 + 12) = 1064 from rfl]; exact hiChunk_93
  | 13 => rw [show 320 + 8 * (81 + 13) = 1072 from rfl]; exact hiChunk_94
  | 14 => rw [show 320 + 8 * (81 + 14) = 1080 from rfl]; exact hiChunk_95
  | 15 => rw [show 320 + 8 * (81 + 15) = 1088 from rfl]; exact hiChunk_96
  | 16 => rw [show 320 + 8 * (81 + 16) = 1096 from rfl]; exact hiChunk_97
  | 17 => rw [show 320 + 8 * (81 + 17) = 1104 from rfl]; exact hiChunk_98
  | 18 => rw [show 320 + 8 * (81 + 18) = 1112 from rfl]; exact hiChunk_99
  | 19 => rw [show 320 + 8 * (81 + 19) = 1120 from rfl]; exact hiChunk_100
  | 20 => rw [show 320 + 8 * (81 + 20) = 1128 from rfl]; exact hiChunk_101
  | 21 => rw [show 320 + 8 * (81 + 21) = 1136 from rfl]; exact hiChunk_102
  | 22 => rw [show 320 + 8 * (81 + 22) = 1144 from rfl]; exact hiChunk_103
  | 23 => rw [show 320 + 8 * (81 + 23) = 1152 from rfl]; exact hiChunk_104
  | 24 => rw [show 320 + 8 * (81 + 24) = 1160 from rfl]; exact hiChunk_105
  | 25 => rw [show 320 + 8 * (81 + 25) = 1168 from rfl]; exact hiChunk_106
  | 26 => rw [show 320 + 8 * (81 + 26) = 1176 from rfl]; exact hiChunk_107
  | k + 27 => omega

private lemma hiGroup_4 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (108 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (108 + 0) = 1184 from rfl]; exact hiChunk_108
  | 1 => rw [show 320 + 8 * (108 + 1) = 1192 from rfl]; exact hiChunk_109
  | 2 => rw [show 320 + 8 * (108 + 2) = 1200 from rfl]; exact hiChunk_110
  | 3 => rw [show 320 + 8 * (108 + 3) = 1208 from rfl]; exact hiChunk_111
  | 4 => rw [show 320 + 8 * (108 + 4) = 1216 from rfl]; exact hiChunk_112
  | 5 => rw [show 320 + 8 * (108 + 5) = 1224 from rfl]; exact hiChunk_113
  | 6 => rw [show 320 + 8 * (108 + 6) = 1232 from rfl]; exact hiChunk_114
  | 7 => rw [show 320 + 8 * (108 + 7) = 1240 from rfl]; exact hiChunk_115
  | 8 => rw [show 320 + 8 * (108 + 8) = 1248 from rfl]; exact hiChunk_116
  | 9 => rw [show 320 + 8 * (108 + 9) = 1256 from rfl]; exact hiChunk_117
  | 10 => rw [show 320 + 8 * (108 + 10) = 1264 from rfl]; exact hiChunk_118
  | 11 => rw [show 320 + 8 * (108 + 11) = 1272 from rfl]; exact hiChunk_119
  | 12 => rw [show 320 + 8 * (108 + 12) = 1280 from rfl]; exact hiChunk_120
  | 13 => rw [show 320 + 8 * (108 + 13) = 1288 from rfl]; exact hiChunk_121
  | 14 => rw [show 320 + 8 * (108 + 14) = 1296 from rfl]; exact hiChunk_122
  | 15 => rw [show 320 + 8 * (108 + 15) = 1304 from rfl]; exact hiChunk_123
  | 16 => rw [show 320 + 8 * (108 + 16) = 1312 from rfl]; exact hiChunk_124
  | 17 => rw [show 320 + 8 * (108 + 17) = 1320 from rfl]; exact hiChunk_125
  | 18 => rw [show 320 + 8 * (108 + 18) = 1328 from rfl]; exact hiChunk_126
  | 19 => rw [show 320 + 8 * (108 + 19) = 1336 from rfl]; exact hiChunk_127
  | 20 => rw [show 320 + 8 * (108 + 20) = 1344 from rfl]; exact hiChunk_128
  | 21 => rw [show 320 + 8 * (108 + 21) = 1352 from rfl]; exact hiChunk_129
  | 22 => rw [show 320 + 8 * (108 + 22) = 1360 from rfl]; exact hiChunk_130
  | 23 => rw [show 320 + 8 * (108 + 23) = 1368 from rfl]; exact hiChunk_131
  | 24 => rw [show 320 + 8 * (108 + 24) = 1376 from rfl]; exact hiChunk_132
  | 25 => rw [show 320 + 8 * (108 + 25) = 1384 from rfl]; exact hiChunk_133
  | 26 => rw [show 320 + 8 * (108 + 26) = 1392 from rfl]; exact hiChunk_134
  | k + 27 => omega

private lemma hiGroup_5 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (135 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (135 + 0) = 1400 from rfl]; exact hiChunk_135
  | 1 => rw [show 320 + 8 * (135 + 1) = 1408 from rfl]; exact hiChunk_136
  | 2 => rw [show 320 + 8 * (135 + 2) = 1416 from rfl]; exact hiChunk_137
  | 3 => rw [show 320 + 8 * (135 + 3) = 1424 from rfl]; exact hiChunk_138
  | 4 => rw [show 320 + 8 * (135 + 4) = 1432 from rfl]; exact hiChunk_139
  | 5 => rw [show 320 + 8 * (135 + 5) = 1440 from rfl]; exact hiChunk_140
  | 6 => rw [show 320 + 8 * (135 + 6) = 1448 from rfl]; exact hiChunk_141
  | 7 => rw [show 320 + 8 * (135 + 7) = 1456 from rfl]; exact hiChunk_142
  | 8 => rw [show 320 + 8 * (135 + 8) = 1464 from rfl]; exact hiChunk_143
  | 9 => rw [show 320 + 8 * (135 + 9) = 1472 from rfl]; exact hiChunk_144
  | 10 => rw [show 320 + 8 * (135 + 10) = 1480 from rfl]; exact hiChunk_145
  | 11 => rw [show 320 + 8 * (135 + 11) = 1488 from rfl]; exact hiChunk_146
  | 12 => rw [show 320 + 8 * (135 + 12) = 1496 from rfl]; exact hiChunk_147
  | 13 => rw [show 320 + 8 * (135 + 13) = 1504 from rfl]; exact hiChunk_148
  | 14 => rw [show 320 + 8 * (135 + 14) = 1512 from rfl]; exact hiChunk_149
  | 15 => rw [show 320 + 8 * (135 + 15) = 1520 from rfl]; exact hiChunk_150
  | 16 => rw [show 320 + 8 * (135 + 16) = 1528 from rfl]; exact hiChunk_151
  | 17 => rw [show 320 + 8 * (135 + 17) = 1536 from rfl]; exact hiChunk_152
  | 18 => rw [show 320 + 8 * (135 + 18) = 1544 from rfl]; exact hiChunk_153
  | 19 => rw [show 320 + 8 * (135 + 19) = 1552 from rfl]; exact hiChunk_154
  | 20 => rw [show 320 + 8 * (135 + 20) = 1560 from rfl]; exact hiChunk_155
  | 21 => rw [show 320 + 8 * (135 + 21) = 1568 from rfl]; exact hiChunk_156
  | 22 => rw [show 320 + 8 * (135 + 22) = 1576 from rfl]; exact hiChunk_157
  | 23 => rw [show 320 + 8 * (135 + 23) = 1584 from rfl]; exact hiChunk_158
  | 24 => rw [show 320 + 8 * (135 + 24) = 1592 from rfl]; exact hiChunk_159
  | 25 => rw [show 320 + 8 * (135 + 25) = 1600 from rfl]; exact hiChunk_160
  | 26 => rw [show 320 + 8 * (135 + 26) = 1608 from rfl]; exact hiChunk_161
  | k + 27 => omega

private lemma hiGroup_6 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (162 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (162 + 0) = 1616 from rfl]; exact hiChunk_162
  | 1 => rw [show 320 + 8 * (162 + 1) = 1624 from rfl]; exact hiChunk_163
  | 2 => rw [show 320 + 8 * (162 + 2) = 1632 from rfl]; exact hiChunk_164
  | 3 => rw [show 320 + 8 * (162 + 3) = 1640 from rfl]; exact hiChunk_165
  | 4 => rw [show 320 + 8 * (162 + 4) = 1648 from rfl]; exact hiChunk_166
  | 5 => rw [show 320 + 8 * (162 + 5) = 1656 from rfl]; exact hiChunk_167
  | 6 => rw [show 320 + 8 * (162 + 6) = 1664 from rfl]; exact hiChunk_168
  | 7 => rw [show 320 + 8 * (162 + 7) = 1672 from rfl]; exact hiChunk_169
  | 8 => rw [show 320 + 8 * (162 + 8) = 1680 from rfl]; exact hiChunk_170
  | 9 => rw [show 320 + 8 * (162 + 9) = 1688 from rfl]; exact hiChunk_171
  | 10 => rw [show 320 + 8 * (162 + 10) = 1696 from rfl]; exact hiChunk_172
  | 11 => rw [show 320 + 8 * (162 + 11) = 1704 from rfl]; exact hiChunk_173
  | 12 => rw [show 320 + 8 * (162 + 12) = 1712 from rfl]; exact hiChunk_174
  | 13 => rw [show 320 + 8 * (162 + 13) = 1720 from rfl]; exact hiChunk_175
  | 14 => rw [show 320 + 8 * (162 + 14) = 1728 from rfl]; exact hiChunk_176
  | 15 => rw [show 320 + 8 * (162 + 15) = 1736 from rfl]; exact hiChunk_177
  | 16 => rw [show 320 + 8 * (162 + 16) = 1744 from rfl]; exact hiChunk_178
  | 17 => rw [show 320 + 8 * (162 + 17) = 1752 from rfl]; exact hiChunk_179
  | 18 => rw [show 320 + 8 * (162 + 18) = 1760 from rfl]; exact hiChunk_180
  | 19 => rw [show 320 + 8 * (162 + 19) = 1768 from rfl]; exact hiChunk_181
  | 20 => rw [show 320 + 8 * (162 + 20) = 1776 from rfl]; exact hiChunk_182
  | 21 => rw [show 320 + 8 * (162 + 21) = 1784 from rfl]; exact hiChunk_183
  | 22 => rw [show 320 + 8 * (162 + 22) = 1792 from rfl]; exact hiChunk_184
  | 23 => rw [show 320 + 8 * (162 + 23) = 1800 from rfl]; exact hiChunk_185
  | 24 => rw [show 320 + 8 * (162 + 24) = 1808 from rfl]; exact hiChunk_186
  | 25 => rw [show 320 + 8 * (162 + 25) = 1816 from rfl]; exact hiChunk_187
  | 26 => rw [show 320 + 8 * (162 + 26) = 1824 from rfl]; exact hiChunk_188
  | k + 27 => omega

private lemma hiGroup_7 (k : ℕ) (hk : k < 27) : checkHiChunk (320 + 8 * (189 + k)) = true := by
  match k with
  | 0 => rw [show 320 + 8 * (189 + 0) = 1832 from rfl]; exact hiChunk_189
  | 1 => rw [show 320 + 8 * (189 + 1) = 1840 from rfl]; exact hiChunk_190
  | 2 => rw [show 320 + 8 * (189 + 2) = 1848 from rfl]; exact hiChunk_191
  | 3 => rw [show 320 + 8 * (189 + 3) = 1856 from rfl]; exact hiChunk_192
  | 4 => rw [show 320 + 8 * (189 + 4) = 1864 from rfl]; exact hiChunk_193
  | 5 => rw [show 320 + 8 * (189 + 5) = 1872 from rfl]; exact hiChunk_194
  | 6 => rw [show 320 + 8 * (189 + 6) = 1880 from rfl]; exact hiChunk_195
  | 7 => rw [show 320 + 8 * (189 + 7) = 1888 from rfl]; exact hiChunk_196
  | 8 => rw [show 320 + 8 * (189 + 8) = 1896 from rfl]; exact hiChunk_197
  | 9 => rw [show 320 + 8 * (189 + 9) = 1904 from rfl]; exact hiChunk_198
  | 10 => rw [show 320 + 8 * (189 + 10) = 1912 from rfl]; exact hiChunk_199
  | 11 => rw [show 320 + 8 * (189 + 11) = 1920 from rfl]; exact hiChunk_200
  | 12 => rw [show 320 + 8 * (189 + 12) = 1928 from rfl]; exact hiChunk_201
  | 13 => rw [show 320 + 8 * (189 + 13) = 1936 from rfl]; exact hiChunk_202
  | 14 => rw [show 320 + 8 * (189 + 14) = 1944 from rfl]; exact hiChunk_203
  | 15 => rw [show 320 + 8 * (189 + 15) = 1952 from rfl]; exact hiChunk_204
  | 16 => rw [show 320 + 8 * (189 + 16) = 1960 from rfl]; exact hiChunk_205
  | 17 => rw [show 320 + 8 * (189 + 17) = 1968 from rfl]; exact hiChunk_206
  | 18 => rw [show 320 + 8 * (189 + 18) = 1976 from rfl]; exact hiChunk_207
  | 19 => rw [show 320 + 8 * (189 + 19) = 1984 from rfl]; exact hiChunk_208
  | 20 => rw [show 320 + 8 * (189 + 20) = 1992 from rfl]; exact hiChunk_209
  | 21 => rw [show 320 + 8 * (189 + 21) = 2000 from rfl]; exact hiChunk_210
  | 22 => rw [show 320 + 8 * (189 + 22) = 2008 from rfl]; exact hiChunk_211
  | 23 => rw [show 320 + 8 * (189 + 23) = 2016 from rfl]; exact hiChunk_212
  | 24 => rw [show 320 + 8 * (189 + 24) = 2024 from rfl]; exact hiChunk_213
  | 25 => rw [show 320 + 8 * (189 + 25) = 2032 from rfl]; exact hiChunk_214
  | 26 => rw [show 320 + 8 * (189 + 26) = 2040 from rfl]; exact hiChunk_215
  | k + 27 => omega

private lemma hiChunk_all (c : ℕ) (hc : c < 216) : checkHiChunk (320 + 8 * c) = true := by
  have hq : c / 27 < 8 := by omega
  have hr : c % 27 < 27 := Nat.mod_lt c (by decide)
  have hdef : 320 + 8 * c = 320 + 8 * (27 * (c / 27) + c % 27) := by omega
  rw [hdef]
  match hdiv : c / 27 with
  | 0 => rw [show 27 * 0 = 0 from rfl]; exact hiGroup_0 (c % 27) hr
  | 1 => rw [show 27 * 1 = 27 from rfl]; exact hiGroup_1 (c % 27) hr
  | 2 => rw [show 27 * 2 = 54 from rfl]; exact hiGroup_2 (c % 27) hr
  | 3 => rw [show 27 * 3 = 81 from rfl]; exact hiGroup_3 (c % 27) hr
  | 4 => rw [show 27 * 4 = 108 from rfl]; exact hiGroup_4 (c % 27) hr
  | 5 => rw [show 27 * 5 = 135 from rfl]; exact hiGroup_5 (c % 27) hr
  | 6 => rw [show 27 * 6 = 162 from rfl]; exact hiGroup_6 (c % 27) hr
  | 7 => rw [show 27 * 7 = 189 from rfl]; exact hiGroup_7 (c % 27) hr
  | q + 8 => omega
theorem abs_hTotal_le_B_on_10_64 {x : ℝ} (hx1 : 10 ≤ x) (hx2 : x ≤ 64) :
    |c97aCert.hTotal x| ≤ B_bound := by
  let j : ℕ := min 2047 (Nat.floor (32 * x))
  have h32_lo : (320 : ℝ) ≤ 32 * x := by linarith
  have h32_hi : 32 * x ≤ 2048 := by linarith
  have hfl_ge : 320 ≤ Nat.floor (32 * x) := Nat.le_floor (by exact_mod_cast h32_lo)
  have hj1 : 320 ≤ j := le_min (by decide) hfl_ge
  have hj2 : j < 2048 := lt_of_le_of_lt (min_le_left _ _) (by decide)
  have hj_lo : (j : ℝ) ≤ 32 * x := by
    dsimp only [j]
    by_cases h : Nat.floor (32 * x) ≤ 2047
    · rw [min_eq_right h]; exact Nat.floor_le (by linarith)
    · rw [min_eq_left (by omega : 2047 ≤ Nat.floor (32 * x))]
      have hge : 2048 ≤ Nat.floor (32 * x) := by omega
      have h1 : (2048 : ℝ) ≤ 32 * x := (Nat.le_floor_iff (by linarith)).mp hge
      push_cast; linarith
  have hj_hi : 32 * x ≤ (j : ℝ) + 1 := by
    dsimp only [j]
    by_cases h : Nat.floor (32 * x) ≤ 2047
    · rw [min_eq_right h]; exact (Nat.lt_floor_add_one (32 * x)).le
    · rw [min_eq_left (by omega : 2047 ≤ Nat.floor (32 * x))]; push_cast; linarith
  let u : ℝ := 64 * x - ((2 * j + 1 : ℕ) : ℝ)
  have hu1 : -1 ≤ u := by dsimp only [u]; push_cast; linarith
  have hu2 : u ≤ 1 := by dsimp only [u]; push_cast; linarith
  have hx_eq : x = ((2 * j + 1 : ℕ) : ℝ) / 64 + u / 64 := by
    dsimp only [u]; push_cast; ring
  rw [hx_eq]
  set c := (j - 320) / 8
  have hc : c < 216 := by omega
  have hchk := hiChunk_all c hc
  exact abs_hTotal_le_B_of_checkHiChunk (by omega) (by omega) hchk j (by omega) (by omega) u hu1 hu2

end ErdosC97a
