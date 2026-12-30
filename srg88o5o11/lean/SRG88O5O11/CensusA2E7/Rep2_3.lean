import SRG88O5O11.CensusA2E7.Rep2_3_P0
import SRG88O5O11.CensusA2E7.Rep2_3_P1
import SRG88O5O11.CensusA2E7.Rep2_3_P2
import SRG88O5O11.CensusA2E7.Rep2_3_P3
import SRG88O5O11.CensusA2E7.Rep2_3_P4
import SRG88O5O11.CensusA2E7.Rep2_3_P5
import SRG88O5O11.CensusA2E7.Rep2_3_P6

/-!
# Candidates of the orbit vectors: representative 3 for the vector `m` number 2, the candidate lists are complete (generated)

Written by `tools/srg88/census_parent/a2e7_cands.py`.
-/

namespace SRG88O5O11.Census.Rep2_3

open SRG88K SRG88O5O11.Census

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem bins40_ok : ∀ bin ∈ bins40, bin.all (batchOK m2L a0 a1 a2 cert 160 c40) = true := by
  intro bin hbin
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbin
  have hlen : bins40.length = 263 := rfl
  have hj' : j < 263 := by rw [← hlen]; exact hj
  rw [← List.getD_eq_getElem bins40 [] hj]
  interval_cases j
  · exact bin40_0
  · exact bin40_1
  · exact bin40_2
  · exact bin40_3
  · exact bin40_4
  · exact bin40_5
  · exact bin40_6
  · exact bin40_7
  · exact bin40_8
  · exact bin40_9
  · exact bin40_10
  · exact bin40_11
  · exact bin40_12
  · exact bin40_13
  · exact bin40_14
  · exact bin40_15
  · exact bin40_16
  · exact bin40_17
  · exact bin40_18
  · exact bin40_19
  · exact bin40_20
  · exact bin40_21
  · exact bin40_22
  · exact bin40_23
  · exact bin40_24
  · exact bin40_25
  · exact bin40_26
  · exact bin40_27
  · exact bin40_28
  · exact bin40_29
  · exact bin40_30
  · exact bin40_31
  · exact bin40_32
  · exact bin40_33
  · exact bin40_34
  · exact bin40_35
  · exact bin40_36
  · exact bin40_37
  · exact bin40_38
  · exact bin40_39
  · exact bin40_40
  · exact bin40_41
  · exact bin40_42
  · exact bin40_43
  · exact bin40_44
  · exact bin40_45
  · exact bin40_46
  · exact bin40_47
  · exact bin40_48
  · exact bin40_49
  · exact bin40_50
  · exact bin40_51
  · exact bin40_52
  · exact bin40_53
  · exact bin40_54
  · exact bin40_55
  · exact bin40_56
  · exact bin40_57
  · exact bin40_58
  · exact bin40_59
  · exact bin40_60
  · exact bin40_61
  · exact bin40_62
  · exact bin40_63
  · exact bin40_64
  · exact bin40_65
  · exact bin40_66
  · exact bin40_67
  · exact bin40_68
  · exact bin40_69
  · exact bin40_70
  · exact bin40_71
  · exact bin40_72
  · exact bin40_73
  · exact bin40_74
  · exact bin40_75
  · exact bin40_76
  · exact bin40_77
  · exact bin40_78
  · exact bin40_79
  · exact bin40_80
  · exact bin40_81
  · exact bin40_82
  · exact bin40_83
  · exact bin40_84
  · exact bin40_85
  · exact bin40_86
  · exact bin40_87
  · exact bin40_88
  · exact bin40_89
  · exact bin40_90
  · exact bin40_91
  · exact bin40_92
  · exact bin40_93
  · exact bin40_94
  · exact bin40_95
  · exact bin40_96
  · exact bin40_97
  · exact bin40_98
  · exact bin40_99
  · exact bin40_100
  · exact bin40_101
  · exact bin40_102
  · exact bin40_103
  · exact bin40_104
  · exact bin40_105
  · exact bin40_106
  · exact bin40_107
  · exact bin40_108
  · exact bin40_109
  · exact bin40_110
  · exact bin40_111
  · exact bin40_112
  · exact bin40_113
  · exact bin40_114
  · exact bin40_115
  · exact bin40_116
  · exact bin40_117
  · exact bin40_118
  · exact bin40_119
  · exact bin40_120
  · exact bin40_121
  · exact bin40_122
  · exact bin40_123
  · exact bin40_124
  · exact bin40_125
  · exact bin40_126
  · exact bin40_127
  · exact bin40_128
  · exact bin40_129
  · exact bin40_130
  · exact bin40_131
  · exact bin40_132
  · exact bin40_133
  · exact bin40_134
  · exact bin40_135
  · exact bin40_136
  · exact bin40_137
  · exact bin40_138
  · exact bin40_139
  · exact bin40_140
  · exact bin40_141
  · exact bin40_142
  · exact bin40_143
  · exact bin40_144
  · exact bin40_145
  · exact bin40_146
  · exact bin40_147
  · exact bin40_148
  · exact bin40_149
  · exact bin40_150
  · exact bin40_151
  · exact bin40_152
  · exact bin40_153
  · exact bin40_154
  · exact bin40_155
  · exact bin40_156
  · exact bin40_157
  · exact bin40_158
  · exact bin40_159
  · exact bin40_160
  · exact bin40_161
  · exact bin40_162
  · exact bin40_163
  · exact bin40_164
  · exact bin40_165
  · exact bin40_166
  · exact bin40_167
  · exact bin40_168
  · exact bin40_169
  · exact bin40_170
  · exact bin40_171
  · exact bin40_172
  · exact bin40_173
  · exact bin40_174
  · exact bin40_175
  · exact bin40_176
  · exact bin40_177
  · exact bin40_178
  · exact bin40_179
  · exact bin40_180
  · exact bin40_181
  · exact bin40_182
  · exact bin40_183
  · exact bin40_184
  · exact bin40_185
  · exact bin40_186
  · exact bin40_187
  · exact bin40_188
  · exact bin40_189
  · exact bin40_190
  · exact bin40_191
  · exact bin40_192
  · exact bin40_193
  · exact bin40_194
  · exact bin40_195
  · exact bin40_196
  · exact bin40_197
  · exact bin40_198
  · exact bin40_199
  · exact bin40_200
  · exact bin40_201
  · exact bin40_202
  · exact bin40_203
  · exact bin40_204
  · exact bin40_205
  · exact bin40_206
  · exact bin40_207
  · exact bin40_208
  · exact bin40_209
  · exact bin40_210
  · exact bin40_211
  · exact bin40_212
  · exact bin40_213
  · exact bin40_214
  · exact bin40_215
  · exact bin40_216
  · exact bin40_217
  · exact bin40_218
  · exact bin40_219
  · exact bin40_220
  · exact bin40_221
  · exact bin40_222
  · exact bin40_223
  · exact bin40_224
  · exact bin40_225
  · exact bin40_226
  · exact bin40_227
  · exact bin40_228
  · exact bin40_229
  · exact bin40_230
  · exact bin40_231
  · exact bin40_232
  · exact bin40_233
  · exact bin40_234
  · exact bin40_235
  · exact bin40_236
  · exact bin40_237
  · exact bin40_238
  · exact bin40_239
  · exact bin40_240
  · exact bin40_241
  · exact bin40_242
  · exact bin40_243
  · exact bin40_244
  · exact bin40_245
  · exact bin40_246
  · exact bin40_247
  · exact bin40_248
  · exact bin40_249
  · exact bin40_250
  · exact bin40_251
  · exact bin40_252
  · exact bin40_253
  · exact bin40_254
  · exact bin40_255
  · exact bin40_256
  · exact bin40_257
  · exact bin40_258
  · exact bin40_259
  · exact bin40_260
  · exact bin40_261
  · exact bin40_262

theorem bins30_ok : ∀ bin ∈ bins30, bin.all (batchOK m2L a0 a1 a2 cert 120 c30) = true := by
  intro bin hbin
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hbin
  have hlen : bins30.length = 13 := rfl
  have hj' : j < 13 := by rw [← hlen]; exact hj
  rw [← List.getD_eq_getElem bins30 [] hj]
  interval_cases j
  · exact bin30_0
  · exact bin30_1
  · exact bin30_2
  · exact bin30_3
  · exact bin30_4
  · exact bin30_5
  · exact bin30_6
  · exact bin30_7
  · exact bin30_8
  · exact bin30_9
  · exact bin30_10
  · exact bin30_11
  · exact bin30_12

open IntegralLattices IntegralLattices.RootLatticeD IntegralLattices.AmbientShortVectors in
/-- **The candidates are complete.** -/
theorem cand {a : Fin 3 → E 8 × E 8} {u : Fin 17 → E 8 × E 8}
    (h : IsConfig true (vec16 (fn16 m2L)) a u) (ha : ∀ i, a i = vec16 (fn16 (![a0, a1, a2] i)))
    (t : Fin 17) : ∃ L : List ℤ, L.length = 16 ∧ u t = vec16 (fn16 L) ∧
      ((e8e8Form (u t) (u t) = 40 ∧ L ∈ c40) ∨ (e8e8Form (u t) (u t) = 30 ∧ L ∈ c30)) :=
  cand_complete2 m2L ![a0, a1, a2] rfl (fun i => by fin_cases i <;> rfl) cert cert_ok c40 c30 splits40 splits30
    bins40 bins30
    cover40 bins40_ok cover30 bins30_ok h ha t

end SRG88O5O11.Census.Rep2_3
