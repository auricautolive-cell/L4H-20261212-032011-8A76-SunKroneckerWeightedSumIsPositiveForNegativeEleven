import SunSparse11Group5
import SunData11
import SunSupported

namespace SunSum

theorem step11_197 :
    table11 17003 = groupedStep chi11 11 table11 17003 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 17003 130
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17003 130) 128 = (59 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17003 130) (i + 128)) 2 = (11 : ℤ) := by
    decide +kernel
  have sum130 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17003 130) 130 = (70 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 17003 130) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 17003 130) (i + 128)) 2 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 17003 130) 128 2
      _ = _ := by rw [part0, part128]; decide
  rw [sum130]
  decide +kernel

theorem step11_199 :
    table11 16832 = groupedStep chi11 11 table11 16832 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16832 129
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16832 129) 128 = (58 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 16832 129) (i + 128)) 1 = (0 : ℤ) := by
    decide +kernel
  have sum129 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16832 129) 129 = (58 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16832 129) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 16832 129) (i + 128)) 1 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 16832 129) 128 1
      _ = _ := by rw [part0, part128]; decide
  rw [sum129]
  decide +kernel

theorem step11_200 :
    table11 16748 = groupedStep chi11 11 table11 16748 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16748 129
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16748 129) 128 = (39 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 16748 129) (i + 128)) 1 = (9 : ℤ) := by
    decide +kernel
  have sum129 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16748 129) 129 = (48 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16748 129) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 16748 129) (i + 128)) 1 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 16748 129) 128 1
      _ = _ := by rw [part0, part128]; decide
  rw [sum129]
  decide +kernel

theorem step11_201 :
    table11 16665 = groupedStep chi11 11 table11 16665 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16665 129
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16665 129) 128 = (47 : ℤ) := by
    decide +kernel
  have part128 : rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 16665 129) (i + 128)) 1 = (9 : ℤ) := by
    decide +kernel
  have sum129 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16665 129) 129 = (56 : ℤ) := by
    calc
      _ = rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16665 129) 128 +
          rangeTotal (fun i => (contributionSparse chi11 charPrefix11 11 table11 16665 129) (i + 128)) 1 :=
        rangeTotal_add (contributionSparse chi11 charPrefix11 11 table11 16665 129) 128 1
      _ = _ := by rw [part0, part128]; decide
  rw [sum129]
  decide +kernel

theorem step11_202 :
    table11 16582 = groupedStep chi11 11 table11 16582 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16582 128
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16582 128) 128 = (45 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_203 :
    table11 16500 = groupedStep chi11 11 table11 16500 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16500 128
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16500 128) 128 = (46 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_204 :
    table11 16419 = groupedStep chi11 11 table11 16419 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16419 128
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16419 128) 128 = (55 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_205 :
    table11 16339 = groupedStep chi11 11 table11 16339 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16339 127
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16339 127) 127 = (50 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_206 :
    table11 16260 = groupedStep chi11 11 table11 16260 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16260 127
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16260 127) 127 = (64 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_207 :
    table11 16181 = groupedStep chi11 11 table11 16181 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16181 127
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16181 127) 127 = (62 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_208 :
    table11 16104 = groupedStep chi11 11 table11 16104 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 16104 126
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 16104 126) 126 = (62 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_210 :
    table11 15950 = groupedStep chi11 11 table11 15950 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15950 126
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15950 126) 126 = (58 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_211 :
    table11 15875 = groupedStep chi11 11 table11 15875 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15875 125
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15875 125) 125 = (54 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_212 :
    table11 15800 = groupedStep chi11 11 table11 15800 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15800 125
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15800 125) 125 = (48 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_213 :
    table11 15726 = groupedStep chi11 11 table11 15726 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15726 125
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15726 125) 125 = (63 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_214 :
    table11 15652 = groupedStep chi11 11 table11 15652 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15652 125
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15652 125) 125 = (68 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_215 :
    table11 15579 = groupedStep chi11 11 table11 15579 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15579 124
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15579 124) 124 = (67 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_216 :
    table11 15507 = groupedStep chi11 11 table11 15507 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15507 124
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15507 124) 124 = (76 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_217 :
    table11 15436 = groupedStep chi11 11 table11 15436 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15436 124
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15436 124) 124 = (63 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_218 :
    table11 15365 = groupedStep chi11 11 table11 15365 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15365 123
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15365 123) 123 = (61 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_219 :
    table11 15295 = groupedStep chi11 11 table11 15295 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15295 123
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15295 123) 123 = (53 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_221 :
    table11 15156 = groupedStep chi11 11 table11 15156 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15156 123
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15156 123) 123 = (57 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_222 :
    table11 15088 = groupedStep chi11 11 table11 15088 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15088 122
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15088 122) 122 = (51 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_223 :
    table11 15020 = groupedStep chi11 11 table11 15020 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 15020 122
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 15020 122) 122 = (53 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_224 :
    table11 14953 = groupedStep chi11 11 table11 14953 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14953 122
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14953 122) 122 = (60 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_225 :
    table11 14887 = groupedStep chi11 11 table11 14887 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14887 122
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14887 122) 122 = (56 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_226 :
    table11 14821 = groupedStep chi11 11 table11 14821 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14821 121
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14821 121) 121 = (58 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_227 :
    table11 14756 = groupedStep chi11 11 table11 14756 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14756 121
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14756 121) 121 = (49 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_228 :
    table11 14691 = groupedStep chi11 11 table11 14691 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14691 121
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14691 121) 121 = (44 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_229 :
    table11 14627 = groupedStep chi11 11 table11 14627 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14627 120
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14627 120) 120 = (42 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_230 :
    table11 14563 = groupedStep chi11 11 table11 14563 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14563 120
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14563 120) 120 = (46 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_232 :
    table11 14438 = groupedStep chi11 11 table11 14438 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14438 120
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14438 120) 120 = (38 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_233 :
    table11 14376 = groupedStep chi11 11 table11 14376 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14376 119
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14376 119) 119 = (38 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_234 :
    table11 14314 = groupedStep chi11 11 table11 14314 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14314 119
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14314 119) 119 = (35 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_235 :
    table11 14253 = groupedStep chi11 11 table11 14253 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14253 119
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14253 119) 119 = (42 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_236 :
    table11 14193 = groupedStep chi11 11 table11 14193 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14193 119
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14193 119) 119 = (43 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_237 :
    table11 14133 = groupedStep chi11 11 table11 14133 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14133 118
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14133 118) 118 = (41 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_238 :
    table11 14074 = groupedStep chi11 11 table11 14074 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14074 118
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14074 118) 118 = (39 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_239 :
    table11 14015 = groupedStep chi11 11 table11 14015 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 14015 118
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 14015 118) 118 = (25 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_240 :
    table11 13956 = groupedStep chi11 11 table11 13956 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13956 118
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13956 118) 118 = (24 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_241 :
    table11 13899 = groupedStep chi11 11 table11 13899 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13899 117
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13899 117) 117 = (28 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_243 :
    table11 13784 = groupedStep chi11 11 table11 13784 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13784 117
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13784 117) 117 = (19 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_244 :
    table11 13728 = groupedStep chi11 11 table11 13728 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13728 117
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13728 117) 117 = (14 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows11B197 (i : ℕ) (hlo : 197 ≤ i) (hhi : i ≤ 244)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_197
  · exact (hs (by decide +kernel)).elim
  · exact step11_199
  · exact step11_200
  · exact step11_201
  · exact step11_202
  · exact step11_203
  · exact step11_204
  · exact step11_205
  · exact step11_206
  · exact step11_207
  · exact step11_208
  · exact (hs (by decide +kernel)).elim
  · exact step11_210
  · exact step11_211
  · exact step11_212
  · exact step11_213
  · exact step11_214
  · exact step11_215
  · exact step11_216
  · exact step11_217
  · exact step11_218
  · exact step11_219
  · exact (hs (by decide +kernel)).elim
  · exact step11_221
  · exact step11_222
  · exact step11_223
  · exact step11_224
  · exact step11_225
  · exact step11_226
  · exact step11_227
  · exact step11_228
  · exact step11_229
  · exact step11_230
  · exact (hs (by decide +kernel)).elim
  · exact step11_232
  · exact step11_233
  · exact step11_234
  · exact step11_235
  · exact step11_236
  · exact step11_237
  · exact step11_238
  · exact step11_239
  · exact step11_240
  · exact step11_241
  · exact (hs (by decide +kernel)).elim
  · exact step11_243
  · exact step11_244


theorem step11_245 :
    table11 13672 = groupedStep chi11 11 table11 13672 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13672 116
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13672 116) 116 = (16 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_246 :
    table11 13616 = groupedStep chi11 11 table11 13616 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13616 116
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13616 116) 116 = (19 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_247 :
    table11 13561 = groupedStep chi11 11 table11 13561 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13561 116
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13561 116) 116 = (29 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_248 :
    table11 13506 = groupedStep chi11 11 table11 13506 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13506 116
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13506 116) 116 = (35 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_249 :
    table11 13452 = groupedStep chi11 11 table11 13452 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13452 115
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13452 115) 115 = (40 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_250 :
    table11 13398 = groupedStep chi11 11 table11 13398 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13398 115
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13398 115) 115 = (42 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_251 :
    table11 13345 = groupedStep chi11 11 table11 13345 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13345 115
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13345 115) 115 = (46 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_252 :
    table11 13292 = groupedStep chi11 11 table11 13292 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13292 115
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13292 115) 115 = (30 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_254 :
    table11 13187 = groupedStep chi11 11 table11 13187 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13187 114
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13187 114) 114 = (31 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_255 :
    table11 13135 = groupedStep chi11 11 table11 13135 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13135 114
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13135 114) 114 = (31 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_256 :
    table11 13084 = groupedStep chi11 11 table11 13084 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13084 114
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13084 114) 114 = (39 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_257 :
    table11 13033 = groupedStep chi11 11 table11 13033 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 13033 114
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 13033 114) 114 = (27 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_258 :
    table11 12983 = groupedStep chi11 11 table11 12983 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12983 113
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12983 113) 113 = (31 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_259 :
    table11 12933 = groupedStep chi11 11 table11 12933 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12933 113
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12933 113) 113 = (44 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_260 :
    table11 12883 = groupedStep chi11 11 table11 12883 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12883 113
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12883 113) 113 = (54 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_261 :
    table11 12833 = groupedStep chi11 11 table11 12833 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12833 113
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12833 113) 113 = (49 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_262 :
    table11 12785 = groupedStep chi11 11 table11 12785 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12785 113
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12785 113) 113 = (41 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_263 :
    table11 12736 = groupedStep chi11 11 table11 12736 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12736 112
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12736 112) 112 = (49 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_265 :
    table11 12640 = groupedStep chi11 11 table11 12640 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12640 112
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12640 112) 112 = (53 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_266 :
    table11 12592 = groupedStep chi11 11 table11 12592 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12592 112
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12592 112) 112 = (50 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_267 :
    table11 12545 = groupedStep chi11 11 table11 12545 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12545 112
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12545 112) 112 = (45 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_268 :
    table11 12498 = groupedStep chi11 11 table11 12498 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12498 111
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12498 111) 111 = (52 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_269 :
    table11 12452 = groupedStep chi11 11 table11 12452 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12452 111
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12452 111) 111 = (52 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_270 :
    table11 12406 = groupedStep chi11 11 table11 12406 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12406 111
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12406 111) 111 = (49 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_271 :
    table11 12360 = groupedStep chi11 11 table11 12360 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12360 111
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12360 111) 111 = (53 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_272 :
    table11 12314 = groupedStep chi11 11 table11 12314 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12314 110
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12314 110) 110 = (55 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_273 :
    table11 12269 = groupedStep chi11 11 table11 12269 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12269 110
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12269 110) 110 = (68 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_274 :
    table11 12225 = groupedStep chi11 11 table11 12225 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12225 110
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12225 110) 110 = (68 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_276 :
    table11 12136 = groupedStep chi11 11 table11 12136 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12136 110
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12136 110) 110 = (69 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_277 :
    table11 12092 = groupedStep chi11 11 table11 12092 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12092 109
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12092 109) 109 = (55 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_278 :
    table11 12049 = groupedStep chi11 11 table11 12049 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12049 109
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12049 109) 109 = (58 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_279 :
    table11 12005 = groupedStep chi11 11 table11 12005 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 12005 109
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 12005 109) 109 = (66 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_280 :
    table11 11963 = groupedStep chi11 11 table11 11963 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11963 109
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11963 109) 109 = (74 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_281 :
    table11 11920 = groupedStep chi11 11 table11 11920 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11920 109
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11920 109) 109 = (67 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_282 :
    table11 11878 = groupedStep chi11 11 table11 11878 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11878 108
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11878 108) 108 = (69 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_283 :
    table11 11836 = groupedStep chi11 11 table11 11836 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11836 108
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11836 108) 108 = (74 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_284 :
    table11 11794 = groupedStep chi11 11 table11 11794 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11794 108
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11794 108) 108 = (64 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_285 :
    table11 11753 = groupedStep chi11 11 table11 11753 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11753 108
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11753 108) 108 = (65 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_287 :
    table11 11671 = groupedStep chi11 11 table11 11671 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11671 108
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11671 108) 108 = (64 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_288 :
    table11 11630 = groupedStep chi11 11 table11 11630 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11630 107
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11630 107) 107 = (49 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_289 :
    table11 11590 = groupedStep chi11 11 table11 11590 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11590 107
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11590 107) 107 = (59 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_290 :
    table11 11550 = groupedStep chi11 11 table11 11550 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11550 107
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11550 107) 107 = (64 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_291 :
    table11 11510 = groupedStep chi11 11 table11 11510 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11510 107
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11510 107) 107 = (62 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_292 :
    table11 11471 = groupedStep chi11 11 table11 11471 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11471 107
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11471 107) 107 = (57 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows11B245 (i : ℕ) (hlo : 245 ≤ i) (hhi : i ≤ 292)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_245
  · exact step11_246
  · exact step11_247
  · exact step11_248
  · exact step11_249
  · exact step11_250
  · exact step11_251
  · exact step11_252
  · exact (hs (by decide +kernel)).elim
  · exact step11_254
  · exact step11_255
  · exact step11_256
  · exact step11_257
  · exact step11_258
  · exact step11_259
  · exact step11_260
  · exact step11_261
  · exact step11_262
  · exact step11_263
  · exact (hs (by decide +kernel)).elim
  · exact step11_265
  · exact step11_266
  · exact step11_267
  · exact step11_268
  · exact step11_269
  · exact step11_270
  · exact step11_271
  · exact step11_272
  · exact step11_273
  · exact step11_274
  · exact (hs (by decide +kernel)).elim
  · exact step11_276
  · exact step11_277
  · exact step11_278
  · exact step11_279
  · exact step11_280
  · exact step11_281
  · exact step11_282
  · exact step11_283
  · exact step11_284
  · exact step11_285
  · exact (hs (by decide +kernel)).elim
  · exact step11_287
  · exact step11_288
  · exact step11_289
  · exact step11_290
  · exact step11_291
  · exact step11_292


theorem step11_293 :
    table11 11432 = groupedStep chi11 11 table11 11432 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11432 106
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11432 106) 106 = (61 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_294 :
    table11 11393 = groupedStep chi11 11 table11 11393 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11393 106
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11393 106) 106 = (56 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_295 :
    table11 11354 = groupedStep chi11 11 table11 11354 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11354 106
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11354 106) 106 = (58 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_296 :
    table11 11316 = groupedStep chi11 11 table11 11316 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11316 106
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11316 106) 106 = (60 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_298 :
    table11 11240 = groupedStep chi11 11 table11 11240 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11240 106
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11240 106) 106 = (75 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_299 :
    table11 11202 = groupedStep chi11 11 table11 11202 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11202 105
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11202 105) 105 = (76 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_300 :
    table11 11165 = groupedStep chi11 11 table11 11165 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11165 105
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11165 105) 105 = (80 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_301 :
    table11 11128 = groupedStep chi11 11 table11 11128 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11128 105
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11128 105) 105 = (81 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_302 :
    table11 11091 = groupedStep chi11 11 table11 11091 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11091 105
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11091 105) 105 = (81 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_303 :
    table11 11055 = groupedStep chi11 11 table11 11055 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11055 105
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11055 105) 105 = (80 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_304 :
    table11 11018 = groupedStep chi11 11 table11 11018 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 11018 104
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 11018 104) 104 = (85 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_305 :
    table11 10982 = groupedStep chi11 11 table11 10982 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10982 104
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10982 104) 104 = (94 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_306 :
    table11 10946 = groupedStep chi11 11 table11 10946 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10946 104
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10946 104) 104 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_307 :
    table11 10910 = groupedStep chi11 11 table11 10910 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10910 104
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10910 104) 104 = (101 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_309 :
    table11 10840 = groupedStep chi11 11 table11 10840 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10840 104
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10840 104) 104 = (97 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_310 :
    table11 10805 = groupedStep chi11 11 table11 10805 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10805 103
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10805 103) 103 = (93 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_311 :
    table11 10770 = groupedStep chi11 11 table11 10770 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10770 103
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10770 103) 103 = (99 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_312 :
    table11 10736 = groupedStep chi11 11 table11 10736 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10736 103
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10736 103) 103 = (104 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_313 :
    table11 10701 = groupedStep chi11 11 table11 10701 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10701 103
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10701 103) 103 = (107 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_314 :
    table11 10667 = groupedStep chi11 11 table11 10667 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10667 103
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10667 103) 103 = (100 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_315 :
    table11 10633 = groupedStep chi11 11 table11 10633 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10633 103
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10633 103) 103 = (107 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_316 :
    table11 10600 = groupedStep chi11 11 table11 10600 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10600 102
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10600 102) 102 = (109 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_317 :
    table11 10566 = groupedStep chi11 11 table11 10566 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10566 102
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10566 102) 102 = (122 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_318 :
    table11 10533 = groupedStep chi11 11 table11 10533 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10533 102
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10533 102) 102 = (116 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_320 :
    table11 10467 = groupedStep chi11 11 table11 10467 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10467 102
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10467 102) 102 = (110 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_321 :
    table11 10435 = groupedStep chi11 11 table11 10435 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10435 102
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10435 102) 102 = (107 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_322 :
    table11 10402 = groupedStep chi11 11 table11 10402 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10402 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10402 101) 101 = (109 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_323 :
    table11 10370 = groupedStep chi11 11 table11 10370 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10370 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10370 101) 101 = (112 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_324 :
    table11 10338 = groupedStep chi11 11 table11 10338 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10338 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10338 101) 101 = (113 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_325 :
    table11 10306 = groupedStep chi11 11 table11 10306 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10306 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10306 101) 101 = (110 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_326 :
    table11 10275 = groupedStep chi11 11 table11 10275 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10275 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10275 101) 101 = (107 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_327 :
    table11 10243 = groupedStep chi11 11 table11 10243 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10243 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10243 101) 101 = (108 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_328 :
    table11 10212 = groupedStep chi11 11 table11 10212 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10212 101
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10212 101) 101 = (116 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_329 :
    table11 10181 = groupedStep chi11 11 table11 10181 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10181 100
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10181 100) 100 = (108 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_331 :
    table11 10119 = groupedStep chi11 11 table11 10119 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10119 100
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10119 100) 100 = (92 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_332 :
    table11 10089 = groupedStep chi11 11 table11 10089 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10089 100
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10089 100) 100 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_333 :
    table11 10059 = groupedStep chi11 11 table11 10059 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10059 100
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10059 100) 100 = (93 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_334 :
    table11 10028 = groupedStep chi11 11 table11 10028 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 10028 100
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 10028 100) 100 = (89 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_335 :
    table11 9999 = groupedStep chi11 11 table11 9999 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9999 99
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9999 99) 99 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_336 :
    table11 9969 = groupedStep chi11 11 table11 9969 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9969 99
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9969 99) 99 = (91 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_337 :
    table11 9939 = groupedStep chi11 11 table11 9939 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9939 99
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9939 99) 99 = (92 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_338 :
    table11 9910 = groupedStep chi11 11 table11 9910 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9910 99
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9910 99) 99 = (94 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_339 :
    table11 9881 = groupedStep chi11 11 table11 9881 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9881 99
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9881 99) 99 = (97 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_340 :
    table11 9851 = groupedStep chi11 11 table11 9851 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9851 99
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9851 99) 99 = (112 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows11B293 (i : ℕ) (hlo : 293 ≤ i) (hhi : i ≤ 340)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact step11_293
  · exact step11_294
  · exact step11_295
  · exact step11_296
  · exact (hs (by decide +kernel)).elim
  · exact step11_298
  · exact step11_299
  · exact step11_300
  · exact step11_301
  · exact step11_302
  · exact step11_303
  · exact step11_304
  · exact step11_305
  · exact step11_306
  · exact step11_307
  · exact (hs (by decide +kernel)).elim
  · exact step11_309
  · exact step11_310
  · exact step11_311
  · exact step11_312
  · exact step11_313
  · exact step11_314
  · exact step11_315
  · exact step11_316
  · exact step11_317
  · exact step11_318
  · exact (hs (by decide +kernel)).elim
  · exact step11_320
  · exact step11_321
  · exact step11_322
  · exact step11_323
  · exact step11_324
  · exact step11_325
  · exact step11_326
  · exact step11_327
  · exact step11_328
  · exact step11_329
  · exact (hs (by decide +kernel)).elim
  · exact step11_331
  · exact step11_332
  · exact step11_333
  · exact step11_334
  · exact step11_335
  · exact step11_336
  · exact step11_337
  · exact step11_338
  · exact step11_339
  · exact step11_340


theorem step11_342 :
    table11 9794 = groupedStep chi11 11 table11 9794 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9794 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9794 98) 98 = (108 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_343 :
    table11 9765 = groupedStep chi11 11 table11 9765 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9765 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9765 98) 98 = (106 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_344 :
    table11 9737 = groupedStep chi11 11 table11 9737 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9737 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9737 98) 98 = (106 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_345 :
    table11 9709 = groupedStep chi11 11 table11 9709 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9709 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9709 98) 98 = (97 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_346 :
    table11 9681 = groupedStep chi11 11 table11 9681 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9681 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9681 98) 98 = (101 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_347 :
    table11 9653 = groupedStep chi11 11 table11 9653 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9653 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9653 98) 98 = (100 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_348 :
    table11 9625 = groupedStep chi11 11 table11 9625 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9625 98
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9625 98) 98 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_349 :
    table11 9597 = groupedStep chi11 11 table11 9597 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9597 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9597 97) 97 = (89 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_350 :
    table11 9570 = groupedStep chi11 11 table11 9570 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9570 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9570 97) 97 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_351 :
    table11 9543 = groupedStep chi11 11 table11 9543 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9543 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9543 97) 97 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_353 :
    table11 9489 = groupedStep chi11 11 table11 9489 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9489 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9489 97) 97 = (87 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_354 :
    table11 9462 = groupedStep chi11 11 table11 9462 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9462 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9462 97) 97 = (84 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_355 :
    table11 9435 = groupedStep chi11 11 table11 9435 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9435 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9435 97) 97 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_356 :
    table11 9409 = groupedStep chi11 11 table11 9409 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9409 97
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9409 97) 97 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_357 :
    table11 9382 = groupedStep chi11 11 table11 9382 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9382 96
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9382 96) 96 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_358 :
    table11 9356 = groupedStep chi11 11 table11 9356 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9356 96
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9356 96) 96 = (98 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_359 :
    table11 9330 = groupedStep chi11 11 table11 9330 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9330 96
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9330 96) 96 = (100 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_360 :
    table11 9304 = groupedStep chi11 11 table11 9304 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9304 96
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9304 96) 96 = (107 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_361 :
    table11 9278 = groupedStep chi11 11 table11 9278 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9278 96
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9278 96) 96 = (101 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_362 :
    table11 9253 = groupedStep chi11 11 table11 9253 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9253 96
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9253 96) 96 = (100 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_364 :
    table11 9202 = groupedStep chi11 11 table11 9202 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9202 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9202 95) 95 = (100 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_365 :
    table11 9177 = groupedStep chi11 11 table11 9177 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9177 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9177 95) 95 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_366 :
    table11 9152 = groupedStep chi11 11 table11 9152 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9152 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9152 95) 95 = (92 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_367 :
    table11 9127 = groupedStep chi11 11 table11 9127 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9127 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9127 95) 95 = (96 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_368 :
    table11 9102 = groupedStep chi11 11 table11 9102 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9102 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9102 95) 95 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_369 :
    table11 9077 = groupedStep chi11 11 table11 9077 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9077 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9077 95) 95 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_370 :
    table11 9053 = groupedStep chi11 11 table11 9053 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9053 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9053 95) 95 = (86 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_371 :
    table11 9028 = groupedStep chi11 11 table11 9028 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9028 95
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9028 95) 95 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_372 :
    table11 9004 = groupedStep chi11 11 table11 9004 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 9004 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 9004 94) 94 = (90 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_373 :
    table11 8980 = groupedStep chi11 11 table11 8980 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8980 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8980 94) 94 = (92 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_375 :
    table11 8932 = groupedStep chi11 11 table11 8932 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8932 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8932 94) 94 = (92 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_376 :
    table11 8908 = groupedStep chi11 11 table11 8908 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8908 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8908 94) 94 = (89 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_377 :
    table11 8885 = groupedStep chi11 11 table11 8885 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8885 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8885 94) 94 = (84 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_378 :
    table11 8861 = groupedStep chi11 11 table11 8861 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8861 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8861 94) 94 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_379 :
    table11 8838 = groupedStep chi11 11 table11 8838 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8838 94
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8838 94) 94 = (89 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_380 :
    table11 8814 = groupedStep chi11 11 table11 8814 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8814 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8814 93) 93 = (93 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_381 :
    table11 8791 = groupedStep chi11 11 table11 8791 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8791 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8791 93) 93 = (94 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_382 :
    table11 8768 = groupedStep chi11 11 table11 8768 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8768 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8768 93) 93 = (95 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_383 :
    table11 8745 = groupedStep chi11 11 table11 8745 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8745 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8745 93) 93 = (88 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_384 :
    table11 8723 = groupedStep chi11 11 table11 8723 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8723 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8723 93) 93 = (80 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_386 :
    table11 8677 = groupedStep chi11 11 table11 8677 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8677 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8677 93) 93 = (81 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_387 :
    table11 8655 = groupedStep chi11 11 table11 8655 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8655 93
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8655 93) 93 = (81 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem step11_388 :
    table11 8633 = groupedStep chi11 11 table11 8633 := by
  apply groupedStep_eq_of_sparse chi11 charPrefix11 table11 8633 92
    (by decide) charPrefix11_eq (by decide +kernel)
  have part0 : rangeTotal (contributionSparse chi11 charPrefix11 11 table11 8633 92) 92 = (77 : ℤ) := by
    decide +kernel
  rw [part0]
  decide +kernel

theorem rows11B341 (i : ℕ) (hlo : 341 ≤ i) (hhi : i ≤ 388)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  interval_cases i
  · exact (hs (by decide +kernel)).elim
  · exact step11_342
  · exact step11_343
  · exact step11_344
  · exact step11_345
  · exact step11_346
  · exact step11_347
  · exact step11_348
  · exact step11_349
  · exact step11_350
  · exact step11_351
  · exact (hs (by decide +kernel)).elim
  · exact step11_353
  · exact step11_354
  · exact step11_355
  · exact step11_356
  · exact step11_357
  · exact step11_358
  · exact step11_359
  · exact step11_360
  · exact step11_361
  · exact step11_362
  · exact (hs (by decide +kernel)).elim
  · exact step11_364
  · exact step11_365
  · exact step11_366
  · exact step11_367
  · exact step11_368
  · exact step11_369
  · exact step11_370
  · exact step11_371
  · exact step11_372
  · exact step11_373
  · exact (hs (by decide +kernel)).elim
  · exact step11_375
  · exact step11_376
  · exact step11_377
  · exact step11_378
  · exact step11_379
  · exact step11_380
  · exact step11_381
  · exact step11_382
  · exact step11_383
  · exact step11_384
  · exact (hs (by decide +kernel)).elim
  · exact step11_386
  · exact step11_387
  · exact step11_388

theorem prefixRows11Through388 (i : ℕ) (hi : 0 < i) (hend : i ≤ 388)
    (hs : chi11 i ≠ 0) :
    table11 (3349673 / i) = groupedStep chi11 11 table11 (3349673 / i) := by
  by_cases hprev : i ≤ 196
  · exact prefixRows11Through196 i hi hprev hs
  by_cases h244 : i ≤ 244
  · exact rows11B197 i (by omega) h244 hs
  by_cases h292 : i ≤ 292
  · exact rows11B245 i (by omega) h292 hs
  by_cases h340 : i ≤ 340
  · exact rows11B293 i (by omega) h340 hs
  exact rows11B341 i (by omega) hend hs

end SunSum
