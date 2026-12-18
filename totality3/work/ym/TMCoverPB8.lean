/-
  ym/TMCoverPB8 — T45, B1q: every t ∈ [2/1, 4/1] (β = 2t). 282 staged Taylor-model certificates (cert/cover_gen.py,
  cert/emit_staged.py, kernel-checked on Kamiak), contiguous over S t ∈ [LO, HI], S = 2^700, degree 20, base truncation Kk = 40, start padding S·ε = 3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624; valid for every truncation within the tail; final cone Cone(2⁻⁸) (TMCoverT8).
  Lean 4 core only, no axioms.
-/
import ym.TQE0
import ym.TQE1
import ym.TQE2
import ym.TQE3
import ym.TQE4
import ym.TQE5
import ym.TQE6
import ym.TQE7
import ym.TQE8
import ym.TQE9
import ym.TQE10
import ym.TQE11
import ym.TQE12
import ym.TQE13
import ym.TQE14
import ym.TQE15
import ym.TQE16
import ym.TQE17
import ym.TQE18
import ym.TQE19
import ym.TQE20
import ym.TQE21
import ym.TQE22
import ym.TQE23
import ym.TQE24
import ym.TQE25
import ym.TQE26
import ym.TQE27
import ym.TQE28
import ym.TQE29
import ym.TQE30
import ym.TQE31
import ym.TQE32
import ym.TQE33
import ym.TQE34
import ym.TQE35
import ym.TQE36
import ym.TQE37
import ym.TQE38
import ym.TQE39
import ym.TQE40
import ym.TQE41
import ym.TQE42
import ym.TQE43
import ym.TQE44
import ym.TQE45
import ym.TQE46
import ym.TQE47
import ym.TQE48
import ym.TQE49
import ym.TQE50
import ym.TQE51
import ym.TQE52
import ym.TQE53
import ym.TQE54
import ym.TQE55
import ym.TQE56
import ym.TQE57
import ym.TQE58
import ym.TQE59
import ym.TQE60
import ym.TQE61
import ym.TQE62
import ym.TQE63
import ym.TQE64
import ym.TQE65
import ym.TQE66
import ym.TQE67
import ym.TQE68
import ym.TQE69
import ym.TQE70
import ym.TQE71
import ym.TQE72
import ym.TQE73
import ym.TQE74
import ym.TQE75
import ym.TQE76
import ym.TQE77
import ym.TQE78
import ym.TQE79
import ym.TQE80
import ym.TQE81
import ym.TQE82
import ym.TQE83
import ym.TQE84
import ym.TQE85
import ym.TQE86
import ym.TQE87
import ym.TQE88
import ym.TQE89
import ym.TQE90
import ym.TQE91
import ym.TQE92
import ym.TQE93
import ym.TQE94
import ym.TQE95
import ym.TQE96
import ym.TQE97
import ym.TQE98
import ym.TQE99
import ym.TQE100
import ym.TQE101
import ym.TQE102
import ym.TQE103
import ym.TQE104
import ym.TQE105
import ym.TQE106
import ym.TQE107
import ym.TQE108
import ym.TQE109
import ym.TQE110
import ym.TQE111
import ym.TQE112
import ym.TQE113
import ym.TQE114
import ym.TQE115
import ym.TQE116
import ym.TQE117
import ym.TQE118
import ym.TQE119
import ym.TQE120
import ym.TQE121
import ym.TQE122
import ym.TQE123
import ym.TQE124
import ym.TQE125
import ym.TQE126
import ym.TQE127
import ym.TQE128
import ym.TQE129
import ym.TQE130
import ym.TQE131
import ym.TQE132
import ym.TQE133
import ym.TQE134
import ym.TQE135
import ym.TQE136
import ym.TQE137
import ym.TQE138
import ym.TQE139
import ym.TQE140
import ym.TQE141
import ym.TQE142
import ym.TQE143
import ym.TQE144
import ym.TQE145
import ym.TQE146
import ym.TQE147
import ym.TQE148
import ym.TQE149
import ym.TQE150
import ym.TQE151
import ym.TQE152
import ym.TQE153
import ym.TQE154
import ym.TQE155
import ym.TQE156
import ym.TQE157
import ym.TQE158
import ym.TQE159
import ym.TQE160
import ym.TQE161
import ym.TQE162
import ym.TQE163
import ym.TQE164
import ym.TQE165
import ym.TQE166
import ym.TQE167
import ym.TQE168
import ym.TQE169
import ym.TQE170
import ym.TQE171
import ym.TQE172
import ym.TQE173
import ym.TQE174
import ym.TQE175
import ym.TQE176
import ym.TQE177
import ym.TQE178
import ym.TQE179
import ym.TQE180
import ym.TQE181
import ym.TQE182
import ym.TQE183
import ym.TQE184
import ym.TQE185
import ym.TQE186
import ym.TQE187
import ym.TQE188
import ym.TQE189
import ym.TQE190
import ym.TQE191
import ym.TQE192
import ym.TQE193
import ym.TQE194
import ym.TQE195
import ym.TQE196
import ym.TQE197
import ym.TQE198
import ym.TQE199
import ym.TQE200
import ym.TQE201
import ym.TQE202
import ym.TQE203
import ym.TQE204
import ym.TQE205
import ym.TQE206
import ym.TQE207
import ym.TQE208
import ym.TQE209
import ym.TQE210
import ym.TQE211
import ym.TQE212
import ym.TQE213
import ym.TQE214
import ym.TQE215
import ym.TQE216
import ym.TQE217
import ym.TQE218
import ym.TQE219
import ym.TQE220
import ym.TQE221
import ym.TQE222
import ym.TQE223
import ym.TQE224
import ym.TQE225
import ym.TQE226
import ym.TQE227
import ym.TQE228
import ym.TQE229
import ym.TQE230
import ym.TQE231
import ym.TQE232
import ym.TQE233
import ym.TQE234
import ym.TQE235
import ym.TQE236
import ym.TQE237
import ym.TQE238
import ym.TQE239
import ym.TQE240
import ym.TQE241
import ym.TQE242
import ym.TQE243
import ym.TQE244
import ym.TQE245
import ym.TQE246
import ym.TQE247
import ym.TQE248
import ym.TQE249
import ym.TQE250
import ym.TQE251
import ym.TQE252
import ym.TQE253
import ym.TQE254
import ym.TQE255
import ym.TQE256
import ym.TQE257
import ym.TQE258
import ym.TQE259
import ym.TQE260
import ym.TQE261
import ym.TQE262
import ym.TQE263
import ym.TQE264
import ym.TQE265
import ym.TQE266
import ym.TQE267
import ym.TQE268
import ym.TQE269
import ym.TQE270
import ym.TQE271
import ym.TQE272
import ym.TQE273
import ym.TQE274
import ym.TQE275
import ym.TQE276
import ym.TQE277
import ym.TQE278
import ym.TQE279
import ym.TQE280
import ym.TQE281
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TMCoverPB8

open YMChain SU2Char TMCover TMCoverT TMCoverT8 MigdalCone LinkIntegral

def allMs : List Model := TQE0.ms ++ TQE1.ms ++ TQE2.ms ++ TQE3.ms ++ TQE4.ms ++ TQE5.ms ++ TQE6.ms ++ TQE7.ms ++ TQE8.ms ++ TQE9.ms ++ TQE10.ms ++ TQE11.ms ++ TQE12.ms ++ TQE13.ms ++ TQE14.ms ++ TQE15.ms ++ TQE16.ms ++ TQE17.ms ++ TQE18.ms ++ TQE19.ms ++ TQE20.ms ++ TQE21.ms ++ TQE22.ms ++ TQE23.ms ++ TQE24.ms ++ TQE25.ms ++ TQE26.ms ++ TQE27.ms ++ TQE28.ms ++ TQE29.ms ++ TQE30.ms ++ TQE31.ms ++ TQE32.ms ++ TQE33.ms ++ TQE34.ms ++ TQE35.ms ++ TQE36.ms ++ TQE37.ms ++ TQE38.ms ++ TQE39.ms ++ TQE40.ms ++ TQE41.ms ++ TQE42.ms ++ TQE43.ms ++ TQE44.ms ++ TQE45.ms ++ TQE46.ms ++ TQE47.ms ++ TQE48.ms ++ TQE49.ms ++ TQE50.ms ++ TQE51.ms ++ TQE52.ms ++ TQE53.ms ++ TQE54.ms ++ TQE55.ms ++ TQE56.ms ++ TQE57.ms ++ TQE58.ms ++ TQE59.ms ++ TQE60.ms ++ TQE61.ms ++ TQE62.ms ++ TQE63.ms ++ TQE64.ms ++ TQE65.ms ++ TQE66.ms ++ TQE67.ms ++ TQE68.ms ++ TQE69.ms ++ TQE70.ms ++ TQE71.ms ++ TQE72.ms ++ TQE73.ms ++ TQE74.ms ++ TQE75.ms ++ TQE76.ms ++ TQE77.ms ++ TQE78.ms ++ TQE79.ms ++ TQE80.ms ++ TQE81.ms ++ TQE82.ms ++ TQE83.ms ++ TQE84.ms ++ TQE85.ms ++ TQE86.ms ++ TQE87.ms ++ TQE88.ms ++ TQE89.ms ++ TQE90.ms ++ TQE91.ms ++ TQE92.ms ++ TQE93.ms ++ TQE94.ms ++ TQE95.ms ++ TQE96.ms ++ TQE97.ms ++ TQE98.ms ++ TQE99.ms ++ TQE100.ms ++ TQE101.ms ++ TQE102.ms ++ TQE103.ms ++ TQE104.ms ++ TQE105.ms ++ TQE106.ms ++ TQE107.ms ++ TQE108.ms ++ TQE109.ms ++ TQE110.ms ++ TQE111.ms ++ TQE112.ms ++ TQE113.ms ++ TQE114.ms ++ TQE115.ms ++ TQE116.ms ++ TQE117.ms ++ TQE118.ms ++ TQE119.ms ++ TQE120.ms ++ TQE121.ms ++ TQE122.ms ++ TQE123.ms ++ TQE124.ms ++ TQE125.ms ++ TQE126.ms ++ TQE127.ms ++ TQE128.ms ++ TQE129.ms ++ TQE130.ms ++ TQE131.ms ++ TQE132.ms ++ TQE133.ms ++ TQE134.ms ++ TQE135.ms ++ TQE136.ms ++ TQE137.ms ++ TQE138.ms ++ TQE139.ms ++ TQE140.ms ++ TQE141.ms ++ TQE142.ms ++ TQE143.ms ++ TQE144.ms ++ TQE145.ms ++ TQE146.ms ++ TQE147.ms ++ TQE148.ms ++ TQE149.ms ++ TQE150.ms ++ TQE151.ms ++ TQE152.ms ++ TQE153.ms ++ TQE154.ms ++ TQE155.ms ++ TQE156.ms ++ TQE157.ms ++ TQE158.ms ++ TQE159.ms ++ TQE160.ms ++ TQE161.ms ++ TQE162.ms ++ TQE163.ms ++ TQE164.ms ++ TQE165.ms ++ TQE166.ms ++ TQE167.ms ++ TQE168.ms ++ TQE169.ms ++ TQE170.ms ++ TQE171.ms ++ TQE172.ms ++ TQE173.ms ++ TQE174.ms ++ TQE175.ms ++ TQE176.ms ++ TQE177.ms ++ TQE178.ms ++ TQE179.ms ++ TQE180.ms ++ TQE181.ms ++ TQE182.ms ++ TQE183.ms ++ TQE184.ms ++ TQE185.ms ++ TQE186.ms ++ TQE187.ms ++ TQE188.ms ++ TQE189.ms ++ TQE190.ms ++ TQE191.ms ++ TQE192.ms ++ TQE193.ms ++ TQE194.ms ++ TQE195.ms ++ TQE196.ms ++ TQE197.ms ++ TQE198.ms ++ TQE199.ms ++ TQE200.ms ++ TQE201.ms ++ TQE202.ms ++ TQE203.ms ++ TQE204.ms ++ TQE205.ms ++ TQE206.ms ++ TQE207.ms ++ TQE208.ms ++ TQE209.ms ++ TQE210.ms ++ TQE211.ms ++ TQE212.ms ++ TQE213.ms ++ TQE214.ms ++ TQE215.ms ++ TQE216.ms ++ TQE217.ms ++ TQE218.ms ++ TQE219.ms ++ TQE220.ms ++ TQE221.ms ++ TQE222.ms ++ TQE223.ms ++ TQE224.ms ++ TQE225.ms ++ TQE226.ms ++ TQE227.ms ++ TQE228.ms ++ TQE229.ms ++ TQE230.ms ++ TQE231.ms ++ TQE232.ms ++ TQE233.ms ++ TQE234.ms ++ TQE235.ms ++ TQE236.ms ++ TQE237.ms ++ TQE238.ms ++ TQE239.ms ++ TQE240.ms ++ TQE241.ms ++ TQE242.ms ++ TQE243.ms ++ TQE244.ms ++ TQE245.ms ++ TQE246.ms ++ TQE247.ms ++ TQE248.ms ++ TQE249.ms ++ TQE250.ms ++ TQE251.ms ++ TQE252.ms ++ TQE253.ms ++ TQE254.ms ++ TQE255.ms ++ TQE256.ms ++ TQE257.ms ++ TQE258.ms ++ TQE259.ms ++ TQE260.ms ++ TQE261.ms ++ TQE262.ms ++ TQE263.ms ++ TQE264.ms ++ TQE265.ms ++ TQE266.ms ++ TQE267.ms ++ TQE268.ms ++ TQE269.ms ++ TQE270.ms ++ TQE271.ms ++ TQE272.ms ++ TQE273.ms ++ TQE274.ms ++ TQE275.ms ++ TQE276.ms ++ TQE277.ms ++ TQE278.ms ++ TQE279.ms ++ TQE280.ms ++ TQE281.ms

theorem all_ok : allCP8 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376 20 10 40 3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624 allMs = true := by
  show allCP8 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376 20 10 40 3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624 (TQE0.ms ++ TQE1.ms ++ TQE2.ms ++ TQE3.ms ++ TQE4.ms ++ TQE5.ms ++ TQE6.ms ++ TQE7.ms ++ TQE8.ms ++ TQE9.ms ++ TQE10.ms ++ TQE11.ms ++ TQE12.ms ++ TQE13.ms ++ TQE14.ms ++ TQE15.ms ++ TQE16.ms ++ TQE17.ms ++ TQE18.ms ++ TQE19.ms ++ TQE20.ms ++ TQE21.ms ++ TQE22.ms ++ TQE23.ms ++ TQE24.ms ++ TQE25.ms ++ TQE26.ms ++ TQE27.ms ++ TQE28.ms ++ TQE29.ms ++ TQE30.ms ++ TQE31.ms ++ TQE32.ms ++ TQE33.ms ++ TQE34.ms ++ TQE35.ms ++ TQE36.ms ++ TQE37.ms ++ TQE38.ms ++ TQE39.ms ++ TQE40.ms ++ TQE41.ms ++ TQE42.ms ++ TQE43.ms ++ TQE44.ms ++ TQE45.ms ++ TQE46.ms ++ TQE47.ms ++ TQE48.ms ++ TQE49.ms ++ TQE50.ms ++ TQE51.ms ++ TQE52.ms ++ TQE53.ms ++ TQE54.ms ++ TQE55.ms ++ TQE56.ms ++ TQE57.ms ++ TQE58.ms ++ TQE59.ms ++ TQE60.ms ++ TQE61.ms ++ TQE62.ms ++ TQE63.ms ++ TQE64.ms ++ TQE65.ms ++ TQE66.ms ++ TQE67.ms ++ TQE68.ms ++ TQE69.ms ++ TQE70.ms ++ TQE71.ms ++ TQE72.ms ++ TQE73.ms ++ TQE74.ms ++ TQE75.ms ++ TQE76.ms ++ TQE77.ms ++ TQE78.ms ++ TQE79.ms ++ TQE80.ms ++ TQE81.ms ++ TQE82.ms ++ TQE83.ms ++ TQE84.ms ++ TQE85.ms ++ TQE86.ms ++ TQE87.ms ++ TQE88.ms ++ TQE89.ms ++ TQE90.ms ++ TQE91.ms ++ TQE92.ms ++ TQE93.ms ++ TQE94.ms ++ TQE95.ms ++ TQE96.ms ++ TQE97.ms ++ TQE98.ms ++ TQE99.ms ++ TQE100.ms ++ TQE101.ms ++ TQE102.ms ++ TQE103.ms ++ TQE104.ms ++ TQE105.ms ++ TQE106.ms ++ TQE107.ms ++ TQE108.ms ++ TQE109.ms ++ TQE110.ms ++ TQE111.ms ++ TQE112.ms ++ TQE113.ms ++ TQE114.ms ++ TQE115.ms ++ TQE116.ms ++ TQE117.ms ++ TQE118.ms ++ TQE119.ms ++ TQE120.ms ++ TQE121.ms ++ TQE122.ms ++ TQE123.ms ++ TQE124.ms ++ TQE125.ms ++ TQE126.ms ++ TQE127.ms ++ TQE128.ms ++ TQE129.ms ++ TQE130.ms ++ TQE131.ms ++ TQE132.ms ++ TQE133.ms ++ TQE134.ms ++ TQE135.ms ++ TQE136.ms ++ TQE137.ms ++ TQE138.ms ++ TQE139.ms ++ TQE140.ms ++ TQE141.ms ++ TQE142.ms ++ TQE143.ms ++ TQE144.ms ++ TQE145.ms ++ TQE146.ms ++ TQE147.ms ++ TQE148.ms ++ TQE149.ms ++ TQE150.ms ++ TQE151.ms ++ TQE152.ms ++ TQE153.ms ++ TQE154.ms ++ TQE155.ms ++ TQE156.ms ++ TQE157.ms ++ TQE158.ms ++ TQE159.ms ++ TQE160.ms ++ TQE161.ms ++ TQE162.ms ++ TQE163.ms ++ TQE164.ms ++ TQE165.ms ++ TQE166.ms ++ TQE167.ms ++ TQE168.ms ++ TQE169.ms ++ TQE170.ms ++ TQE171.ms ++ TQE172.ms ++ TQE173.ms ++ TQE174.ms ++ TQE175.ms ++ TQE176.ms ++ TQE177.ms ++ TQE178.ms ++ TQE179.ms ++ TQE180.ms ++ TQE181.ms ++ TQE182.ms ++ TQE183.ms ++ TQE184.ms ++ TQE185.ms ++ TQE186.ms ++ TQE187.ms ++ TQE188.ms ++ TQE189.ms ++ TQE190.ms ++ TQE191.ms ++ TQE192.ms ++ TQE193.ms ++ TQE194.ms ++ TQE195.ms ++ TQE196.ms ++ TQE197.ms ++ TQE198.ms ++ TQE199.ms ++ TQE200.ms ++ TQE201.ms ++ TQE202.ms ++ TQE203.ms ++ TQE204.ms ++ TQE205.ms ++ TQE206.ms ++ TQE207.ms ++ TQE208.ms ++ TQE209.ms ++ TQE210.ms ++ TQE211.ms ++ TQE212.ms ++ TQE213.ms ++ TQE214.ms ++ TQE215.ms ++ TQE216.ms ++ TQE217.ms ++ TQE218.ms ++ TQE219.ms ++ TQE220.ms ++ TQE221.ms ++ TQE222.ms ++ TQE223.ms ++ TQE224.ms ++ TQE225.ms ++ TQE226.ms ++ TQE227.ms ++ TQE228.ms ++ TQE229.ms ++ TQE230.ms ++ TQE231.ms ++ TQE232.ms ++ TQE233.ms ++ TQE234.ms ++ TQE235.ms ++ TQE236.ms ++ TQE237.ms ++ TQE238.ms ++ TQE239.ms ++ TQE240.ms ++ TQE241.ms ++ TQE242.ms ++ TQE243.ms ++ TQE244.ms ++ TQE245.ms ++ TQE246.ms ++ TQE247.ms ++ TQE248.ms ++ TQE249.ms ++ TQE250.ms ++ TQE251.ms ++ TQE252.ms ++ TQE253.ms ++ TQE254.ms ++ TQE255.ms ++ TQE256.ms ++ TQE257.ms ++ TQE258.ms ++ TQE259.ms ++ TQE260.ms ++ TQE261.ms ++ TQE262.ms ++ TQE263.ms ++ TQE264.ms ++ TQE265.ms ++ TQE266.ms ++ TQE267.ms ++ TQE268.ms ++ TQE269.ms ++ TQE270.ms ++ TQE271.ms ++ TQE272.ms ++ TQE273.ms ++ TQE274.ms ++ TQE275.ms ++ TQE276.ms ++ TQE277.ms ++ TQE278.ms ++ TQE279.ms ++ TQE280.ms ++ TQE281.ms) = true
  simp only [allCP8_app, TQE0.ok, TQE1.ok, TQE2.ok, TQE3.ok, TQE4.ok, TQE5.ok, TQE6.ok, TQE7.ok, TQE8.ok, TQE9.ok, TQE10.ok, TQE11.ok, TQE12.ok, TQE13.ok, TQE14.ok, TQE15.ok, TQE16.ok, TQE17.ok, TQE18.ok, TQE19.ok, TQE20.ok, TQE21.ok, TQE22.ok, TQE23.ok, TQE24.ok, TQE25.ok, TQE26.ok, TQE27.ok, TQE28.ok, TQE29.ok, TQE30.ok, TQE31.ok, TQE32.ok, TQE33.ok, TQE34.ok, TQE35.ok, TQE36.ok, TQE37.ok, TQE38.ok, TQE39.ok, TQE40.ok, TQE41.ok, TQE42.ok, TQE43.ok, TQE44.ok, TQE45.ok, TQE46.ok, TQE47.ok, TQE48.ok, TQE49.ok, TQE50.ok, TQE51.ok, TQE52.ok, TQE53.ok, TQE54.ok, TQE55.ok, TQE56.ok, TQE57.ok, TQE58.ok, TQE59.ok, TQE60.ok, TQE61.ok, TQE62.ok, TQE63.ok, TQE64.ok, TQE65.ok, TQE66.ok, TQE67.ok, TQE68.ok, TQE69.ok, TQE70.ok, TQE71.ok, TQE72.ok, TQE73.ok, TQE74.ok, TQE75.ok, TQE76.ok, TQE77.ok, TQE78.ok, TQE79.ok, TQE80.ok, TQE81.ok, TQE82.ok, TQE83.ok, TQE84.ok, TQE85.ok, TQE86.ok, TQE87.ok, TQE88.ok, TQE89.ok, TQE90.ok, TQE91.ok, TQE92.ok, TQE93.ok, TQE94.ok, TQE95.ok, TQE96.ok, TQE97.ok, TQE98.ok, TQE99.ok, TQE100.ok, TQE101.ok, TQE102.ok, TQE103.ok, TQE104.ok, TQE105.ok, TQE106.ok, TQE107.ok, TQE108.ok, TQE109.ok, TQE110.ok, TQE111.ok, TQE112.ok, TQE113.ok, TQE114.ok, TQE115.ok, TQE116.ok, TQE117.ok, TQE118.ok, TQE119.ok, TQE120.ok, TQE121.ok, TQE122.ok, TQE123.ok, TQE124.ok, TQE125.ok, TQE126.ok, TQE127.ok, TQE128.ok, TQE129.ok, TQE130.ok, TQE131.ok, TQE132.ok, TQE133.ok, TQE134.ok, TQE135.ok, TQE136.ok, TQE137.ok, TQE138.ok, TQE139.ok, TQE140.ok, TQE141.ok, TQE142.ok, TQE143.ok, TQE144.ok, TQE145.ok, TQE146.ok, TQE147.ok, TQE148.ok, TQE149.ok, TQE150.ok, TQE151.ok, TQE152.ok, TQE153.ok, TQE154.ok, TQE155.ok, TQE156.ok, TQE157.ok, TQE158.ok, TQE159.ok, TQE160.ok, TQE161.ok, TQE162.ok, TQE163.ok, TQE164.ok, TQE165.ok, TQE166.ok, TQE167.ok, TQE168.ok, TQE169.ok, TQE170.ok, TQE171.ok, TQE172.ok, TQE173.ok, TQE174.ok, TQE175.ok, TQE176.ok, TQE177.ok, TQE178.ok, TQE179.ok, TQE180.ok, TQE181.ok, TQE182.ok, TQE183.ok, TQE184.ok, TQE185.ok, TQE186.ok, TQE187.ok, TQE188.ok, TQE189.ok, TQE190.ok, TQE191.ok, TQE192.ok, TQE193.ok, TQE194.ok, TQE195.ok, TQE196.ok, TQE197.ok, TQE198.ok, TQE199.ok, TQE200.ok, TQE201.ok, TQE202.ok, TQE203.ok, TQE204.ok, TQE205.ok, TQE206.ok, TQE207.ok, TQE208.ok, TQE209.ok, TQE210.ok, TQE211.ok, TQE212.ok, TQE213.ok, TQE214.ok, TQE215.ok, TQE216.ok, TQE217.ok, TQE218.ok, TQE219.ok, TQE220.ok, TQE221.ok, TQE222.ok, TQE223.ok, TQE224.ok, TQE225.ok, TQE226.ok, TQE227.ok, TQE228.ok, TQE229.ok, TQE230.ok, TQE231.ok, TQE232.ok, TQE233.ok, TQE234.ok, TQE235.ok, TQE236.ok, TQE237.ok, TQE238.ok, TQE239.ok, TQE240.ok, TQE241.ok, TQE242.ok, TQE243.ok, TQE244.ok, TQE245.ok, TQE246.ok, TQE247.ok, TQE248.ok, TQE249.ok, TQE250.ok, TQE251.ok, TQE252.ok, TQE253.ok, TQE254.ok, TQE255.ok, TQE256.ok, TQE257.ok, TQE258.ok, TQE259.ok, TQE260.ok, TQE261.ok, TQE262.ok, TQE263.ok, TQE264.ok, TQE265.ok, TQE266.ok, TQE267.ok, TQE268.ok, TQE269.ok, TQE270.ok, TQE271.ok, TQE272.ok, TQE273.ok, TQE274.ok, TQE275.ok, TQE276.ok, TQE277.ok, TQE278.ok, TQE279.ok, TQE280.ok, TQE281.ok]
  rfl

theorem all_contig : contig allMs = true := by decide +kernel

theorem first_eq : ∃ m ms, allMs = m :: ms ∧ m.1 = 10520271803096747014481979765760257331100679605646347718996561806137464308594161644227333072555176902453965937712356435426038864500367607726255629541303761699910447342256889196383327515768645434542586503471562752 + m.2.1 ∧ lastHi m ms = 21040543606193494028963959531520514662201359211292695437993123612274928617188323288454666145110353804907931875424712870852077729000735215452511259082607523399820894684513778392766655031537290869085173006943125504 := by
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide +kernel

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **The Migdal flow from the Wilson weight enters Cone(1/16) for every t ∈ [2/1, 4/1].** -/
theorem cover_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht1 : O.le (cN K 10520271803096747014481979765760257331100679605646347718996561806137464308594161644227333072555176902453965937712356435426038864500367607726255629541303761699910447342256889196383327515768645434542586503471562752) (K.mul (cN K 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376) t)) (ht2 : O.le (K.mul (cN K 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376) t) (cN K 21040543606193494028963959531520514662201359211292695437993123612274928617188323288454666145110353804907931875424712870852077729000735215452511259082607523399820894684513778392766655031537290869085173006943125504))
    (ε : R) (hε : K.mul (cN K 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376) ε = cN K 3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (40 + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (40 + 1)) ε)) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F 10 (WilsonCone.wl K O F t Kk2 11).tail (k + j)) := by
  obtain ⟨m, ms, e, e1, e2⟩ := first_eq
  have hc : allCP8 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376 20 10 40 3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624 (m :: ms) = true := by rw [← e]; exact all_ok
  have hg : contig (m :: ms) = true := by rw [← e]; exact all_contig
  apply cover_listT8 K O F h1 h10 h hh h0 5260135901548373507240989882880128665550339802823173859498280903068732154297080822113666536277588451226982968856178217713019432250183803863127814770651880849955223671128444598191663757884322717271293251735781376 20 10 40 3685510180489786476798393145496356338786055879312930105836138965083617346086082863365358130056307390177215209990980317284932211552660930305235775636164742230126362624 (by decide) t ε hε Kk2 hlo hup ms m hc hg
  · rw [e1, cN_add]
    have := O.add_le_add _ _ _ _ ht1 (O.le_refl (cN K m.2.1))
    exact this
  · rw [e2]; exact ht2

end TMCoverPB8

#print axioms TMCoverPB8.cover_mid
