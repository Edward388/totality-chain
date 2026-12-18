/-
  ym/TMCoverPB — T45, B1q: every t ∈ [2/1, 4/1] (β = 2t). 265 staged Taylor-model certificates (cert/cover_gen.py,
  cert/emit_staged.py, kernel-checked on Kamiak), contiguous over S t ∈ [LO, HI], S = 2^500, degree 20, base truncation Kk = 40, start padding S·ε = 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624; valid for every truncation within the tail.
  Lean 4 core only, no axioms.
-/
import ym.TMQ0
import ym.TMQ1
import ym.TMQ2
import ym.TMQ3
import ym.TMQ4
import ym.TMQ5
import ym.TMQ6
import ym.TMQ7
import ym.TMQ8
import ym.TMQ9
import ym.TMQ10
import ym.TMQ11
import ym.TMQ12
import ym.TMQ13
import ym.TMQ14
import ym.TMQ15
import ym.TMQ16
import ym.TMQ17
import ym.TMQ18
import ym.TMQ19
import ym.TMQ20
import ym.TMQ21
import ym.TMQ22
import ym.TMQ23
import ym.TMQ24
import ym.TMQ25
import ym.TMQ26
import ym.TMQ27
import ym.TMQ28
import ym.TMQ29
import ym.TMQ30
import ym.TMQ31
import ym.TMQ32
import ym.TMQ33
import ym.TMQ34
import ym.TMQ35
import ym.TMQ36
import ym.TMQ37
import ym.TMQ38
import ym.TMQ39
import ym.TMQ40
import ym.TMQ41
import ym.TMQ42
import ym.TMQ43
import ym.TMQ44
import ym.TMQ45
import ym.TMQ46
import ym.TMQ47
import ym.TMQ48
import ym.TMQ49
import ym.TMQ50
import ym.TMQ51
import ym.TMQ52
import ym.TMQ53
import ym.TMQ54
import ym.TMQ55
import ym.TMQ56
import ym.TMQ57
import ym.TMQ58
import ym.TMQ59
import ym.TMQ60
import ym.TMQ61
import ym.TMQ62
import ym.TMQ63
import ym.TMQ64
import ym.TMQ65
import ym.TMQ66
import ym.TMQ67
import ym.TMQ68
import ym.TMQ69
import ym.TMQ70
import ym.TMQ71
import ym.TMQ72
import ym.TMQ73
import ym.TMQ74
import ym.TMQ75
import ym.TMQ76
import ym.TMQ77
import ym.TMQ78
import ym.TMQ79
import ym.TMQ80
import ym.TMQ81
import ym.TMQ82
import ym.TMQ83
import ym.TMQ84
import ym.TMQ85
import ym.TMQ86
import ym.TMQ87
import ym.TMQ88
import ym.TMQ89
import ym.TMQ90
import ym.TMQ91
import ym.TMQ92
import ym.TMQ93
import ym.TMQ94
import ym.TMQ95
import ym.TMQ96
import ym.TMQ97
import ym.TMQ98
import ym.TMQ99
import ym.TMQ100
import ym.TMQ101
import ym.TMQ102
import ym.TMQ103
import ym.TMQ104
import ym.TMQ105
import ym.TMQ106
import ym.TMQ107
import ym.TMQ108
import ym.TMQ109
import ym.TMQ110
import ym.TMQ111
import ym.TMQ112
import ym.TMQ113
import ym.TMQ114
import ym.TMQ115
import ym.TMQ116
import ym.TMQ117
import ym.TMQ118
import ym.TMQ119
import ym.TMQ120
import ym.TMQ121
import ym.TMQ122
import ym.TMQ123
import ym.TMQ124
import ym.TMQ125
import ym.TMQ126
import ym.TMQ127
import ym.TMQ128
import ym.TMQ129
import ym.TMQ130
import ym.TMQ131
import ym.TMQ132
import ym.TMQ133
import ym.TMQ134
import ym.TMQ135
import ym.TMQ136
import ym.TMQ137
import ym.TMQ138
import ym.TMQ139
import ym.TMQ140
import ym.TMQ141
import ym.TMQ142
import ym.TMQ143
import ym.TMQ144
import ym.TMQ145
import ym.TMQ146
import ym.TMQ147
import ym.TMQ148
import ym.TMQ149
import ym.TMQ150
import ym.TMQ151
import ym.TMQ152
import ym.TMQ153
import ym.TMQ154
import ym.TMQ155
import ym.TMQ156
import ym.TMQ157
import ym.TMQ158
import ym.TMQ159
import ym.TMQ160
import ym.TMQ161
import ym.TMQ162
import ym.TMQ163
import ym.TMQ164
import ym.TMQ165
import ym.TMQ166
import ym.TMQ167
import ym.TMQ168
import ym.TMQ169
import ym.TMQ170
import ym.TMQ171
import ym.TMQ172
import ym.TMQ173
import ym.TMQ174
import ym.TMQ175
import ym.TMQ176
import ym.TMQ177
import ym.TMQ178
import ym.TMQ179
import ym.TMQ180
import ym.TMQ181
import ym.TMQ182
import ym.TMQ183
import ym.TMQ184
import ym.TMQ185
import ym.TMQ186
import ym.TMQ187
import ym.TMQ188
import ym.TMQ189
import ym.TMQ190
import ym.TMQ191
import ym.TMQ192
import ym.TMQ193
import ym.TMQ194
import ym.TMQ195
import ym.TMQ196
import ym.TMQ197
import ym.TMQ198
import ym.TMQ199
import ym.TMQ200
import ym.TMQ201
import ym.TMQ202
import ym.TMQ203
import ym.TMQ204
import ym.TMQ205
import ym.TMQ206
import ym.TMQ207
import ym.TMQ208
import ym.TMQ209
import ym.TMQ210
import ym.TMQ211
import ym.TMQ212
import ym.TMQ213
import ym.TMQ214
import ym.TMQ215
import ym.TMQ216
import ym.TMQ217
import ym.TMQ218
import ym.TMQ219
import ym.TMQ220
import ym.TMQ221
import ym.TMQ222
import ym.TMQ223
import ym.TMQ224
import ym.TMQ225
import ym.TMQ226
import ym.TMQ227
import ym.TMQ228
import ym.TMQ229
import ym.TMQ230
import ym.TMQ231
import ym.TMQ232
import ym.TMQ233
import ym.TMQ234
import ym.TMQ235
import ym.TMQ236
import ym.TMQ237
import ym.TMQ238
import ym.TMQ239
import ym.TMQ240
import ym.TMQ241
import ym.TMQ242
import ym.TMQ243
import ym.TMQ244
import ym.TMQ245
import ym.TMQ246
import ym.TMQ247
import ym.TMQ248
import ym.TMQ249
import ym.TMQ250
import ym.TMQ251
import ym.TMQ252
import ym.TMQ253
import ym.TMQ254
import ym.TMQ255
import ym.TMQ256
import ym.TMQ257
import ym.TMQ258
import ym.TMQ259
import ym.TMQ260
import ym.TMQ261
import ym.TMQ262
import ym.TMQ263
import ym.TMQ264
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TMCoverPB

open YMChain SU2Char TMCover TMCoverT MigdalCone LinkIntegral

def allMs : List Model := TMQ0.ms ++ TMQ1.ms ++ TMQ2.ms ++ TMQ3.ms ++ TMQ4.ms ++ TMQ5.ms ++ TMQ6.ms ++ TMQ7.ms ++ TMQ8.ms ++ TMQ9.ms ++ TMQ10.ms ++ TMQ11.ms ++ TMQ12.ms ++ TMQ13.ms ++ TMQ14.ms ++ TMQ15.ms ++ TMQ16.ms ++ TMQ17.ms ++ TMQ18.ms ++ TMQ19.ms ++ TMQ20.ms ++ TMQ21.ms ++ TMQ22.ms ++ TMQ23.ms ++ TMQ24.ms ++ TMQ25.ms ++ TMQ26.ms ++ TMQ27.ms ++ TMQ28.ms ++ TMQ29.ms ++ TMQ30.ms ++ TMQ31.ms ++ TMQ32.ms ++ TMQ33.ms ++ TMQ34.ms ++ TMQ35.ms ++ TMQ36.ms ++ TMQ37.ms ++ TMQ38.ms ++ TMQ39.ms ++ TMQ40.ms ++ TMQ41.ms ++ TMQ42.ms ++ TMQ43.ms ++ TMQ44.ms ++ TMQ45.ms ++ TMQ46.ms ++ TMQ47.ms ++ TMQ48.ms ++ TMQ49.ms ++ TMQ50.ms ++ TMQ51.ms ++ TMQ52.ms ++ TMQ53.ms ++ TMQ54.ms ++ TMQ55.ms ++ TMQ56.ms ++ TMQ57.ms ++ TMQ58.ms ++ TMQ59.ms ++ TMQ60.ms ++ TMQ61.ms ++ TMQ62.ms ++ TMQ63.ms ++ TMQ64.ms ++ TMQ65.ms ++ TMQ66.ms ++ TMQ67.ms ++ TMQ68.ms ++ TMQ69.ms ++ TMQ70.ms ++ TMQ71.ms ++ TMQ72.ms ++ TMQ73.ms ++ TMQ74.ms ++ TMQ75.ms ++ TMQ76.ms ++ TMQ77.ms ++ TMQ78.ms ++ TMQ79.ms ++ TMQ80.ms ++ TMQ81.ms ++ TMQ82.ms ++ TMQ83.ms ++ TMQ84.ms ++ TMQ85.ms ++ TMQ86.ms ++ TMQ87.ms ++ TMQ88.ms ++ TMQ89.ms ++ TMQ90.ms ++ TMQ91.ms ++ TMQ92.ms ++ TMQ93.ms ++ TMQ94.ms ++ TMQ95.ms ++ TMQ96.ms ++ TMQ97.ms ++ TMQ98.ms ++ TMQ99.ms ++ TMQ100.ms ++ TMQ101.ms ++ TMQ102.ms ++ TMQ103.ms ++ TMQ104.ms ++ TMQ105.ms ++ TMQ106.ms ++ TMQ107.ms ++ TMQ108.ms ++ TMQ109.ms ++ TMQ110.ms ++ TMQ111.ms ++ TMQ112.ms ++ TMQ113.ms ++ TMQ114.ms ++ TMQ115.ms ++ TMQ116.ms ++ TMQ117.ms ++ TMQ118.ms ++ TMQ119.ms ++ TMQ120.ms ++ TMQ121.ms ++ TMQ122.ms ++ TMQ123.ms ++ TMQ124.ms ++ TMQ125.ms ++ TMQ126.ms ++ TMQ127.ms ++ TMQ128.ms ++ TMQ129.ms ++ TMQ130.ms ++ TMQ131.ms ++ TMQ132.ms ++ TMQ133.ms ++ TMQ134.ms ++ TMQ135.ms ++ TMQ136.ms ++ TMQ137.ms ++ TMQ138.ms ++ TMQ139.ms ++ TMQ140.ms ++ TMQ141.ms ++ TMQ142.ms ++ TMQ143.ms ++ TMQ144.ms ++ TMQ145.ms ++ TMQ146.ms ++ TMQ147.ms ++ TMQ148.ms ++ TMQ149.ms ++ TMQ150.ms ++ TMQ151.ms ++ TMQ152.ms ++ TMQ153.ms ++ TMQ154.ms ++ TMQ155.ms ++ TMQ156.ms ++ TMQ157.ms ++ TMQ158.ms ++ TMQ159.ms ++ TMQ160.ms ++ TMQ161.ms ++ TMQ162.ms ++ TMQ163.ms ++ TMQ164.ms ++ TMQ165.ms ++ TMQ166.ms ++ TMQ167.ms ++ TMQ168.ms ++ TMQ169.ms ++ TMQ170.ms ++ TMQ171.ms ++ TMQ172.ms ++ TMQ173.ms ++ TMQ174.ms ++ TMQ175.ms ++ TMQ176.ms ++ TMQ177.ms ++ TMQ178.ms ++ TMQ179.ms ++ TMQ180.ms ++ TMQ181.ms ++ TMQ182.ms ++ TMQ183.ms ++ TMQ184.ms ++ TMQ185.ms ++ TMQ186.ms ++ TMQ187.ms ++ TMQ188.ms ++ TMQ189.ms ++ TMQ190.ms ++ TMQ191.ms ++ TMQ192.ms ++ TMQ193.ms ++ TMQ194.ms ++ TMQ195.ms ++ TMQ196.ms ++ TMQ197.ms ++ TMQ198.ms ++ TMQ199.ms ++ TMQ200.ms ++ TMQ201.ms ++ TMQ202.ms ++ TMQ203.ms ++ TMQ204.ms ++ TMQ205.ms ++ TMQ206.ms ++ TMQ207.ms ++ TMQ208.ms ++ TMQ209.ms ++ TMQ210.ms ++ TMQ211.ms ++ TMQ212.ms ++ TMQ213.ms ++ TMQ214.ms ++ TMQ215.ms ++ TMQ216.ms ++ TMQ217.ms ++ TMQ218.ms ++ TMQ219.ms ++ TMQ220.ms ++ TMQ221.ms ++ TMQ222.ms ++ TMQ223.ms ++ TMQ224.ms ++ TMQ225.ms ++ TMQ226.ms ++ TMQ227.ms ++ TMQ228.ms ++ TMQ229.ms ++ TMQ230.ms ++ TMQ231.ms ++ TMQ232.ms ++ TMQ233.ms ++ TMQ234.ms ++ TMQ235.ms ++ TMQ236.ms ++ TMQ237.ms ++ TMQ238.ms ++ TMQ239.ms ++ TMQ240.ms ++ TMQ241.ms ++ TMQ242.ms ++ TMQ243.ms ++ TMQ244.ms ++ TMQ245.ms ++ TMQ246.ms ++ TMQ247.ms ++ TMQ248.ms ++ TMQ249.ms ++ TMQ250.ms ++ TMQ251.ms ++ TMQ252.ms ++ TMQ253.ms ++ TMQ254.ms ++ TMQ255.ms ++ TMQ256.ms ++ TMQ257.ms ++ TMQ258.ms ++ TMQ259.ms ++ TMQ260.ms ++ TMQ261.ms ++ TMQ262.ms ++ TMQ263.ms ++ TMQ264.ms

theorem all_ok : allCP 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376 20 10 40 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624 allMs = true := by
  show allCP 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376 20 10 40 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624 (TMQ0.ms ++ TMQ1.ms ++ TMQ2.ms ++ TMQ3.ms ++ TMQ4.ms ++ TMQ5.ms ++ TMQ6.ms ++ TMQ7.ms ++ TMQ8.ms ++ TMQ9.ms ++ TMQ10.ms ++ TMQ11.ms ++ TMQ12.ms ++ TMQ13.ms ++ TMQ14.ms ++ TMQ15.ms ++ TMQ16.ms ++ TMQ17.ms ++ TMQ18.ms ++ TMQ19.ms ++ TMQ20.ms ++ TMQ21.ms ++ TMQ22.ms ++ TMQ23.ms ++ TMQ24.ms ++ TMQ25.ms ++ TMQ26.ms ++ TMQ27.ms ++ TMQ28.ms ++ TMQ29.ms ++ TMQ30.ms ++ TMQ31.ms ++ TMQ32.ms ++ TMQ33.ms ++ TMQ34.ms ++ TMQ35.ms ++ TMQ36.ms ++ TMQ37.ms ++ TMQ38.ms ++ TMQ39.ms ++ TMQ40.ms ++ TMQ41.ms ++ TMQ42.ms ++ TMQ43.ms ++ TMQ44.ms ++ TMQ45.ms ++ TMQ46.ms ++ TMQ47.ms ++ TMQ48.ms ++ TMQ49.ms ++ TMQ50.ms ++ TMQ51.ms ++ TMQ52.ms ++ TMQ53.ms ++ TMQ54.ms ++ TMQ55.ms ++ TMQ56.ms ++ TMQ57.ms ++ TMQ58.ms ++ TMQ59.ms ++ TMQ60.ms ++ TMQ61.ms ++ TMQ62.ms ++ TMQ63.ms ++ TMQ64.ms ++ TMQ65.ms ++ TMQ66.ms ++ TMQ67.ms ++ TMQ68.ms ++ TMQ69.ms ++ TMQ70.ms ++ TMQ71.ms ++ TMQ72.ms ++ TMQ73.ms ++ TMQ74.ms ++ TMQ75.ms ++ TMQ76.ms ++ TMQ77.ms ++ TMQ78.ms ++ TMQ79.ms ++ TMQ80.ms ++ TMQ81.ms ++ TMQ82.ms ++ TMQ83.ms ++ TMQ84.ms ++ TMQ85.ms ++ TMQ86.ms ++ TMQ87.ms ++ TMQ88.ms ++ TMQ89.ms ++ TMQ90.ms ++ TMQ91.ms ++ TMQ92.ms ++ TMQ93.ms ++ TMQ94.ms ++ TMQ95.ms ++ TMQ96.ms ++ TMQ97.ms ++ TMQ98.ms ++ TMQ99.ms ++ TMQ100.ms ++ TMQ101.ms ++ TMQ102.ms ++ TMQ103.ms ++ TMQ104.ms ++ TMQ105.ms ++ TMQ106.ms ++ TMQ107.ms ++ TMQ108.ms ++ TMQ109.ms ++ TMQ110.ms ++ TMQ111.ms ++ TMQ112.ms ++ TMQ113.ms ++ TMQ114.ms ++ TMQ115.ms ++ TMQ116.ms ++ TMQ117.ms ++ TMQ118.ms ++ TMQ119.ms ++ TMQ120.ms ++ TMQ121.ms ++ TMQ122.ms ++ TMQ123.ms ++ TMQ124.ms ++ TMQ125.ms ++ TMQ126.ms ++ TMQ127.ms ++ TMQ128.ms ++ TMQ129.ms ++ TMQ130.ms ++ TMQ131.ms ++ TMQ132.ms ++ TMQ133.ms ++ TMQ134.ms ++ TMQ135.ms ++ TMQ136.ms ++ TMQ137.ms ++ TMQ138.ms ++ TMQ139.ms ++ TMQ140.ms ++ TMQ141.ms ++ TMQ142.ms ++ TMQ143.ms ++ TMQ144.ms ++ TMQ145.ms ++ TMQ146.ms ++ TMQ147.ms ++ TMQ148.ms ++ TMQ149.ms ++ TMQ150.ms ++ TMQ151.ms ++ TMQ152.ms ++ TMQ153.ms ++ TMQ154.ms ++ TMQ155.ms ++ TMQ156.ms ++ TMQ157.ms ++ TMQ158.ms ++ TMQ159.ms ++ TMQ160.ms ++ TMQ161.ms ++ TMQ162.ms ++ TMQ163.ms ++ TMQ164.ms ++ TMQ165.ms ++ TMQ166.ms ++ TMQ167.ms ++ TMQ168.ms ++ TMQ169.ms ++ TMQ170.ms ++ TMQ171.ms ++ TMQ172.ms ++ TMQ173.ms ++ TMQ174.ms ++ TMQ175.ms ++ TMQ176.ms ++ TMQ177.ms ++ TMQ178.ms ++ TMQ179.ms ++ TMQ180.ms ++ TMQ181.ms ++ TMQ182.ms ++ TMQ183.ms ++ TMQ184.ms ++ TMQ185.ms ++ TMQ186.ms ++ TMQ187.ms ++ TMQ188.ms ++ TMQ189.ms ++ TMQ190.ms ++ TMQ191.ms ++ TMQ192.ms ++ TMQ193.ms ++ TMQ194.ms ++ TMQ195.ms ++ TMQ196.ms ++ TMQ197.ms ++ TMQ198.ms ++ TMQ199.ms ++ TMQ200.ms ++ TMQ201.ms ++ TMQ202.ms ++ TMQ203.ms ++ TMQ204.ms ++ TMQ205.ms ++ TMQ206.ms ++ TMQ207.ms ++ TMQ208.ms ++ TMQ209.ms ++ TMQ210.ms ++ TMQ211.ms ++ TMQ212.ms ++ TMQ213.ms ++ TMQ214.ms ++ TMQ215.ms ++ TMQ216.ms ++ TMQ217.ms ++ TMQ218.ms ++ TMQ219.ms ++ TMQ220.ms ++ TMQ221.ms ++ TMQ222.ms ++ TMQ223.ms ++ TMQ224.ms ++ TMQ225.ms ++ TMQ226.ms ++ TMQ227.ms ++ TMQ228.ms ++ TMQ229.ms ++ TMQ230.ms ++ TMQ231.ms ++ TMQ232.ms ++ TMQ233.ms ++ TMQ234.ms ++ TMQ235.ms ++ TMQ236.ms ++ TMQ237.ms ++ TMQ238.ms ++ TMQ239.ms ++ TMQ240.ms ++ TMQ241.ms ++ TMQ242.ms ++ TMQ243.ms ++ TMQ244.ms ++ TMQ245.ms ++ TMQ246.ms ++ TMQ247.ms ++ TMQ248.ms ++ TMQ249.ms ++ TMQ250.ms ++ TMQ251.ms ++ TMQ252.ms ++ TMQ253.ms ++ TMQ254.ms ++ TMQ255.ms ++ TMQ256.ms ++ TMQ257.ms ++ TMQ258.ms ++ TMQ259.ms ++ TMQ260.ms ++ TMQ261.ms ++ TMQ262.ms ++ TMQ263.ms ++ TMQ264.ms) = true
  simp only [allCP_app, TMQ0.ok, TMQ1.ok, TMQ2.ok, TMQ3.ok, TMQ4.ok, TMQ5.ok, TMQ6.ok, TMQ7.ok, TMQ8.ok, TMQ9.ok, TMQ10.ok, TMQ11.ok, TMQ12.ok, TMQ13.ok, TMQ14.ok, TMQ15.ok, TMQ16.ok, TMQ17.ok, TMQ18.ok, TMQ19.ok, TMQ20.ok, TMQ21.ok, TMQ22.ok, TMQ23.ok, TMQ24.ok, TMQ25.ok, TMQ26.ok, TMQ27.ok, TMQ28.ok, TMQ29.ok, TMQ30.ok, TMQ31.ok, TMQ32.ok, TMQ33.ok, TMQ34.ok, TMQ35.ok, TMQ36.ok, TMQ37.ok, TMQ38.ok, TMQ39.ok, TMQ40.ok, TMQ41.ok, TMQ42.ok, TMQ43.ok, TMQ44.ok, TMQ45.ok, TMQ46.ok, TMQ47.ok, TMQ48.ok, TMQ49.ok, TMQ50.ok, TMQ51.ok, TMQ52.ok, TMQ53.ok, TMQ54.ok, TMQ55.ok, TMQ56.ok, TMQ57.ok, TMQ58.ok, TMQ59.ok, TMQ60.ok, TMQ61.ok, TMQ62.ok, TMQ63.ok, TMQ64.ok, TMQ65.ok, TMQ66.ok, TMQ67.ok, TMQ68.ok, TMQ69.ok, TMQ70.ok, TMQ71.ok, TMQ72.ok, TMQ73.ok, TMQ74.ok, TMQ75.ok, TMQ76.ok, TMQ77.ok, TMQ78.ok, TMQ79.ok, TMQ80.ok, TMQ81.ok, TMQ82.ok, TMQ83.ok, TMQ84.ok, TMQ85.ok, TMQ86.ok, TMQ87.ok, TMQ88.ok, TMQ89.ok, TMQ90.ok, TMQ91.ok, TMQ92.ok, TMQ93.ok, TMQ94.ok, TMQ95.ok, TMQ96.ok, TMQ97.ok, TMQ98.ok, TMQ99.ok, TMQ100.ok, TMQ101.ok, TMQ102.ok, TMQ103.ok, TMQ104.ok, TMQ105.ok, TMQ106.ok, TMQ107.ok, TMQ108.ok, TMQ109.ok, TMQ110.ok, TMQ111.ok, TMQ112.ok, TMQ113.ok, TMQ114.ok, TMQ115.ok, TMQ116.ok, TMQ117.ok, TMQ118.ok, TMQ119.ok, TMQ120.ok, TMQ121.ok, TMQ122.ok, TMQ123.ok, TMQ124.ok, TMQ125.ok, TMQ126.ok, TMQ127.ok, TMQ128.ok, TMQ129.ok, TMQ130.ok, TMQ131.ok, TMQ132.ok, TMQ133.ok, TMQ134.ok, TMQ135.ok, TMQ136.ok, TMQ137.ok, TMQ138.ok, TMQ139.ok, TMQ140.ok, TMQ141.ok, TMQ142.ok, TMQ143.ok, TMQ144.ok, TMQ145.ok, TMQ146.ok, TMQ147.ok, TMQ148.ok, TMQ149.ok, TMQ150.ok, TMQ151.ok, TMQ152.ok, TMQ153.ok, TMQ154.ok, TMQ155.ok, TMQ156.ok, TMQ157.ok, TMQ158.ok, TMQ159.ok, TMQ160.ok, TMQ161.ok, TMQ162.ok, TMQ163.ok, TMQ164.ok, TMQ165.ok, TMQ166.ok, TMQ167.ok, TMQ168.ok, TMQ169.ok, TMQ170.ok, TMQ171.ok, TMQ172.ok, TMQ173.ok, TMQ174.ok, TMQ175.ok, TMQ176.ok, TMQ177.ok, TMQ178.ok, TMQ179.ok, TMQ180.ok, TMQ181.ok, TMQ182.ok, TMQ183.ok, TMQ184.ok, TMQ185.ok, TMQ186.ok, TMQ187.ok, TMQ188.ok, TMQ189.ok, TMQ190.ok, TMQ191.ok, TMQ192.ok, TMQ193.ok, TMQ194.ok, TMQ195.ok, TMQ196.ok, TMQ197.ok, TMQ198.ok, TMQ199.ok, TMQ200.ok, TMQ201.ok, TMQ202.ok, TMQ203.ok, TMQ204.ok, TMQ205.ok, TMQ206.ok, TMQ207.ok, TMQ208.ok, TMQ209.ok, TMQ210.ok, TMQ211.ok, TMQ212.ok, TMQ213.ok, TMQ214.ok, TMQ215.ok, TMQ216.ok, TMQ217.ok, TMQ218.ok, TMQ219.ok, TMQ220.ok, TMQ221.ok, TMQ222.ok, TMQ223.ok, TMQ224.ok, TMQ225.ok, TMQ226.ok, TMQ227.ok, TMQ228.ok, TMQ229.ok, TMQ230.ok, TMQ231.ok, TMQ232.ok, TMQ233.ok, TMQ234.ok, TMQ235.ok, TMQ236.ok, TMQ237.ok, TMQ238.ok, TMQ239.ok, TMQ240.ok, TMQ241.ok, TMQ242.ok, TMQ243.ok, TMQ244.ok, TMQ245.ok, TMQ246.ok, TMQ247.ok, TMQ248.ok, TMQ249.ok, TMQ250.ok, TMQ251.ok, TMQ252.ok, TMQ253.ok, TMQ254.ok, TMQ255.ok, TMQ256.ok, TMQ257.ok, TMQ258.ok, TMQ259.ok, TMQ260.ok, TMQ261.ok, TMQ262.ok, TMQ263.ok, TMQ264.ok]
  rfl

theorem all_contig : contig allMs = true := by decide +kernel

theorem first_eq : ∃ m ms, allMs = m :: ms ∧ m.1 = 6546781215792283740026379393655198304433284092086129578966582736192267592809349109766540184651808314301773368255120142018434513091770786106657055178752 + m.2.1 ∧ lastHi m ms = 13093562431584567480052758787310396608866568184172259157933165472384535185618698219533080369303616628603546736510240284036869026183541572213314110357504 := by
  refine ⟨_, _, rfl, ?_, ?_⟩ <;> decide +kernel

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **The Migdal flow from the Wilson weight enters Cone(1/16) for every t ∈ [2/1, 4/1].** -/
theorem cover_mid (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht1 : O.le (cN K 6546781215792283740026379393655198304433284092086129578966582736192267592809349109766540184651808314301773368255120142018434513091770786106657055178752) (K.mul (cN K 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376) t)) (ht2 : O.le (K.mul (cN K 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376) t) (cN K 13093562431584567480052758787310396608866568184172259157933165472384535185618698219533080369303616628603546736510240284036869026183541572213314110357504))
    (ε : R) (hε : K.mul (cN K 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376) ε = cN K 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624) (Kk2 : Nat)
    (hlo : ∀ n, O.le (SU2CharExp.cS K O F t n (40 + 1)) (SU2CharExp.cS K O F t n (Kk2 + 1)))
    (hup : ∀ n, O.le (SU2CharExp.cS K O F t n (Kk2 + 1)) (K.add (SU2CharExp.cS K O F t n (40 + 1)) ε)) :
    ∃ k, ∀ j, ConeBound.Bd K O (pwR K h 4) 0 (K.one :: mkIt K O F 10 (WilsonCone.wl K O F t Kk2 11).tail (k + j)) := by
  obtain ⟨m, ms, e, e1, e2⟩ := first_eq
  have hc : allCP 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376 20 10 40 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624 (m :: ms) = true := by rw [← e]; exact all_ok
  have hg : contig (m :: ms) = true := by rw [← e]; exact all_contig
  apply cover_listT K O F h1 h10 h hh h0 3273390607896141870013189696827599152216642046043064789483291368096133796404674554883270092325904157150886684127560071009217256545885393053328527589376 20 10 40 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624 (by decide) t ε hε Kk2 hlo hup ms m hc hg
  · rw [e1, cN_add]
    have := O.add_le_add _ _ _ _ ht1 (O.le_refl (cN K m.2.1))
    exact this
  · rw [e2]; exact ht2

end TMCoverPB

#print axioms TMCoverPB.cover_mid
