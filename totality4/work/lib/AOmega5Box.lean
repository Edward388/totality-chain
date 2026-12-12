/-
  lib/AOmega5Box.lean — T46 shared library: the certificate tree of AOmega5 above the chunks (1003 inner nodes, 927 chunks in 24 modules, 563117 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.AOmega5C00
import lib.AOmega5C01
import lib.AOmega5C02
import lib.AOmega5C03
import lib.AOmega5C04
import lib.AOmega5C05
import lib.AOmega5C06
import lib.AOmega5C07
import lib.AOmega5C08
import lib.AOmega5C09
import lib.AOmega5C10
import lib.AOmega5C11
import lib.AOmega5C12
import lib.AOmega5C13
import lib.AOmega5C14
import lib.AOmega5C15
import lib.AOmega5C16
import lib.AOmega5C17
import lib.AOmega5C18
import lib.AOmega5C19
import lib.AOmega5C20
import lib.AOmega5C21
import lib.AOmega5C22
import lib.AOmega5C23

namespace LibAOmega5Box
open LibABoxRange LibABoxSplit

def c23 : RCert := RCert.splitP 2 11 LibAOmega5C00.c24 LibAOmega5C00.c25
theorem ok23 : checkR [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 10), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c23 = true :=
  @splitP_ok [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 10), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 11 LibAOmega5C00.c24 LibAOmega5C00.c25 (by decide) LibAOmega5C00.ok24 LibAOmega5C00.ok25

def c22 : RCert := RCert.splitP 1 10 c23 LibAOmega5C00.c26
theorem ok22 : checkR [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 11), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c22 = true :=
  @splitP_ok [⟨2, (some 2), 2, (some 2)⟩, ⟨4, (some 11), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 10 c23 LibAOmega5C00.c26 (by decide) ok23 LibAOmega5C00.ok26

def c21 : RCert := RCert.splitP 1 11 c22 LibAOmega5C00.c27
theorem ok21 : checkR [⟨2, (some 2), 2, (some 2)⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c21 = true :=
  @splitP_ok [⟨2, (some 2), 2, (some 2)⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 11 c22 LibAOmega5C00.c27 (by decide) ok22 LibAOmega5C00.ok27

def c39 : RCert := RCert.splitP 3 1091 LibAOmega5C00.c40 LibAOmega5C00.c41
theorem ok39 : checkR [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1090), 1, none⟩, ⟨6, (some 1090), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c39 = true :=
  @splitP_ok [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1090), 1, none⟩, ⟨6, (some 1090), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 1091 LibAOmega5C00.c40 LibAOmega5C00.c41 (by decide) LibAOmega5C00.ok40 LibAOmega5C00.ok41

def c38 : RCert := RCert.splitP 2 1090 c39 LibAOmega5C00.c42
theorem ok38 : checkR [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1090), 1, none⟩, ⟨6, (some 1091), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c38 = true :=
  @splitP_ok [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1090), 1, none⟩, ⟨6, (some 1091), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 1090 c39 LibAOmega5C00.c42 (by decide) ok39 LibAOmega5C00.ok42

def c37 : RCert := RCert.splitP 2 1091 c38 LibAOmega5C00.c43
theorem ok37 : checkR [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1090), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c37 = true :=
  @splitP_ok [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1090), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 1091 c38 LibAOmega5C00.c43 (by decide) ok38 LibAOmega5C00.ok43

def c36 : RCert := RCert.splitP 1 1090 c37 LibAOmega5C00.c44
theorem ok36 : checkR [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1091), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c36 = true :=
  @splitP_ok [⟨2, (some 2), 6, (some 6)⟩, ⟨4, (some 1091), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 1090 c37 LibAOmega5C00.c44 (by decide) ok37 LibAOmega5C00.ok44

def c35 : RCert := RCert.splitP 1 1091 c36 LibAOmega5C00.c45
theorem ok35 : checkR [⟨2, (some 2), 6, (some 6)⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c35 = true :=
  @splitP_ok [⟨2, (some 2), 6, (some 6)⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 1091 c36 LibAOmega5C00.c45 (by decide) ok36 LibAOmega5C00.ok45

def c157 : RCert := RCert.splitP 4 7807 LibAOmega5C00.c158 LibAOmega5C00.c159
theorem ok157 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 8668), 1, none⟩] c157 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 8668), 1, none⟩] 4 7807 LibAOmega5C00.c158 LibAOmega5C00.c159 (by decide) LibAOmega5C00.ok158 LibAOmega5C00.ok159

def c156 : RCert := RCert.splitP 4 8668 c157 LibAOmega5C00.c160
theorem ok156 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 8672), 1, none⟩] c156 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 8672), 1, none⟩] 4 8668 c157 LibAOmega5C00.c160 (by decide) ok157 LibAOmega5C00.ok160

def c163 : RCert := RCert.splitP 4 9537 LibAOmega5C00.c164 LibAOmega5C00.c165
theorem ok163 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨8676, (some 10398), 1, none⟩] c163 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨8676, (some 10398), 1, none⟩] 4 9537 LibAOmega5C00.c164 LibAOmega5C00.c165 (by decide) LibAOmega5C00.ok164 LibAOmega5C00.ok165

def c161 : RCert := RCert.splitP 4 8675 LibAOmega5C00.c162 c163
theorem ok161 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨8673, (some 10398), 1, none⟩] c161 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨8673, (some 10398), 1, none⟩] 4 8675 LibAOmega5C00.c162 c163 (by decide) LibAOmega5C00.ok162 ok163

def c155 : RCert := RCert.splitP 4 8672 c156 c161
theorem ok155 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 10398), 1, none⟩] c155 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 10398), 1, none⟩] 4 8672 c156 c161 (by decide) ok156 ok161

def c154 : RCert := RCert.splitP 4 10398 c155 LibAOmega5C00.c166
theorem ok154 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 10414), 1, none⟩] c154 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 10414), 1, none⟩] 4 10398 c155 LibAOmega5C00.c166 (by decide) ok155 LibAOmega5C00.ok166

def c153 : RCert := RCert.splitP 4 10414 c154 LibAOmega5C00.c167
theorem ok153 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 13882), 1, none⟩] c153 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 13882), 1, none⟩] 4 10414 c154 LibAOmega5C00.c167 (by decide) ok154 LibAOmega5C00.ok167

def c152 : RCert := RCert.splitP 4 13882 c153 LibAOmega5C00.c168
theorem ok152 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 13893), 1, none⟩] c152 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, (some 13893), 1, none⟩] 4 13882 c153 LibAOmega5C00.c168 (by decide) ok153 LibAOmega5C00.ok168

def c151 : RCert := RCert.splitP 4 13893 c152 LibAOmega5C00.c169
theorem ok151 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, none, 1, none⟩] c151 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6946, none, 1, none⟩] 4 13893 c152 LibAOmega5C00.c169 (by decide) ok152 LibAOmega5C00.ok169

def c149 : RCert := RCert.splitP 4 6945 LibAOmega5C00.c150 c151
theorem ok149 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6934, none, 1, none⟩] c149 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨6934, none, 1, none⟩] 4 6945 LibAOmega5C00.c150 c151 (by decide) LibAOmega5C00.ok150 ok151

def c147 : RCert := RCert.splitP 4 6933 LibAOmega5C00.c148 c149
theorem ok147 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨3466, none, 1, none⟩] c147 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨3466, none, 1, none⟩] 4 6933 LibAOmega5C00.c148 c149 (by decide) LibAOmega5C00.ok148 ok149

def c145 : RCert := RCert.splitP 4 3465 LibAOmega5C00.c146 c147
theorem ok145 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨1732, none, 1, none⟩] c145 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨1732, none, 1, none⟩] 4 3465 LibAOmega5C00.c146 c147 (by decide) LibAOmega5C00.ok146 ok147

def c143 : RCert := RCert.splitP 4 1731 LibAOmega5C00.c144 c145
theorem ok143 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨1726, none, 1, none⟩] c143 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨1726, none, 1, none⟩] 4 1731 LibAOmega5C00.c144 c145 (by decide) LibAOmega5C00.ok144 ok145

def c141 : RCert := RCert.splitP 4 1725 LibAOmega5C00.c142 c143
theorem ok141 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨862, none, 1, none⟩] c141 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨862, none, 1, none⟩] 4 1725 LibAOmega5C00.c142 c143 (by decide) LibAOmega5C00.ok142 ok143

def c139 : RCert := RCert.splitP 4 861 LibAOmega5C00.c140 c141
theorem ok139 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨430, none, 1, none⟩] c139 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨430, none, 1, none⟩] 4 861 LibAOmega5C00.c140 c141 (by decide) LibAOmega5C00.ok140 ok141

def c137 : RCert := RCert.splitP 4 429 LibAOmega5C00.c138 c139
theorem ok137 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨422, none, 1, none⟩] c137 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨422, none, 1, none⟩] 4 429 LibAOmega5C00.c138 c139 (by decide) LibAOmega5C00.ok138 ok139

def c135 : RCert := RCert.splitP 4 421 LibAOmega5C00.c136 c137
theorem ok135 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨210, none, 1, none⟩] c135 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨210, none, 1, none⟩] 4 421 LibAOmega5C00.c136 c137 (by decide) LibAOmega5C00.ok136 ok137

def c133 : RCert := RCert.splitP 4 209 LibAOmega5C00.c134 c135
theorem ok133 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨206, none, 1, none⟩] c133 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨206, none, 1, none⟩] 4 209 LibAOmega5C00.c134 c135 (by decide) LibAOmega5C00.ok134 ok135

def c131 : RCert := RCert.splitP 4 205 LibAOmega5C00.c132 c133
theorem ok131 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨102, none, 1, none⟩] c131 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 8, none⟩, ⟨102, none, 1, none⟩] 4 205 LibAOmega5C00.c132 c133 (by decide) LibAOmega5C00.ok132 ok133

def c129 : RCert := RCert.splitE 3 7 LibAOmega5C00.c130 c131
theorem ok129 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 7, none⟩, ⟨102, none, 1, none⟩] c129 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 7, none⟩, ⟨102, none, 1, none⟩] 3 7 LibAOmega5C00.c130 c131 (by decide) LibAOmega5C00.ok130 ok131

def c127 : RCert := RCert.splitE 3 6 LibAOmega5C00.c128 c129
theorem ok127 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 6, none⟩, ⟨102, none, 1, none⟩] c127 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 6, none⟩, ⟨102, none, 1, none⟩] 3 6 LibAOmega5C00.c128 c129 (by decide) LibAOmega5C00.ok128 ok129

def c125 : RCert := RCert.splitE 3 5 LibAOmega5C00.c126 c127
theorem ok125 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 5, none⟩, ⟨102, none, 1, none⟩] c125 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 5, none⟩, ⟨102, none, 1, none⟩] 3 5 LibAOmega5C00.c126 c127 (by decide) LibAOmega5C00.ok126 ok127

def c123 : RCert := RCert.splitE 3 4 LibAOmega5C00.c124 c125
theorem ok123 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 4, none⟩, ⟨102, none, 1, none⟩] c123 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 4, none⟩, ⟨102, none, 1, none⟩] 3 4 LibAOmega5C00.c124 c125 (by decide) LibAOmega5C00.ok124 ok125

def c121 : RCert := RCert.splitE 3 3 LibAOmega5C00.c122 c123
theorem ok121 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 3, none⟩, ⟨102, none, 1, none⟩] c121 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 3, none⟩, ⟨102, none, 1, none⟩] 3 3 LibAOmega5C00.c122 c123 (by decide) LibAOmega5C00.ok122 ok123

def c119 : RCert := RCert.splitE 3 2 LibAOmega5C00.c120 c121
theorem ok119 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 2, none⟩, ⟨102, none, 1, none⟩] c119 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 2, none⟩, ⟨102, none, 1, none⟩] 3 2 LibAOmega5C00.c120 c121 (by decide) LibAOmega5C00.ok120 ok121

def c117 : RCert := RCert.splitE 3 1 LibAOmega5C00.c118 c119
theorem ok117 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 1, none⟩, ⟨102, none, 1, none⟩] c117 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 1, none⟩, ⟨102, none, 1, none⟩] 3 1 LibAOmega5C00.c118 c119 (by decide) LibAOmega5C00.ok118 ok119

def c115 : RCert := RCert.splitP 4 101 LibAOmega5C00.c116 c117
theorem ok115 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩] c115 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 1, none⟩, ⟨101, none, 1, none⟩] 4 101 LibAOmega5C00.c116 c117 (by decide) LibAOmega5C00.ok116 ok117

def c114 : RCert := RCert.tight 3 c115
theorem ok114 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 1, none⟩, ⟨100, none, 1, none⟩] c114 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨100, (some 100), 1, none⟩, ⟨100, none, 1, none⟩] 3 c115 (by decide) ok115

def c112 : RCert := RCert.splitP 3 99 LibAOmega5C00.c113 c114
theorem ok112 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨99, (some 100), 1, none⟩, ⟨100, none, 1, none⟩] c112 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨99, (some 100), 1, none⟩, ⟨100, none, 1, none⟩] 3 99 LibAOmega5C00.c113 c114 (by decide) LibAOmega5C00.ok113 ok114

def c110 : RCert := RCert.splitP 3 98 LibAOmega5C00.c111 c112
theorem ok110 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨96, (some 100), 1, none⟩, ⟨100, none, 1, none⟩] c110 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨96, (some 100), 1, none⟩, ⟨100, none, 1, none⟩] 3 98 LibAOmega5C00.c111 c112 (by decide) LibAOmega5C00.ok111 ok112

def c108 : RCert := RCert.splitP 4 99 LibAOmega5C00.c109 c110
theorem ok108 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨96, (some 100), 1, none⟩, ⟨97, none, 1, none⟩] c108 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨96, (some 100), 1, none⟩, ⟨97, none, 1, none⟩] 4 99 LibAOmega5C00.c109 c110 (by decide) LibAOmega5C00.ok109 ok110

def c107 : RCert := RCert.tight 3 c108
theorem ok107 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨96, (some 100), 1, none⟩, ⟨96, none, 1, none⟩] c107 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨96, (some 100), 1, none⟩, ⟨96, none, 1, none⟩] 3 c108 (by decide) ok108

def c105 : RCert := RCert.splitP 3 95 LibAOmega5C00.c106 c107
theorem ok105 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨95, (some 100), 1, none⟩, ⟨96, none, 1, none⟩] c105 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨95, (some 100), 1, none⟩, ⟨96, none, 1, none⟩] 3 95 LibAOmega5C00.c106 c107 (by decide) LibAOmega5C00.ok106 ok107

def c103 : RCert := RCert.splitP 3 94 LibAOmega5C00.c104 c105
theorem ok103 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 100), 1, none⟩, ⟨96, none, 1, none⟩] c103 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 100), 1, none⟩, ⟨96, none, 1, none⟩] 3 94 LibAOmega5C00.c104 c105 (by decide) LibAOmega5C00.ok104 ok105

def c186 : RCert := RCert.splitE 3 4 LibAOmega5C00.c187 LibAOmega5C00.c188
theorem ok186 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 4, none⟩, ⟨106, none, 1, none⟩] c186 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 4, none⟩, ⟨106, none, 1, none⟩] 3 4 LibAOmega5C00.c187 LibAOmega5C00.c188 (by decide) LibAOmega5C00.ok187 LibAOmega5C00.ok188

def c184 : RCert := RCert.splitE 3 3 LibAOmega5C00.c185 c186
theorem ok184 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 3, none⟩, ⟨106, none, 1, none⟩] c184 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 3, none⟩, ⟨106, none, 1, none⟩] 3 3 LibAOmega5C00.c185 c186 (by decide) LibAOmega5C00.ok185 ok186

def c182 : RCert := RCert.splitE 3 2 LibAOmega5C00.c183 c184
theorem ok182 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 2, none⟩, ⟨106, none, 1, none⟩] c182 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 2, none⟩, ⟨106, none, 1, none⟩] 3 2 LibAOmega5C00.c183 c184 (by decide) LibAOmega5C00.ok183 ok184

def c180 : RCert := RCert.splitE 3 1 LibAOmega5C00.c181 c182
theorem ok180 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 1, none⟩, ⟨106, none, 1, none⟩] c180 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 102), 1, none⟩, ⟨106, none, 1, none⟩] 3 1 LibAOmega5C00.c181 c182 (by decide) LibAOmega5C00.ok181 ok182

def c179 : RCert := RCert.splitP 3 102 c180 LibAOmega5C00.c189
theorem ok179 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 104), 1, none⟩, ⟨106, none, 1, none⟩] c179 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 104), 1, none⟩, ⟨106, none, 1, none⟩] 3 102 c180 LibAOmega5C00.c189 (by decide) ok180 LibAOmega5C00.ok189

def c178 : RCert := RCert.splitP 3 104 c179 LibAOmega5C00.c190
theorem ok178 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 106), 1, none⟩, ⟨106, none, 1, none⟩] c178 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 106), 1, none⟩, ⟨106, none, 1, none⟩] 3 104 c179 LibAOmega5C00.c190 (by decide) ok179 LibAOmega5C00.ok190

def c177 : RCert := RCert.splitP 3 106 c178 LibAOmega5C00.c191
theorem ok177 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 107), 1, none⟩, ⟨106, none, 1, none⟩] c177 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 107), 1, none⟩, ⟨106, none, 1, none⟩] 3 106 c178 LibAOmega5C00.c191 (by decide) ok178 LibAOmega5C00.ok191

def c176 : RCert := RCert.splitP 3 107 c177 LibAOmega5C01.c192
theorem ok176 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 112), 1, none⟩, ⟨106, none, 1, none⟩] c176 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 112), 1, none⟩, ⟨106, none, 1, none⟩] 3 107 c177 LibAOmega5C01.c192 (by decide) ok177 LibAOmega5C01.ok192

def c174 : RCert := RCert.splitP 4 105 LibAOmega5C00.c175 c176
theorem ok174 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 112), 1, none⟩, ⟨103, none, 1, none⟩] c174 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 112), 1, none⟩, ⟨103, none, 1, none⟩] 4 105 LibAOmega5C00.c175 c176 (by decide) LibAOmega5C00.ok175 ok176

def c173 : RCert := RCert.tight 3 c174
theorem ok173 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 112), 1, none⟩, ⟨102, none, 1, none⟩] c173 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨102, (some 112), 1, none⟩, ⟨102, none, 1, none⟩] 3 c174 (by decide) ok174

def c171 : RCert := RCert.splitP 3 101 LibAOmega5C00.c172 c173
theorem ok171 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨101, (some 112), 1, none⟩, ⟨102, none, 1, none⟩] c171 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨101, (some 112), 1, none⟩, ⟨102, none, 1, none⟩] 3 101 LibAOmega5C00.c172 c173 (by decide) LibAOmega5C00.ok172 ok173

def c170 : RCert := RCert.tight 3 c171
theorem ok170 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨101, (some 112), 1, none⟩, ⟨96, none, 1, none⟩] c170 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨101, (some 112), 1, none⟩, ⟨96, none, 1, none⟩] 3 c171 (by decide) ok171

def c102 : RCert := RCert.splitP 3 100 c103 c170
theorem ok102 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 112), 1, none⟩, ⟨96, none, 1, none⟩] c102 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 112), 1, none⟩, ⟨96, none, 1, none⟩] 3 100 c103 c170 (by decide) ok103 ok170

def c100 : RCert := RCert.splitP 4 95 LibAOmega5C00.c101 c102
theorem ok100 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 112), 1, none⟩, ⟨89, none, 1, none⟩] c100 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 112), 1, none⟩, ⟨89, none, 1, none⟩] 4 95 LibAOmega5C00.c101 c102 (by decide) LibAOmega5C00.ok101 ok102

def c99 : RCert := RCert.tight 3 c100
theorem ok99 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 112), 1, none⟩, ⟨87, none, 1, none⟩] c99 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨88, (some 112), 1, none⟩, ⟨87, none, 1, none⟩] 3 c100 (by decide) ok100

def c97 : RCert := RCert.splitP 3 87 LibAOmega5C00.c98 c99
theorem ok97 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨86, (some 112), 1, none⟩, ⟨87, none, 1, none⟩] c97 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨86, (some 112), 1, none⟩, ⟨87, none, 1, none⟩] 3 87 LibAOmega5C00.c98 c99 (by decide) LibAOmega5C00.ok98 ok99

def c96 : RCert := RCert.tight 3 c97
theorem ok96 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨86, (some 112), 1, none⟩, ⟨60, none, 1, none⟩] c96 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨86, (some 112), 1, none⟩, ⟨60, none, 1, none⟩] 3 c97 (by decide) ok97

def c94 : RCert := RCert.splitP 3 85 LibAOmega5C00.c95 c96
theorem ok94 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, (some 112), 1, none⟩, ⟨60, none, 1, none⟩] c94 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, (some 112), 1, none⟩, ⟨60, none, 1, none⟩] 3 85 LibAOmega5C00.c95 c96 (by decide) LibAOmega5C00.ok95 ok96

def c93 : RCert := RCert.splitP 3 112 c94 LibAOmega5C01.c193
theorem ok93 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, (some 117), 1, none⟩, ⟨60, none, 1, none⟩] c93 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, (some 117), 1, none⟩, ⟨60, none, 1, none⟩] 3 112 c94 LibAOmega5C01.c193 (by decide) ok94 LibAOmega5C01.ok193

def c92 : RCert := RCert.splitP 3 117 c93 LibAOmega5C01.c194
theorem ok92 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, none, 1, none⟩, ⟨60, none, 1, none⟩] c92 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, none, 1, none⟩, ⟨60, none, 1, none⟩] 3 117 c93 LibAOmega5C01.c194 (by decide) ok93 LibAOmega5C01.ok194

def c90 : RCert := RCert.splitP 4 59 LibAOmega5C00.c91 c92
theorem ok90 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, none, 1, none⟩, ⟨59, none, 1, none⟩] c90 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, none, 1, none⟩, ⟨59, none, 1, none⟩] 4 59 LibAOmega5C00.c91 c92 (by decide) LibAOmega5C00.ok91 ok92

def c89 : RCert := RCert.tight 3 c90
theorem ok89 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩] c89 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨58, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 c90 (by decide) ok90

def c87 : RCert := RCert.splitP 3 57 LibAOmega5C00.c88 c89
theorem ok87 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] c87 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨28, none, 1, none⟩, ⟨30, none, 1, none⟩] 3 57 LibAOmega5C00.c88 c89 (by decide) LibAOmega5C00.ok88 ok89

def c85 : RCert := RCert.splitP 4 29 LibAOmega5C00.c86 c87
theorem ok85 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨28, none, 1, none⟩, ⟨29, none, 1, none⟩] c85 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨28, none, 1, none⟩, ⟨29, none, 1, none⟩] 4 29 LibAOmega5C00.c86 c87 (by decide) LibAOmega5C00.ok86 ok87

def c84 : RCert := RCert.tight 3 c85
theorem ok84 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨28, none, 1, none⟩, ⟨27, none, 1, none⟩] c84 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨28, none, 1, none⟩, ⟨27, none, 1, none⟩] 3 c85 (by decide) ok85

def c82 : RCert := RCert.splitP 3 27 LibAOmega5C00.c83 c84
theorem ok82 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨26, none, 1, none⟩, ⟨27, none, 1, none⟩] c82 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨26, none, 1, none⟩, ⟨27, none, 1, none⟩] 3 27 LibAOmega5C00.c83 c84 (by decide) LibAOmega5C00.ok83 ok84

def c81 : RCert := RCert.tight 3 c82
theorem ok81 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨26, none, 1, none⟩, ⟨16, none, 1, none⟩] c81 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨26, none, 1, none⟩, ⟨16, none, 1, none⟩] 3 c82 (by decide) ok82

def c79 : RCert := RCert.splitP 3 25 LibAOmega5C00.c80 c81
theorem ok79 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c79 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 8, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 3 25 LibAOmega5C00.c80 c81 (by decide) LibAOmega5C00.ok80 ok81

def c77 : RCert := RCert.splitE 2 7 LibAOmega5C00.c78 c79
theorem ok77 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c77 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 7, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 7 LibAOmega5C00.c78 c79 (by decide) LibAOmega5C00.ok78 ok79

def c75 : RCert := RCert.splitE 2 6 LibAOmega5C00.c76 c77
theorem ok75 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c75 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 6 LibAOmega5C00.c76 c77 (by decide) LibAOmega5C00.ok76 ok77

def c73 : RCert := RCert.splitE 2 5 LibAOmega5C00.c74 c75
theorem ok73 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c73 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 5, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 5 LibAOmega5C00.c74 c75 (by decide) LibAOmega5C00.ok74 ok75

def c71 : RCert := RCert.splitE 2 4 LibAOmega5C00.c72 c73
theorem ok71 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c71 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 4 LibAOmega5C00.c72 c73 (by decide) LibAOmega5C00.ok72 ok73

def c69 : RCert := RCert.splitE 2 3 LibAOmega5C00.c70 c71
theorem ok69 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c69 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 3, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 3 LibAOmega5C00.c70 c71 (by decide) LibAOmega5C00.ok70 ok71

def c67 : RCert := RCert.splitE 2 2 LibAOmega5C00.c68 c69
theorem ok67 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c67 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 2 LibAOmega5C00.c68 c69 (by decide) LibAOmega5C00.ok68 ok69

def c65 : RCert := RCert.splitE 2 1 LibAOmega5C00.c66 c67
theorem ok65 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c65 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 1 LibAOmega5C00.c66 c67 (by decide) LibAOmega5C00.ok66 ok67

def c64 : RCert := RCert.splitP 2 10 c65 LibAOmega5C01.c195
theorem ok64 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 11), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c64 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 11), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 10 c65 LibAOmega5C01.c195 (by decide) ok65 LibAOmega5C01.ok195

def c63 : RCert := RCert.splitP 2 11 c64 LibAOmega5C01.c196
theorem ok63 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c63 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 11 c64 LibAOmega5C01.c196 (by decide) ok64 LibAOmega5C01.ok196

def c61 : RCert := RCert.splitP 4 15 LibAOmega5C00.c62 c63
theorem ok61 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] c61 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 15 LibAOmega5C00.c62 c63 (by decide) LibAOmega5C00.ok62 ok63

def c60 : RCert := RCert.tight 3 c61
theorem ok60 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩] c60 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 c61 (by decide) ok61

def c58 : RCert := RCert.splitP 3 11 LibAOmega5C00.c59 c60
theorem ok58 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩] c58 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 11 LibAOmega5C00.c59 c60 (by decide) LibAOmega5C00.ok59 ok60

def c57 : RCert := RCert.tight 2 c58
theorem ok57 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c57 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨10, (some 12), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 c58 (by decide) ok58

def c55 : RCert := RCert.splitP 2 9 LibAOmega5C00.c56 c57
theorem ok55 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨6, (some 12), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c55 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨6, (some 12), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 9 LibAOmega5C00.c56 c57 (by decide) LibAOmega5C00.ok56 ok57

def c54 : RCert := RCert.splitP 2 12 c55 LibAOmega5C01.c197
theorem ok54 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨6, (some 13), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c54 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨6, (some 13), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 12 c55 LibAOmega5C01.c197 (by decide) ok55 LibAOmega5C01.ok197

def c227 : RCert := RCert.splitE 2 6 LibAOmega5C01.c228 LibAOmega5C01.c229
theorem ok227 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 6, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c227 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 6, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 6 LibAOmega5C01.c228 LibAOmega5C01.c229 (by decide) LibAOmega5C01.ok228 LibAOmega5C01.ok229

def c225 : RCert := RCert.splitE 2 5 LibAOmega5C01.c226 c227
theorem ok225 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 5, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c225 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 5, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 5 LibAOmega5C01.c226 c227 (by decide) LibAOmega5C01.ok226 ok227

def c223 : RCert := RCert.splitE 2 4 LibAOmega5C01.c224 c225
theorem ok223 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 4, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c223 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 4, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 4 LibAOmega5C01.c224 c225 (by decide) LibAOmega5C01.ok224 ok225

def c221 : RCert := RCert.splitE 2 3 LibAOmega5C01.c222 c223
theorem ok221 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 3, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c221 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 3, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 3 LibAOmega5C01.c222 c223 (by decide) LibAOmega5C01.ok222 ok223

def c219 : RCert := RCert.splitE 2 2 LibAOmega5C01.c220 c221
theorem ok219 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c219 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 2 LibAOmega5C01.c220 c221 (by decide) LibAOmega5C01.ok220 ok221

def c217 : RCert := RCert.splitE 2 1 LibAOmega5C01.c218 c219
theorem ok217 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c217 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 1 LibAOmega5C01.c218 c219 (by decide) LibAOmega5C01.ok218 ok219

def c216 : RCert := RCert.splitP 2 16 c217 LibAOmega5C01.c230
theorem ok216 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c216 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 16 c217 LibAOmega5C01.c230 (by decide) ok217 LibAOmega5C01.ok230

def c215 : RCert := RCert.splitP 2 17 c216 LibAOmega5C01.c231
theorem ok215 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c215 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 17 c216 LibAOmega5C01.c231 (by decide) ok216 LibAOmega5C01.ok231

def c214 : RCert := RCert.splitP 2 18 c215 LibAOmega5C01.c232
theorem ok214 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 19), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c214 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 19), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 18 c215 LibAOmega5C01.c232 (by decide) ok215 LibAOmega5C01.ok232

def c213 : RCert := RCert.splitP 2 19 c214 LibAOmega5C01.c233
theorem ok213 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 22), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c213 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 22), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 19 c214 LibAOmega5C01.c233 (by decide) ok214 LibAOmega5C01.ok233

def c212 : RCert := RCert.splitP 2 22 c213 LibAOmega5C01.c234
theorem ok212 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 23), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c212 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 23), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 22 c213 LibAOmega5C01.c234 (by decide) ok213 LibAOmega5C01.ok234

def c211 : RCert := RCert.splitP 2 23 c212 LibAOmega5C01.c235
theorem ok211 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 30), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c211 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 30), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 23 c212 LibAOmega5C01.c235 (by decide) ok212 LibAOmega5C01.ok235

def c210 : RCert := RCert.splitP 2 30 c211 LibAOmega5C01.c236
theorem ok210 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 33), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c210 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, (some 33), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 30 c211 LibAOmega5C01.c236 (by decide) ok211 LibAOmega5C01.ok236

def c209 : RCert := RCert.splitP 2 33 c210 LibAOmega5C01.c237
theorem ok209 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c209 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 33 c210 LibAOmega5C01.c237 (by decide) ok210 LibAOmega5C01.ok237

def c207 : RCert := RCert.splitP 4 21 LibAOmega5C01.c208 c209
theorem ok207 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] c207 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 21 LibAOmega5C01.c208 c209 (by decide) LibAOmega5C01.ok208 ok209

def c206 : RCert := RCert.tight 3 c207
theorem ok206 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] c206 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] 3 c207 (by decide) ok207

def c204 : RCert := RCert.splitP 3 17 LibAOmega5C01.c205 c206
theorem ok204 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] c204 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] 3 17 LibAOmega5C01.c205 c206 (by decide) LibAOmega5C01.ok205 ok206

def c203 : RCert := RCert.tight 3 c204
theorem ok203 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨16, none, 1, none⟩] c203 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨16, none, 1, none⟩] 3 c204 (by decide) ok204

def c202 : RCert := RCert.tight 2 c203
theorem ok202 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] c202 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨16, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 c203 (by decide) ok203

def c200 : RCert := RCert.splitP 2 15 LibAOmega5C01.c201 c202
theorem ok200 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] c200 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 15 LibAOmega5C01.c201 c202 (by decide) LibAOmega5C01.ok201 ok202

def c199 : RCert := RCert.tight 3 c200
theorem ok199 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨12, none, 1, none⟩] c199 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 c200 (by decide) ok200

def c198 : RCert := RCert.tight 2 c199
theorem ok198 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c198 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 c199 (by decide) ok199

def c53 : RCert := RCert.splitP 2 13 c54 c198
theorem ok53 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c53 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, (some 1)⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 13 c54 c198 (by decide) ok54 ok198

def c349 : RCert := RCert.splitP 4 10235 LibAOmega5C01.c350 LibAOmega5C01.c351
theorem ok349 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 11368), 1, none⟩] c349 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 11368), 1, none⟩] 4 10235 LibAOmega5C01.c350 LibAOmega5C01.c351 (by decide) LibAOmega5C01.ok350 LibAOmega5C01.ok351

def c348 : RCert := RCert.splitP 4 11368 c349 LibAOmega5C01.c352
theorem ok348 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 11375), 1, none⟩] c348 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 11375), 1, none⟩] 4 11368 c349 LibAOmega5C01.c352 (by decide) ok349 LibAOmega5C01.ok352

def c357 : RCert := RCert.splitP 4 11946 LibAOmega5C01.c358 LibAOmega5C01.c359
theorem ok357 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11382, (some 12510), 1, none⟩] c357 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11382, (some 12510), 1, none⟩] 4 11946 LibAOmega5C01.c358 LibAOmega5C01.c359 (by decide) LibAOmega5C01.ok358 LibAOmega5C01.ok359

def c356 : RCert := RCert.splitP 4 12510 c357 LibAOmega5C01.c360
theorem ok356 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11382, (some 12515), 1, none⟩] c356 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11382, (some 12515), 1, none⟩] 4 12510 c357 LibAOmega5C01.c360 (by decide) ok357 LibAOmega5C01.ok360

def c361 : RCert := RCert.splitP 4 13082 LibAOmega5C01.c362 LibAOmega5C01.c363
theorem ok361 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨12516, (some 13648), 1, none⟩] c361 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨12516, (some 13648), 1, none⟩] 4 13082 LibAOmega5C01.c362 LibAOmega5C01.c363 (by decide) LibAOmega5C01.ok362 LibAOmega5C01.ok363

def c355 : RCert := RCert.splitP 4 12515 c356 c361
theorem ok355 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11382, (some 13648), 1, none⟩] c355 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11382, (some 13648), 1, none⟩] 4 12515 c356 c361 (by decide) ok356 ok361

def c353 : RCert := RCert.splitP 4 11381 LibAOmega5C01.c354 c355
theorem ok353 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11376, (some 13648), 1, none⟩] c353 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨11376, (some 13648), 1, none⟩] 4 11381 LibAOmega5C01.c354 c355 (by decide) LibAOmega5C01.ok354 ok355

def c347 : RCert := RCert.splitP 4 11375 c348 c353
theorem ok347 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 13648), 1, none⟩] c347 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 13648), 1, none⟩] 4 11375 c348 c353 (by decide) ok348 ok353

def c346 : RCert := RCert.splitP 4 13648 c347 LibAOmega5C01.c364
theorem ok346 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 13650), 1, none⟩] c346 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 13650), 1, none⟩] 4 13648 c347 LibAOmega5C01.c364 (by decide) ok347 LibAOmega5C01.ok364

def c371 : RCert := RCert.splitP 4 14225 LibAOmega5C02.c372 LibAOmega5C02.c373
theorem ok371 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 14782), 1, none⟩] c371 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 14782), 1, none⟩] 4 14225 LibAOmega5C02.c372 LibAOmega5C02.c373 (by decide) LibAOmega5C02.ok372 LibAOmega5C02.ok373

def c370 : RCert := RCert.splitP 4 14782 c371 LibAOmega5C02.c374
theorem ok370 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 14795), 1, none⟩] c370 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 14795), 1, none⟩] 4 14782 c371 LibAOmega5C02.c374 (by decide) ok371 LibAOmega5C02.ok374

def c375 : RCert := RCert.splitP 4 15359 LibAOmega5C02.c376 LibAOmega5C02.c377
theorem ok375 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨14796, (some 15922), 1, none⟩] c375 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨14796, (some 15922), 1, none⟩] 4 15359 LibAOmega5C02.c376 LibAOmega5C02.c377 (by decide) LibAOmega5C02.ok376 LibAOmega5C02.ok377

def c369 : RCert := RCert.splitP 4 14795 c370 c375
theorem ok369 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 15922), 1, none⟩] c369 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 15922), 1, none⟩] 4 14795 c370 c375 (by decide) ok370 ok375

def c368 : RCert := RCert.splitP 4 15922 c369 LibAOmega5C02.c378
theorem ok368 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 15933), 1, none⟩] c368 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 15933), 1, none⟩] 4 15922 c369 LibAOmega5C02.c378 (by decide) ok369 LibAOmega5C02.ok378

def c383 : RCert := RCert.splitP 4 16494 LibAOmega5C02.c384 LibAOmega5C02.c385
theorem ok383 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15936, (some 17052), 1, none⟩] c383 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15936, (some 17052), 1, none⟩] 4 16494 LibAOmega5C02.c384 LibAOmega5C02.c385 (by decide) LibAOmega5C02.ok384 LibAOmega5C02.ok385

def c382 : RCert := RCert.splitP 4 17052 c383 LibAOmega5C02.c386
theorem ok382 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15936, (some 17067), 1, none⟩] c382 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15936, (some 17067), 1, none⟩] 4 17052 c383 LibAOmega5C02.c386 (by decide) ok383 LibAOmega5C02.ok386

def c389 : RCert := RCert.splitP 4 17637 LibAOmega5C02.c390 LibAOmega5C02.c391
theorem ok389 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨17076, (some 18198), 1, none⟩] c389 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨17076, (some 18198), 1, none⟩] 4 17637 LibAOmega5C02.c390 LibAOmega5C02.c391 (by decide) LibAOmega5C02.ok390 LibAOmega5C02.ok391

def c387 : RCert := RCert.splitP 4 17075 LibAOmega5C02.c388 c389
theorem ok387 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨17068, (some 18198), 1, none⟩] c387 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨17068, (some 18198), 1, none⟩] 4 17075 LibAOmega5C02.c388 c389 (by decide) LibAOmega5C02.ok388 ok389

def c381 : RCert := RCert.splitP 4 17067 c382 c387
theorem ok381 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15936, (some 18198), 1, none⟩] c381 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15936, (some 18198), 1, none⟩] 4 17067 c382 c387 (by decide) ok382 ok387

def c379 : RCert := RCert.splitP 4 15935 LibAOmega5C02.c380 c381
theorem ok379 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15934, (some 18198), 1, none⟩] c379 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨15934, (some 18198), 1, none⟩] 4 15935 LibAOmega5C02.c380 c381 (by decide) LibAOmega5C02.ok380 ok381

def c367 : RCert := RCert.splitP 4 15933 c368 c379
theorem ok367 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 18198), 1, none⟩] c367 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13668, (some 18198), 1, none⟩] 4 15933 c368 c379 (by decide) ok368 ok379

def c365 : RCert := RCert.splitP 4 13667 LibAOmega5C01.c366 c367
theorem ok365 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13651, (some 18198), 1, none⟩] c365 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨13651, (some 18198), 1, none⟩] 4 13667 LibAOmega5C01.c366 c367 (by decide) LibAOmega5C01.ok366 ok367

def c345 : RCert := RCert.splitP 4 13650 c346 c365
theorem ok345 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 18198), 1, none⟩] c345 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 18198), 1, none⟩] 4 13650 c346 c365 (by decide) ok346 ok365

def c344 : RCert := RCert.splitP 4 18198 c345 LibAOmega5C02.c392
theorem ok344 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 18205), 1, none⟩] c344 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, (some 18205), 1, none⟩] 4 18198 c345 LibAOmega5C02.c392 (by decide) ok345 LibAOmega5C02.ok392

def c407 : RCert := RCert.splitP 4 18483 LibAOmega5C02.c408 LibAOmega5C02.c409
theorem ok407 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 18756), 1, none⟩] c407 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 18756), 1, none⟩] 4 18483 LibAOmega5C02.c408 LibAOmega5C02.c409 (by decide) LibAOmega5C02.ok408 LibAOmega5C02.ok409

def c406 : RCert := RCert.splitP 4 18756 c407 LibAOmega5C02.c410
theorem ok406 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 18771), 1, none⟩] c406 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 18771), 1, none⟩] 4 18756 c407 LibAOmega5C02.c410 (by decide) ok407 LibAOmega5C02.ok410

def c405 : RCert := RCert.splitP 4 18771 c406 LibAOmega5C02.c411
theorem ok405 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 19332), 1, none⟩] c405 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 19332), 1, none⟩] 4 18771 c406 LibAOmega5C02.c411 (by decide) ok406 LibAOmega5C02.ok411

def c404 : RCert := RCert.splitP 4 19332 c405 LibAOmega5C02.c412
theorem ok404 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 19344), 1, none⟩] c404 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 19344), 1, none⟩] 4 19332 c405 LibAOmega5C02.c412 (by decide) ok405 LibAOmega5C02.ok412

def c403 : RCert := RCert.splitP 4 19344 c404 LibAOmega5C02.c413
theorem ok403 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 20478), 1, none⟩] c403 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 20478), 1, none⟩] 4 19344 c404 LibAOmega5C02.c413 (by decide) ok404 LibAOmega5C02.ok413

def c402 : RCert := RCert.splitP 4 20478 c403 LibAOmega5C02.c414
theorem ok402 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 20480), 1, none⟩] c402 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 20480), 1, none⟩] 4 20478 c403 LibAOmega5C02.c414 (by decide) ok403 LibAOmega5C02.ok414

def c401 : RCert := RCert.splitP 4 20480 c402 LibAOmega5C02.c415
theorem ok401 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 22750), 1, none⟩] c401 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 22750), 1, none⟩] 4 20480 c402 LibAOmega5C02.c415 (by decide) ok402 LibAOmega5C02.ok415

def c400 : RCert := RCert.splitP 4 22750 c401 LibAOmega5C02.c416
theorem ok400 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 22754), 1, none⟩] c400 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 22754), 1, none⟩] 4 22750 c401 LibAOmega5C02.c416 (by decide) ok401 LibAOmega5C02.ok416

def c399 : RCert := RCert.splitP 4 22754 c400 LibAOmega5C02.c417
theorem ok399 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 27298), 1, none⟩] c399 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 27298), 1, none⟩] 4 22754 c400 LibAOmega5C02.c417 (by decide) ok400 LibAOmega5C02.ok417

def c398 : RCert := RCert.splitP 4 27298 c399 LibAOmega5C02.c418
theorem ok398 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 27299), 1, none⟩] c398 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 27299), 1, none⟩] 4 27298 c399 LibAOmega5C02.c418 (by decide) ok399 LibAOmega5C02.ok418

def c397 : RCert := RCert.splitP 4 27299 c398 LibAOmega5C02.c419
theorem ok397 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 36388), 1, none⟩] c397 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 36388), 1, none⟩] 4 27299 c398 LibAOmega5C02.c419 (by decide) ok398 LibAOmega5C02.ok419

def c396 : RCert := RCert.splitP 4 36388 c397 LibAOmega5C02.c420
theorem ok396 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 36421), 1, none⟩] c396 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, (some 36421), 1, none⟩] 4 36388 c397 LibAOmega5C02.c420 (by decide) ok397 LibAOmega5C02.ok420

def c395 : RCert := RCert.splitP 4 36421 c396 LibAOmega5C02.c421
theorem ok395 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, none, 1, none⟩] c395 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18210, none, 1, none⟩] 4 36421 c396 LibAOmega5C02.c421 (by decide) ok396 LibAOmega5C02.ok421

def c393 : RCert := RCert.splitP 4 18209 LibAOmega5C02.c394 c395
theorem ok393 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18206, none, 1, none⟩] c393 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨18206, none, 1, none⟩] 4 18209 LibAOmega5C02.c394 c395 (by decide) LibAOmega5C02.ok394 ok395

def c343 : RCert := RCert.splitP 4 18205 c344 c393
theorem ok343 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, none, 1, none⟩] c343 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9102, none, 1, none⟩] 4 18205 c344 c393 (by decide) ok344 ok393

def c341 : RCert := RCert.splitP 4 9101 LibAOmega5C01.c342 c343
theorem ok341 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9094, none, 1, none⟩] c341 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨9094, none, 1, none⟩] 4 9101 LibAOmega5C01.c342 c343 (by decide) LibAOmega5C01.ok342 ok343

def c339 : RCert := RCert.splitP 4 9093 LibAOmega5C01.c340 c341
theorem ok339 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨4546, none, 1, none⟩] c339 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨4546, none, 1, none⟩] 4 9093 LibAOmega5C01.c340 c341 (by decide) LibAOmega5C01.ok340 ok341

def c337 : RCert := RCert.splitP 4 4545 LibAOmega5C01.c338 c339
theorem ok337 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨4534, none, 1, none⟩] c337 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨4534, none, 1, none⟩] 4 4545 LibAOmega5C01.c338 c339 (by decide) LibAOmega5C01.ok338 ok339

def c335 : RCert := RCert.splitP 4 4533 LibAOmega5C01.c336 c337
theorem ok335 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨2266, none, 1, none⟩] c335 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨2266, none, 1, none⟩] 4 4533 LibAOmega5C01.c336 c337 (by decide) LibAOmega5C01.ok336 ok337

def c333 : RCert := RCert.splitP 4 2265 LibAOmega5C01.c334 c335
theorem ok333 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨2258, none, 1, none⟩] c333 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨2258, none, 1, none⟩] 4 2265 LibAOmega5C01.c334 c335 (by decide) LibAOmega5C01.ok334 ok335

def c331 : RCert := RCert.splitP 4 2257 LibAOmega5C01.c332 c333
theorem ok331 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨1128, none, 1, none⟩] c331 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨1128, none, 1, none⟩] 4 2257 LibAOmega5C01.c332 c333 (by decide) LibAOmega5C01.ok332 ok333

def c329 : RCert := RCert.splitP 4 1127 LibAOmega5C01.c330 c331
theorem ok329 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨1126, none, 1, none⟩] c329 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨1126, none, 1, none⟩] 4 1127 LibAOmega5C01.c330 c331 (by decide) LibAOmega5C01.ok330 ok331

def c327 : RCert := RCert.splitP 4 1125 LibAOmega5C01.c328 c329
theorem ok327 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨562, none, 1, none⟩] c327 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨562, none, 1, none⟩] 4 1125 LibAOmega5C01.c328 c329 (by decide) LibAOmega5C01.ok328 ok329

def c325 : RCert := RCert.splitP 4 561 LibAOmega5C01.c326 c327
theorem ok325 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨280, none, 1, none⟩] c325 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨280, none, 1, none⟩] 4 561 LibAOmega5C01.c326 c327 (by decide) LibAOmega5C01.ok326 ok327

def c323 : RCert := RCert.splitP 4 279 LibAOmega5C01.c324 c325
theorem ok323 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨278, none, 1, none⟩] c323 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨278, none, 1, none⟩] 4 279 LibAOmega5C01.c324 c325 (by decide) LibAOmega5C01.ok324 ok325

def c321 : RCert := RCert.splitP 4 277 LibAOmega5C01.c322 c323
theorem ok321 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨138, none, 1, none⟩] c321 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 8, none⟩, ⟨138, none, 1, none⟩] 4 277 LibAOmega5C01.c322 c323 (by decide) LibAOmega5C01.ok322 ok323

def c319 : RCert := RCert.splitE 3 7 LibAOmega5C01.c320 c321
theorem ok319 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 7, none⟩, ⟨138, none, 1, none⟩] c319 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 7, none⟩, ⟨138, none, 1, none⟩] 3 7 LibAOmega5C01.c320 c321 (by decide) LibAOmega5C01.ok320 ok321

def c317 : RCert := RCert.splitE 3 6 LibAOmega5C01.c318 c319
theorem ok317 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 6, none⟩, ⟨138, none, 1, none⟩] c317 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 6, none⟩, ⟨138, none, 1, none⟩] 3 6 LibAOmega5C01.c318 c319 (by decide) LibAOmega5C01.ok318 ok319

def c315 : RCert := RCert.splitE 3 5 LibAOmega5C01.c316 c317
theorem ok315 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 5, none⟩, ⟨138, none, 1, none⟩] c315 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 5, none⟩, ⟨138, none, 1, none⟩] 3 5 LibAOmega5C01.c316 c317 (by decide) LibAOmega5C01.ok316 ok317

def c313 : RCert := RCert.splitE 3 4 LibAOmega5C01.c314 c315
theorem ok313 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 4, none⟩, ⟨138, none, 1, none⟩] c313 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 4, none⟩, ⟨138, none, 1, none⟩] 3 4 LibAOmega5C01.c314 c315 (by decide) LibAOmega5C01.ok314 ok315

def c311 : RCert := RCert.splitE 3 3 LibAOmega5C01.c312 c313
theorem ok311 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 3, none⟩, ⟨138, none, 1, none⟩] c311 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 3, none⟩, ⟨138, none, 1, none⟩] 3 3 LibAOmega5C01.c312 c313 (by decide) LibAOmega5C01.ok312 ok313

def c309 : RCert := RCert.splitE 3 2 LibAOmega5C01.c310 c311
theorem ok309 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 2, none⟩, ⟨138, none, 1, none⟩] c309 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 2, none⟩, ⟨138, none, 1, none⟩] 3 2 LibAOmega5C01.c310 c311 (by decide) LibAOmega5C01.ok310 ok311

def c307 : RCert := RCert.splitE 3 1 LibAOmega5C01.c308 c309
theorem ok307 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 1, none⟩, ⟨138, none, 1, none⟩] c307 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 136), 1, none⟩, ⟨138, none, 1, none⟩] 3 1 LibAOmega5C01.c308 c309 (by decide) LibAOmega5C01.ok308 ok309

def c306 : RCert := RCert.splitP 3 136 c307 LibAOmega5C02.c422
theorem ok306 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 137), 1, none⟩, ⟨138, none, 1, none⟩] c306 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 137), 1, none⟩, ⟨138, none, 1, none⟩] 3 136 c307 LibAOmega5C02.c422 (by decide) ok307 LibAOmega5C02.ok422

def c466 : RCert := RCert.splitP 4 5564 LibAOmega5C02.c467 LibAOmega5C02.c468
theorem ok466 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 6172), 1, none⟩] c466 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 6172), 1, none⟩] 4 5564 LibAOmega5C02.c467 LibAOmega5C02.c468 (by decide) LibAOmega5C02.ok467 LibAOmega5C02.ok468

def c465 : RCert := RCert.splitP 4 6172 c466 LibAOmega5C02.c469
theorem ok465 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 6186), 1, none⟩] c465 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 6186), 1, none⟩] 4 6172 c466 LibAOmega5C02.c469 (by decide) ok466 LibAOmega5C02.ok469

def c464 : RCert := RCert.splitP 4 6186 c465 LibAOmega5C02.c470
theorem ok464 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 7416), 1, none⟩] c464 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 7416), 1, none⟩] 4 6186 c465 LibAOmega5C02.c470 (by decide) ok465 LibAOmega5C02.ok470

def c463 : RCert := RCert.splitP 4 7416 c464 LibAOmega5C02.c471
theorem ok463 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 7431), 1, none⟩] c463 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 7431), 1, none⟩] 4 7416 c464 LibAOmega5C02.c471 (by decide) ok464 LibAOmega5C02.ok471

def c462 : RCert := RCert.splitP 4 7431 c463 LibAOmega5C02.c472
theorem ok462 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 9906), 1, none⟩] c462 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 9906), 1, none⟩] 4 7431 c463 LibAOmega5C02.c472 (by decide) ok463 LibAOmega5C02.ok472

def c461 : RCert := RCert.splitP 4 9906 c462 LibAOmega5C02.c473
theorem ok461 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 9913), 1, none⟩] c461 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, (some 9913), 1, none⟩] 4 9906 c462 LibAOmega5C02.c473 (by decide) ok462 LibAOmega5C02.ok473

def c460 : RCert := RCert.splitP 4 9913 c461 LibAOmega5C02.c474
theorem ok460 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, none, 1, none⟩] c460 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4956, none, 1, none⟩] 4 9913 c461 LibAOmega5C02.c474 (by decide) ok461 LibAOmega5C02.ok474

def c458 : RCert := RCert.splitP 4 4955 LibAOmega5C02.c459 c460
theorem ok458 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4954, none, 1, none⟩] c458 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨4954, none, 1, none⟩] 4 4955 LibAOmega5C02.c459 c460 (by decide) LibAOmega5C02.ok459 ok460

def c456 : RCert := RCert.splitP 4 4953 LibAOmega5C02.c457 c458
theorem ok456 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨2476, none, 1, none⟩] c456 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨2476, none, 1, none⟩] 4 4953 LibAOmega5C02.c457 c458 (by decide) LibAOmega5C02.ok457 ok458

def c454 : RCert := RCert.splitP 4 2475 LibAOmega5C02.c455 c456
theorem ok454 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨2474, none, 1, none⟩] c454 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨2474, none, 1, none⟩] 4 2475 LibAOmega5C02.c455 c456 (by decide) LibAOmega5C02.ok455 ok456

def c452 : RCert := RCert.splitP 4 2473 LibAOmega5C02.c453 c454
theorem ok452 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨1236, none, 1, none⟩] c452 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨1236, none, 1, none⟩] 4 2473 LibAOmega5C02.c453 c454 (by decide) LibAOmega5C02.ok453 ok454

def c450 : RCert := RCert.splitP 4 1235 LibAOmega5C02.c451 c452
theorem ok450 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨1234, none, 1, none⟩] c450 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨1234, none, 1, none⟩] 4 1235 LibAOmega5C02.c451 c452 (by decide) LibAOmega5C02.ok451 ok452

def c448 : RCert := RCert.splitP 4 1233 LibAOmega5C02.c449 c450
theorem ok448 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨616, none, 1, none⟩] c448 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨616, none, 1, none⟩] 4 1233 LibAOmega5C02.c449 c450 (by decide) LibAOmega5C02.ok449 ok450

def c446 : RCert := RCert.splitP 4 615 LibAOmega5C02.c447 c448
theorem ok446 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨614, none, 1, none⟩] c446 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨614, none, 1, none⟩] 4 615 LibAOmega5C02.c447 c448 (by decide) LibAOmega5C02.ok447 ok448

def c444 : RCert := RCert.splitP 4 613 LibAOmega5C02.c445 c446
theorem ok444 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨306, none, 1, none⟩] c444 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨306, none, 1, none⟩] 4 613 LibAOmega5C02.c445 c446 (by decide) LibAOmega5C02.ok445 ok446

def c442 : RCert := RCert.splitP 4 305 LibAOmega5C02.c443 c444
theorem ok442 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨298, none, 1, none⟩] c442 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨298, none, 1, none⟩] 4 305 LibAOmega5C02.c443 c444 (by decide) LibAOmega5C02.ok443 ok444

def c440 : RCert := RCert.splitP 4 297 LibAOmega5C02.c441 c442
theorem ok440 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨148, none, 1, none⟩] c440 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 8, none⟩, ⟨148, none, 1, none⟩] 4 297 LibAOmega5C02.c441 c442 (by decide) LibAOmega5C02.ok441 ok442

def c438 : RCert := RCert.splitE 3 7 LibAOmega5C02.c439 c440
theorem ok438 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 7, none⟩, ⟨148, none, 1, none⟩] c438 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 7, none⟩, ⟨148, none, 1, none⟩] 3 7 LibAOmega5C02.c439 c440 (by decide) LibAOmega5C02.ok439 ok440

def c436 : RCert := RCert.splitE 3 6 LibAOmega5C02.c437 c438
theorem ok436 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 6, none⟩, ⟨148, none, 1, none⟩] c436 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 6, none⟩, ⟨148, none, 1, none⟩] 3 6 LibAOmega5C02.c437 c438 (by decide) LibAOmega5C02.ok437 ok438

def c434 : RCert := RCert.splitE 3 5 LibAOmega5C02.c435 c436
theorem ok434 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 5, none⟩, ⟨148, none, 1, none⟩] c434 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 5, none⟩, ⟨148, none, 1, none⟩] 3 5 LibAOmega5C02.c435 c436 (by decide) LibAOmega5C02.ok435 ok436

def c432 : RCert := RCert.splitE 3 4 LibAOmega5C02.c433 c434
theorem ok432 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 4, none⟩, ⟨148, none, 1, none⟩] c432 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 4, none⟩, ⟨148, none, 1, none⟩] 3 4 LibAOmega5C02.c433 c434 (by decide) LibAOmega5C02.ok433 ok434

def c430 : RCert := RCert.splitE 3 3 LibAOmega5C02.c431 c432
theorem ok430 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 3, none⟩, ⟨148, none, 1, none⟩] c430 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 3, none⟩, ⟨148, none, 1, none⟩] 3 3 LibAOmega5C02.c431 c432 (by decide) LibAOmega5C02.ok431 ok432

def c428 : RCert := RCert.splitE 3 2 LibAOmega5C02.c429 c430
theorem ok428 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 2, none⟩, ⟨148, none, 1, none⟩] c428 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 2, none⟩, ⟨148, none, 1, none⟩] 3 2 LibAOmega5C02.c429 c430 (by decide) LibAOmega5C02.ok429 ok430

def c426 : RCert := RCert.splitE 3 1 LibAOmega5C02.c427 c428
theorem ok426 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨148, none, 1, none⟩] c426 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨148, none, 1, none⟩] 3 1 LibAOmega5C02.c427 c428 (by decide) LibAOmega5C02.ok427 ok428

def c424 : RCert := RCert.splitP 4 147 LibAOmega5C02.c425 c426
theorem ok424 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩] c424 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨139, none, 1, none⟩] 4 147 LibAOmega5C02.c425 c426 (by decide) LibAOmega5C02.ok425 ok426

def c423 : RCert := RCert.tight 3 c424
theorem ok423 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨138, none, 1, none⟩] c423 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨138, (some 138), 1, none⟩, ⟨138, none, 1, none⟩] 3 c424 (by decide) ok424

def c305 : RCert := RCert.splitP 3 137 c306 c423
theorem ok305 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 138), 1, none⟩, ⟨138, none, 1, none⟩] c305 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 138), 1, none⟩, ⟨138, none, 1, none⟩] 3 137 c306 c423 (by decide) ok306 ok423

def c303 : RCert := RCert.splitP 4 137 LibAOmega5C01.c304 c305
theorem ok303 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 138), 1, none⟩, ⟨137, none, 1, none⟩] c303 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 138), 1, none⟩, ⟨137, none, 1, none⟩] 4 137 LibAOmega5C01.c304 c305 (by decide) LibAOmega5C01.ok304 ok305

def c302 : RCert := RCert.tight 3 c303
theorem ok302 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 138), 1, none⟩, ⟨134, none, 1, none⟩] c302 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨136, (some 138), 1, none⟩, ⟨134, none, 1, none⟩] 3 c303 (by decide) ok303

def c300 : RCert := RCert.splitP 3 135 LibAOmega5C01.c301 c302
theorem ok300 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨133, (some 138), 1, none⟩, ⟨134, none, 1, none⟩] c300 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨133, (some 138), 1, none⟩, ⟨134, none, 1, none⟩] 3 135 LibAOmega5C01.c301 c302 (by decide) LibAOmega5C01.ok301 ok302

def c299 : RCert := RCert.tight 3 c300
theorem ok299 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨133, (some 138), 1, none⟩, ⟨130, none, 1, none⟩] c299 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨133, (some 138), 1, none⟩, ⟨130, none, 1, none⟩] 3 c300 (by decide) ok300

def c297 : RCert := RCert.splitP 3 132 LibAOmega5C01.c298 c299
theorem ok297 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 138), 1, none⟩, ⟨130, none, 1, none⟩] c297 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 138), 1, none⟩, ⟨130, none, 1, none⟩] 3 132 LibAOmega5C01.c298 c299 (by decide) LibAOmega5C01.ok298 ok299

def c296 : RCert := RCert.splitP 3 138 c297 LibAOmega5C02.c475
theorem ok296 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 144), 1, none⟩, ⟨130, none, 1, none⟩] c296 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 144), 1, none⟩, ⟨130, none, 1, none⟩] 3 138 c297 LibAOmega5C02.c475 (by decide) ok297 LibAOmega5C02.ok475

def c295 : RCert := RCert.splitP 3 144 c296 LibAOmega5C03.c476
theorem ok295 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 162), 1, none⟩, ⟨130, none, 1, none⟩] c295 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 162), 1, none⟩, ⟨130, none, 1, none⟩] 3 144 c296 LibAOmega5C03.c476 (by decide) ok296 LibAOmega5C03.ok476

def c293 : RCert := RCert.splitP 4 129 LibAOmega5C01.c294 c295
theorem ok293 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 162), 1, none⟩, ⟨127, none, 1, none⟩] c293 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 162), 1, none⟩, ⟨127, none, 1, none⟩] 4 129 LibAOmega5C01.c294 c295 (by decide) LibAOmega5C01.ok294 ok295

def c292 : RCert := RCert.tight 3 c293
theorem ok292 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 162), 1, none⟩, ⟨124, none, 1, none⟩] c292 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨126, (some 162), 1, none⟩, ⟨124, none, 1, none⟩] 3 c293 (by decide) ok293

def c290 : RCert := RCert.splitP 3 125 LibAOmega5C01.c291 c292
theorem ok290 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨123, (some 162), 1, none⟩, ⟨124, none, 1, none⟩] c290 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨123, (some 162), 1, none⟩, ⟨124, none, 1, none⟩] 3 125 LibAOmega5C01.c291 c292 (by decide) LibAOmega5C01.ok291 ok292

def c289 : RCert := RCert.tight 3 c290
theorem ok289 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨123, (some 162), 1, none⟩, ⟨88, none, 1, none⟩] c289 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨123, (some 162), 1, none⟩, ⟨88, none, 1, none⟩] 3 c290 (by decide) ok290

def c287 : RCert := RCert.splitP 3 122 LibAOmega5C01.c288 c289
theorem ok287 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, (some 162), 1, none⟩, ⟨88, none, 1, none⟩] c287 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, (some 162), 1, none⟩, ⟨88, none, 1, none⟩] 3 122 LibAOmega5C01.c288 c289 (by decide) LibAOmega5C01.ok288 ok289

def c286 : RCert := RCert.splitP 3 162 c287 LibAOmega5C03.c477
theorem ok286 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, (some 165), 1, none⟩, ⟨88, none, 1, none⟩] c286 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, (some 165), 1, none⟩, ⟨88, none, 1, none⟩] 3 162 c287 LibAOmega5C03.c477 (by decide) ok287 LibAOmega5C03.ok477

def c285 : RCert := RCert.splitP 3 165 c286 LibAOmega5C03.c478
theorem ok285 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, none, 1, none⟩, ⟨88, none, 1, none⟩] c285 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, none, 1, none⟩, ⟨88, none, 1, none⟩] 3 165 c286 LibAOmega5C03.c478 (by decide) ok286 LibAOmega5C03.ok478

def c283 : RCert := RCert.splitP 4 87 LibAOmega5C01.c284 c285
theorem ok283 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, none, 1, none⟩, ⟨83, none, 1, none⟩] c283 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, none, 1, none⟩, ⟨83, none, 1, none⟩] 4 87 LibAOmega5C01.c284 c285 (by decide) LibAOmega5C01.ok284 ok285

def c282 : RCert := RCert.tight 3 c283
theorem ok282 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, none, 1, none⟩, ⟨42, none, 1, none⟩] c282 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨82, none, 1, none⟩, ⟨42, none, 1, none⟩] 3 c283 (by decide) ok283

def c280 : RCert := RCert.splitP 3 81 LibAOmega5C01.c281 c282
theorem ok280 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨40, none, 1, none⟩, ⟨42, none, 1, none⟩] c280 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨40, none, 1, none⟩, ⟨42, none, 1, none⟩] 3 81 LibAOmega5C01.c281 c282 (by decide) LibAOmega5C01.ok281 ok282

def c278 : RCert := RCert.splitP 4 41 LibAOmega5C01.c279 c280
theorem ok278 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨40, none, 1, none⟩, ⟨41, none, 1, none⟩] c278 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨40, none, 1, none⟩, ⟨41, none, 1, none⟩] 4 41 LibAOmega5C01.c279 c280 (by decide) LibAOmega5C01.ok279 ok280

def c277 : RCert := RCert.tight 3 c278
theorem ok277 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨40, none, 1, none⟩, ⟨39, none, 1, none⟩] c277 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨40, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 c278 (by decide) ok278

def c275 : RCert := RCert.splitP 3 39 LibAOmega5C01.c276 c277
theorem ok275 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] c275 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 39 LibAOmega5C01.c276 c277 (by decide) LibAOmega5C01.ok276 ok277

def c274 : RCert := RCert.tight 3 c275
theorem ok274 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨38, none, 1, none⟩, ⟨22, none, 1, none⟩] c274 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨38, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 c275 (by decide) ok275

def c272 : RCert := RCert.splitP 3 37 LibAOmega5C01.c273 c274
theorem ok272 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c272 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 37 LibAOmega5C01.c273 c274 (by decide) LibAOmega5C01.ok273 ok274

def c572 : RCert := RCert.splitP 4 16362 LibAOmega5C03.c573 LibAOmega5C03.c574
theorem ok572 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨15276, (some 17448), 1, none⟩] c572 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨15276, (some 17448), 1, none⟩] 4 16362 LibAOmega5C03.c573 LibAOmega5C03.c574 (by decide) LibAOmega5C03.ok573 LibAOmega5C03.ok574

def c570 : RCert := RCert.splitP 4 15275 LibAOmega5C03.c571 c572
theorem ok570 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨15271, (some 17448), 1, none⟩] c570 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨15271, (some 17448), 1, none⟩] 4 15275 LibAOmega5C03.c571 c572 (by decide) LibAOmega5C03.ok571 ok572

def c568 : RCert := RCert.splitP 4 15270 LibAOmega5C03.c569 c570
theorem ok568 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨13092, (some 17448), 1, none⟩] c568 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨13092, (some 17448), 1, none⟩] 4 15270 LibAOmega5C03.c569 c570 (by decide) LibAOmega5C03.ok569 ok570

def c566 : RCert := RCert.splitP 4 13091 LibAOmega5C03.c567 c568
theorem ok566 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨13090, (some 17448), 1, none⟩] c566 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨13090, (some 17448), 1, none⟩] 4 13091 LibAOmega5C03.c567 c568 (by decide) LibAOmega5C03.ok567 ok568

def c564 : RCert := RCert.splitP 4 13089 LibAOmega5C03.c565 c566
theorem ok564 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] c564 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] 4 13089 LibAOmega5C03.c565 c566 (by decide) LibAOmega5C03.ok565 ok566

def c563 : RCert := RCert.splitP 4 17448 c564 LibAOmega5C03.c575
theorem ok563 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] c563 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] 4 17448 c564 LibAOmega5C03.c575 (by decide) ok564 LibAOmega5C03.ok575

def c586 : RCert := RCert.splitP 4 18537 LibAOmega5C03.c587 LibAOmega5C03.c588
theorem ok586 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19608), 1, none⟩] c586 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19608), 1, none⟩] 4 18537 LibAOmega5C03.c587 LibAOmega5C03.c588 (by decide) LibAOmega5C03.ok587 LibAOmega5C03.ok588

def c585 : RCert := RCert.splitP 4 19608 c586 LibAOmega5C03.c589
theorem ok585 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19643), 1, none⟩] c585 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19643), 1, none⟩] 4 19608 c586 LibAOmega5C03.c589 (by decide) ok586 LibAOmega5C03.ok589

def c592 : RCert := RCert.splitP 4 20740 LibAOmega5C03.c593 LibAOmega5C03.c594
theorem ok592 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨19660, (some 21820), 1, none⟩] c592 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨19660, (some 21820), 1, none⟩] 4 20740 LibAOmega5C03.c593 LibAOmega5C03.c594 (by decide) LibAOmega5C03.ok593 LibAOmega5C03.ok594

def c590 : RCert := RCert.splitP 4 19659 LibAOmega5C03.c591 c592
theorem ok590 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨19644, (some 21820), 1, none⟩] c590 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨19644, (some 21820), 1, none⟩] 4 19659 LibAOmega5C03.c591 c592 (by decide) LibAOmega5C03.ok591 ok592

def c584 : RCert := RCert.splitP 4 19643 c585 c590
theorem ok584 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21820), 1, none⟩] c584 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21820), 1, none⟩] 4 19643 c585 c590 (by decide) ok585 ok590

def c583 : RCert := RCert.splitP 4 21820 c584 LibAOmega5C03.c595
theorem ok583 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21827), 1, none⟩] c583 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21827), 1, none⟩] 4 21820 c584 LibAOmega5C03.c595 (by decide) ok584 LibAOmega5C03.ok595

def c600 : RCert := RCert.splitP 4 22922 LibAOmega5C04.c601 LibAOmega5C04.c602
theorem ok600 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24006), 1, none⟩] c600 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24006), 1, none⟩] 4 22922 LibAOmega5C04.c601 LibAOmega5C04.c602 (by decide) LibAOmega5C04.ok601 LibAOmega5C04.ok602

def c599 : RCert := RCert.splitP 4 24006 c600 LibAOmega5C04.c603
theorem ok599 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24013), 1, none⟩] c599 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24013), 1, none⟩] 4 24006 c600 LibAOmega5C04.c603 (by decide) ok600 LibAOmega5C04.ok603

def c606 : RCert := RCert.splitP 4 25103 LibAOmega5C04.c607 LibAOmega5C04.c608
theorem ok606 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨24018, (some 26188), 1, none⟩] c606 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨24018, (some 26188), 1, none⟩] 4 25103 LibAOmega5C04.c607 LibAOmega5C04.c608 (by decide) LibAOmega5C04.ok607 LibAOmega5C04.ok608

def c604 : RCert := RCert.splitP 4 24017 LibAOmega5C04.c605 c606
theorem ok604 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨24014, (some 26188), 1, none⟩] c604 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨24014, (some 26188), 1, none⟩] 4 24017 LibAOmega5C04.c605 c606 (by decide) LibAOmega5C04.ok605 ok606

def c598 : RCert := RCert.splitP 4 24013 c599 c604
theorem ok598 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 26188), 1, none⟩] c598 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 26188), 1, none⟩] 4 24013 c599 c604 (by decide) ok599 ok604

def c596 : RCert := RCert.splitP 4 21837 LibAOmega5C03.c597 c598
theorem ok596 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21828, (some 26188), 1, none⟩] c596 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨21828, (some 26188), 1, none⟩] 4 21837 LibAOmega5C03.c597 c598 (by decide) LibAOmega5C03.ok597 ok598

def c582 : RCert := RCert.splitP 4 21827 c583 c596
theorem ok582 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26188), 1, none⟩] c582 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26188), 1, none⟩] 4 21827 c583 c596 (by decide) ok583 ok596

def c581 : RCert := RCert.splitP 4 26188 c582 LibAOmega5C04.c609
theorem ok581 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26192), 1, none⟩] c581 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26192), 1, none⟩] 4 26188 c582 LibAOmega5C04.c609 (by decide) ok582 LibAOmega5C04.ok609

def c616 : RCert := RCert.splitP 4 27276 LibAOmega5C04.c617 LibAOmega5C04.c618
theorem ok616 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28350), 1, none⟩] c616 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28350), 1, none⟩] 4 27276 LibAOmega5C04.c617 LibAOmega5C04.c618 (by decide) LibAOmega5C04.ok617 LibAOmega5C04.ok618

def c615 : RCert := RCert.splitP 4 28350 c616 LibAOmega5C04.c619
theorem ok615 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28380), 1, none⟩] c615 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28380), 1, none⟩] 4 28350 c616 LibAOmega5C04.c619 (by decide) ok616 LibAOmega5C04.ok619

def c622 : RCert := RCert.splitP 4 29472 LibAOmega5C04.c623 LibAOmega5C04.c624
theorem ok622 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨28386, (some 30558), 1, none⟩] c622 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨28386, (some 30558), 1, none⟩] 4 29472 LibAOmega5C04.c623 LibAOmega5C04.c624 (by decide) LibAOmega5C04.ok623 LibAOmega5C04.ok624

def c620 : RCert := RCert.splitP 4 28385 LibAOmega5C04.c621 c622
theorem ok620 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨28381, (some 30558), 1, none⟩] c620 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨28381, (some 30558), 1, none⟩] 4 28385 LibAOmega5C04.c621 c622 (by decide) LibAOmega5C04.ok621 ok622

def c614 : RCert := RCert.splitP 4 28380 c615 c620
theorem ok614 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30558), 1, none⟩] c614 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30558), 1, none⟩] 4 28380 c615 c620 (by decide) ok615 ok620

def c613 : RCert := RCert.splitP 4 30558 c614 LibAOmega5C04.c625
theorem ok613 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30560), 1, none⟩] c613 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30560), 1, none⟩] 4 30558 c614 LibAOmega5C04.c625 (by decide) ok614 LibAOmega5C04.ok625

def c630 : RCert := RCert.splitP 4 31647 LibAOmega5C04.c631 LibAOmega5C05.c632
theorem ok630 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32718), 1, none⟩] c630 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32718), 1, none⟩] 4 31647 LibAOmega5C04.c631 LibAOmega5C05.c632 (by decide) LibAOmega5C04.ok631 LibAOmega5C05.ok632

def c629 : RCert := RCert.splitP 4 32718 c630 LibAOmega5C05.c633
theorem ok629 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32747), 1, none⟩] c629 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32747), 1, none⟩] 4 32718 c630 LibAOmega5C05.c633 (by decide) ok630 LibAOmega5C05.ok633

def c634 : RCert := RCert.splitP 4 33833 LibAOmega5C05.c635 LibAOmega5C05.c636
theorem ok634 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨32748, (some 34918), 1, none⟩] c634 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨32748, (some 34918), 1, none⟩] 4 33833 LibAOmega5C05.c635 LibAOmega5C05.c636 (by decide) LibAOmega5C05.ok635 LibAOmega5C05.ok636

def c628 : RCert := RCert.splitP 4 32747 c629 c634
theorem ok628 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 34918), 1, none⟩] c628 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 34918), 1, none⟩] 4 32747 c629 c634 (by decide) ok629 ok634

def c626 : RCert := RCert.splitP 4 30575 LibAOmega5C04.c627 c628
theorem ok626 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30561, (some 34918), 1, none⟩] c626 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨30561, (some 34918), 1, none⟩] 4 30575 LibAOmega5C04.c627 c628 (by decide) LibAOmega5C04.ok627 ok628

def c612 : RCert := RCert.splitP 4 30560 c613 c626
theorem ok612 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 34918), 1, none⟩] c612 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 34918), 1, none⟩] 4 30560 c613 c626 (by decide) ok613 ok626

def c610 : RCert := RCert.splitP 4 26201 LibAOmega5C04.c611 c612
theorem ok610 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26193, (some 34918), 1, none⟩] c610 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨26193, (some 34918), 1, none⟩] 4 26201 LibAOmega5C04.c611 c612 (by decide) LibAOmega5C04.ok611 ok612

def c580 : RCert := RCert.splitP 4 26192 c581 c610
theorem ok580 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34918), 1, none⟩] c580 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34918), 1, none⟩] 4 26192 c581 c610 (by decide) ok581 ok610

def c579 : RCert := RCert.splitP 4 34918 c580 LibAOmega5C05.c637
theorem ok579 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34933), 1, none⟩] c579 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34933), 1, none⟩] 4 34918 c580 LibAOmega5C05.c637 (by decide) ok580 LibAOmega5C05.ok637

def c650 : RCert := RCert.splitP 4 36017 LibAOmega5C05.c651 LibAOmega5C05.c652
theorem ok650 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37096), 1, none⟩] c650 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37096), 1, none⟩] 4 36017 LibAOmega5C05.c651 LibAOmega5C05.c652 (by decide) LibAOmega5C05.ok651 LibAOmega5C05.ok652

def c649 : RCert := RCert.splitP 4 37096 c650 LibAOmega5C05.c653
theorem ok649 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37115), 1, none⟩] c649 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37115), 1, none⟩] 4 37096 c650 LibAOmega5C05.c653 (by decide) ok650 LibAOmega5C05.ok653

def c654 : RCert := RCert.splitP 4 38204 LibAOmega5C05.c655 LibAOmega5C05.c656
theorem ok654 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨37116, (some 39292), 1, none⟩] c654 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨37116, (some 39292), 1, none⟩] 4 38204 LibAOmega5C05.c655 LibAOmega5C05.c656 (by decide) LibAOmega5C05.ok655 LibAOmega5C05.ok656

def c648 : RCert := RCert.splitP 4 37115 c649 c654
theorem ok648 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39292), 1, none⟩] c648 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39292), 1, none⟩] 4 37115 c649 c654 (by decide) ok649 ok654

def c647 : RCert := RCert.splitP 4 39292 c648 LibAOmega5C05.c657
theorem ok647 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39299), 1, none⟩] c647 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39299), 1, none⟩] 4 39292 c648 LibAOmega5C05.c657 (by decide) ok648 LibAOmega5C05.ok657

def c660 : RCert := RCert.splitP 4 40389 LibAOmega5C05.c661 LibAOmega5C05.c662
theorem ok660 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41478), 1, none⟩] c660 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41478), 1, none⟩] 4 40389 LibAOmega5C05.c661 LibAOmega5C05.c662 (by decide) LibAOmega5C05.ok661 LibAOmega5C05.ok662

def c659 : RCert := RCert.splitP 4 41478 c660 LibAOmega5C05.c663
theorem ok659 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41480), 1, none⟩] c659 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41480), 1, none⟩] 4 41478 c660 LibAOmega5C05.c663 (by decide) ok660 LibAOmega5C05.ok663

def c666 : RCert := RCert.splitP 4 42575 LibAOmega5C06.c667 LibAOmega5C06.c668
theorem ok666 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨41490, (some 43660), 1, none⟩] c666 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨41490, (some 43660), 1, none⟩] 4 42575 LibAOmega5C06.c667 LibAOmega5C06.c668 (by decide) LibAOmega5C06.ok667 LibAOmega5C06.ok668

def c664 : RCert := RCert.splitP 4 41489 LibAOmega5C05.c665 c666
theorem ok664 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨41481, (some 43660), 1, none⟩] c664 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨41481, (some 43660), 1, none⟩] 4 41489 LibAOmega5C05.c665 c666 (by decide) LibAOmega5C05.ok665 ok666

def c658 : RCert := RCert.splitP 4 41480 c659 c664
theorem ok658 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 43660), 1, none⟩] c658 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 43660), 1, none⟩] 4 41480 c659 c664 (by decide) ok659 ok664

def c646 : RCert := RCert.splitP 4 39299 c647 c658
theorem ok646 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43660), 1, none⟩] c646 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43660), 1, none⟩] 4 39299 c647 c658 (by decide) ok647 ok658

def c645 : RCert := RCert.splitP 4 43660 c646 LibAOmega5C06.c669
theorem ok645 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43664), 1, none⟩] c645 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43664), 1, none⟩] 4 43660 c646 LibAOmega5C06.c669 (by decide) ok646 LibAOmega5C06.ok669

def c676 : RCert := RCert.splitP 4 44754 LibAOmega5C06.c677 LibAOmega5C06.c678
theorem ok676 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45840), 1, none⟩] c676 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45840), 1, none⟩] 4 44754 LibAOmega5C06.c677 LibAOmega5C06.c678 (by decide) LibAOmega5C06.ok677 LibAOmega5C06.ok678

def c675 : RCert := RCert.splitP 4 45840 c676 LibAOmega5C06.c679
theorem ok675 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45848), 1, none⟩] c675 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45848), 1, none⟩] 4 45840 c676 LibAOmega5C06.c679 (by decide) ok676 LibAOmega5C06.ok679

def c686 : RCert := RCert.splitP 4 47492 LibAOmega5C06.c687 LibAOmega5C06.c688
theorem ok686 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨46956, (some 48028), 1, none⟩] c686 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨46956, (some 48028), 1, none⟩] 4 47492 LibAOmega5C06.c687 LibAOmega5C06.c688 (by decide) LibAOmega5C06.ok687 LibAOmega5C06.ok688

def c684 : RCert := RCert.splitP 4 46955 LibAOmega5C06.c685 c686
theorem ok684 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨46941, (some 48028), 1, none⟩] c684 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨46941, (some 48028), 1, none⟩] 4 46955 LibAOmega5C06.c685 c686 (by decide) LibAOmega5C06.ok685 ok686

def c682 : RCert := RCert.splitP 4 46940 LibAOmega5C06.c683 c684
theorem ok682 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨45852, (some 48028), 1, none⟩] c682 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨45852, (some 48028), 1, none⟩] 4 46940 LibAOmega5C06.c683 c684 (by decide) LibAOmega5C06.ok683 ok684

def c680 : RCert := RCert.splitP 4 45851 LibAOmega5C06.c681 c682
theorem ok680 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨45849, (some 48028), 1, none⟩] c680 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨45849, (some 48028), 1, none⟩] 4 45851 LibAOmega5C06.c681 c682 (by decide) LibAOmega5C06.ok681 ok682

def c674 : RCert := RCert.splitP 4 45848 c675 c680
theorem ok674 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48028), 1, none⟩] c674 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48028), 1, none⟩] 4 45848 c675 c680 (by decide) ok675 ok680

def c673 : RCert := RCert.splitP 4 48028 c674 LibAOmega5C06.c689
theorem ok673 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48029), 1, none⟩] c673 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48029), 1, none⟩] 4 48028 c674 LibAOmega5C06.c689 (by decide) ok674 LibAOmega5C06.ok689

def c696 : RCert := RCert.splitP 4 48585 LibAOmega5C06.c697 LibAOmega5C06.c698
theorem ok696 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49122), 1, none⟩] c696 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49122), 1, none⟩] 4 48585 LibAOmega5C06.c697 LibAOmega5C06.c698 (by decide) LibAOmega5C06.ok697 LibAOmega5C06.ok698

def c695 : RCert := RCert.splitP 4 49122 c696 LibAOmega5C06.c699
theorem ok695 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49127), 1, none⟩] c695 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49127), 1, none⟩] 4 49122 c696 LibAOmega5C06.c699 (by decide) ok696 LibAOmega5C06.ok699

def c702 : RCert := RCert.splitP 4 49672 LibAOmega5C06.c703 LibAOmega5C07.c704
theorem ok702 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨49138, (some 50206), 1, none⟩] c702 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨49138, (some 50206), 1, none⟩] 4 49672 LibAOmega5C06.c703 LibAOmega5C07.c704 (by decide) LibAOmega5C06.ok703 LibAOmega5C07.ok704

def c700 : RCert := RCert.splitP 4 49137 LibAOmega5C06.c701 c702
theorem ok700 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨49128, (some 50206), 1, none⟩] c700 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨49128, (some 50206), 1, none⟩] 4 49137 LibAOmega5C06.c701 c702 (by decide) LibAOmega5C06.ok701 ok702

def c694 : RCert := RCert.splitP 4 49127 c695 c700
theorem ok694 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50206), 1, none⟩] c694 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50206), 1, none⟩] 4 49127 c695 c700 (by decide) ok695 ok700

def c693 : RCert := RCert.splitP 4 50206 c694 LibAOmega5C07.c705
theorem ok693 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50219), 1, none⟩] c693 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50219), 1, none⟩] 4 50206 c694 LibAOmega5C07.c705 (by decide) ok694 LibAOmega5C07.ok705

def c708 : RCert := RCert.splitP 4 50753 LibAOmega5C07.c709 LibAOmega5C07.c710
theorem ok708 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51286), 1, none⟩] c708 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51286), 1, none⟩] 4 50753 LibAOmega5C07.c709 LibAOmega5C07.c710 (by decide) LibAOmega5C07.ok709 LibAOmega5C07.ok710

def c707 : RCert := RCert.splitP 4 51286 c708 LibAOmega5C07.c711
theorem ok707 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51305), 1, none⟩] c707 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51305), 1, none⟩] 4 51286 c708 LibAOmega5C07.c711 (by decide) ok708 LibAOmega5C07.ok711

def c712 : RCert := RCert.splitP 4 51848 LibAOmega5C07.c713 LibAOmega5C07.c714
theorem ok712 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 52390), 1, none⟩] c712 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 52390), 1, none⟩] 4 51848 LibAOmega5C07.c713 LibAOmega5C07.c714 (by decide) LibAOmega5C07.ok713 LibAOmega5C07.ok714

def c706 : RCert := RCert.splitP 4 51305 c707 c712
theorem ok706 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 52390), 1, none⟩] c706 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 52390), 1, none⟩] 4 51305 c707 c712 (by decide) ok707 ok712

def c692 : RCert := RCert.splitP 4 50219 c693 c706
theorem ok692 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 52390), 1, none⟩] c692 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 52390), 1, none⟩] 4 50219 c693 c706 (by decide) ok693 ok706

def c690 : RCert := RCert.splitP 4 48047 LibAOmega5C06.c691 c692
theorem ok690 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48030, (some 52390), 1, none⟩] c690 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨48030, (some 52390), 1, none⟩] 4 48047 LibAOmega5C06.c691 c692 (by decide) LibAOmega5C06.ok691 ok692

def c672 : RCert := RCert.splitP 4 48029 c673 c690
theorem ok672 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 52390), 1, none⟩] c672 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 52390), 1, none⟩] 4 48029 c673 c690 (by decide) ok673 ok690

def c670 : RCert := RCert.splitP 4 43667 LibAOmega5C06.c671 c672
theorem ok670 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43665, (some 52390), 1, none⟩] c670 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨43665, (some 52390), 1, none⟩] 4 43667 LibAOmega5C06.c671 c672 (by decide) LibAOmega5C06.ok671 ok672

def c644 : RCert := RCert.splitP 4 43664 c645 c670
theorem ok644 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52390), 1, none⟩] c644 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52390), 1, none⟩] 4 43664 c645 c670 (by decide) ok645 ok670

def c643 : RCert := RCert.splitP 4 52390 c644 LibAOmega5C07.c715
theorem ok643 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52407), 1, none⟩] c643 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52407), 1, none⟩] 4 52390 c644 LibAOmega5C07.c715 (by decide) ok644 LibAOmega5C07.ok715

def c726 : RCert := RCert.splitP 4 52969 LibAOmega5C07.c727 LibAOmega5C07.c728
theorem ok726 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53506), 1, none⟩] c726 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53506), 1, none⟩] 4 52969 LibAOmega5C07.c727 LibAOmega5C07.c728 (by decide) LibAOmega5C07.ok727 LibAOmega5C07.ok728

def c725 : RCert := RCert.splitP 4 53506 c726 LibAOmega5C07.c729
theorem ok725 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53516), 1, none⟩] c725 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53516), 1, none⟩] 4 53506 c726 LibAOmega5C07.c729 (by decide) ok726 LibAOmega5C07.ok729

def c732 : RCert := RCert.splitP 4 54063 LibAOmega5C07.c733 LibAOmega5C07.c734
theorem ok732 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨53526, (some 54600), 1, none⟩] c732 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨53526, (some 54600), 1, none⟩] 4 54063 LibAOmega5C07.c733 LibAOmega5C07.c734 (by decide) LibAOmega5C07.ok733 LibAOmega5C07.ok734

def c730 : RCert := RCert.splitP 4 53525 LibAOmega5C07.c731 c732
theorem ok730 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨53517, (some 54600), 1, none⟩] c730 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨53517, (some 54600), 1, none⟩] 4 53525 LibAOmega5C07.c731 c732 (by decide) LibAOmega5C07.ok731 ok732

def c724 : RCert := RCert.splitP 4 53516 c725 c730
theorem ok724 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54600), 1, none⟩] c724 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54600), 1, none⟩] 4 53516 c725 c730 (by decide) ok725 ok730

def c723 : RCert := RCert.splitP 4 54600 c724 LibAOmega5C07.c735
theorem ok723 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54607), 1, none⟩] c723 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54607), 1, none⟩] 4 54600 c724 LibAOmega5C07.c735 (by decide) ok724 LibAOmega5C07.ok735

def c740 : RCert := RCert.splitP 4 55156 LibAOmega5C07.c741 LibAOmega5C08.c742
theorem ok740 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55696), 1, none⟩] c740 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55696), 1, none⟩] 4 55156 LibAOmega5C07.c741 LibAOmega5C08.c742 (by decide) LibAOmega5C07.ok741 LibAOmega5C08.ok742

def c739 : RCert := RCert.splitP 4 55696 c740 LibAOmega5C08.c743
theorem ok739 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55699), 1, none⟩] c739 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55699), 1, none⟩] 4 55696 c740 LibAOmega5C08.c743 (by decide) ok740 LibAOmega5C08.ok743

def c746 : RCert := RCert.splitP 4 56246 LibAOmega5C08.c747 LibAOmega5C08.c748
theorem ok746 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨55710, (some 56782), 1, none⟩] c746 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨55710, (some 56782), 1, none⟩] 4 56246 LibAOmega5C08.c747 LibAOmega5C08.c748 (by decide) LibAOmega5C08.ok747 LibAOmega5C08.ok748

def c744 : RCert := RCert.splitP 4 55709 LibAOmega5C08.c745 c746
theorem ok744 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨55700, (some 56782), 1, none⟩] c744 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨55700, (some 56782), 1, none⟩] 4 55709 LibAOmega5C08.c745 c746 (by decide) LibAOmega5C08.ok745 ok746

def c738 : RCert := RCert.splitP 4 55699 c739 c744
theorem ok738 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 56782), 1, none⟩] c738 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 56782), 1, none⟩] 4 55699 c739 c744 (by decide) ok739 ok744

def c736 : RCert := RCert.splitP 4 54615 LibAOmega5C07.c737 c738
theorem ok736 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54608, (some 56782), 1, none⟩] c736 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨54608, (some 56782), 1, none⟩] 4 54615 LibAOmega5C07.c737 c738 (by decide) LibAOmega5C07.ok737 ok738

def c722 : RCert := RCert.splitP 4 54607 c723 c736
theorem ok722 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56782), 1, none⟩] c722 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56782), 1, none⟩] 4 54607 c723 c736 (by decide) ok723 ok736

def c721 : RCert := RCert.splitP 4 56782 c722 LibAOmega5C08.c749
theorem ok721 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56792), 1, none⟩] c721 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56792), 1, none⟩] 4 56782 c722 LibAOmega5C08.c749 (by decide) ok722 LibAOmega5C08.ok749

def c756 : RCert := RCert.splitP 4 57343 LibAOmega5C08.c757 LibAOmega5C08.c758
theorem ok756 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57880), 1, none⟩] c756 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57880), 1, none⟩] 4 57343 LibAOmega5C08.c757 LibAOmega5C08.c758 (by decide) LibAOmega5C08.ok757 LibAOmega5C08.ok758

def c755 : RCert := RCert.splitP 4 57880 c756 LibAOmega5C08.c759
theorem ok755 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57892), 1, none⟩] c755 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57892), 1, none⟩] 4 57880 c756 LibAOmega5C08.c759 (by decide) ok756 LibAOmega5C08.ok759

def c762 : RCert := RCert.splitP 4 58438 LibAOmega5C08.c763 LibAOmega5C08.c764
theorem ok762 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨57898, (some 58978), 1, none⟩] c762 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨57898, (some 58978), 1, none⟩] 4 58438 LibAOmega5C08.c763 LibAOmega5C08.c764 (by decide) LibAOmega5C08.ok763 LibAOmega5C08.ok764

def c760 : RCert := RCert.splitP 4 57897 LibAOmega5C08.c761 c762
theorem ok760 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨57893, (some 58978), 1, none⟩] c760 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨57893, (some 58978), 1, none⟩] 4 57897 LibAOmega5C08.c761 c762 (by decide) LibAOmega5C08.ok761 ok762

def c754 : RCert := RCert.splitP 4 57892 c755 c760
theorem ok754 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58978), 1, none⟩] c754 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58978), 1, none⟩] 4 57892 c755 c760 (by decide) ok755 ok760

def c753 : RCert := RCert.splitP 4 58978 c754 LibAOmega5C08.c765
theorem ok753 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58979), 1, none⟩] c753 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58979), 1, none⟩] 4 58978 c754 LibAOmega5C08.c765 (by decide) ok754 LibAOmega5C08.ok765

def c770 : RCert := RCert.splitP 4 59515 LibAOmega5C08.c771 LibAOmega5C08.c772
theorem ok770 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60040), 1, none⟩] c770 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60040), 1, none⟩] 4 59515 LibAOmega5C08.c771 LibAOmega5C08.c772 (by decide) LibAOmega5C08.ok771 LibAOmega5C08.ok772

def c769 : RCert := RCert.splitP 4 60040 c770 LibAOmega5C08.c773
theorem ok769 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60071), 1, none⟩] c769 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60071), 1, none⟩] 4 60040 c770 LibAOmega5C08.c773 (by decide) ok770 LibAOmega5C08.ok773

def c776 : RCert := RCert.splitP 4 60614 LibAOmega5C08.c777 LibAOmega5C09.c778
theorem ok776 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨60076, (some 61152), 1, none⟩] c776 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨60076, (some 61152), 1, none⟩] 4 60614 LibAOmega5C08.c777 LibAOmega5C09.c778 (by decide) LibAOmega5C08.ok777 LibAOmega5C09.ok778

def c774 : RCert := RCert.splitP 4 60075 LibAOmega5C08.c775 c776
theorem ok774 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨60072, (some 61152), 1, none⟩] c774 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨60072, (some 61152), 1, none⟩] 4 60075 LibAOmega5C08.c775 c776 (by decide) LibAOmega5C08.ok775 ok776

def c768 : RCert := RCert.splitP 4 60071 c769 c774
theorem ok768 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 61152), 1, none⟩] c768 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 61152), 1, none⟩] 4 60071 c769 c774 (by decide) ok769 ok774

def c766 : RCert := RCert.splitP 4 58989 LibAOmega5C08.c767 c768
theorem ok766 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58980, (some 61152), 1, none⟩] c766 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨58980, (some 61152), 1, none⟩] 4 58989 LibAOmega5C08.c767 c768 (by decide) LibAOmega5C08.ok767 ok768

def c752 : RCert := RCert.splitP 4 58979 c753 c766
theorem ok752 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 61152), 1, none⟩] c752 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 61152), 1, none⟩] 4 58979 c753 c766 (by decide) ok753 ok766

def c750 : RCert := RCert.splitP 4 56805 LibAOmega5C08.c751 c752
theorem ok750 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56793, (some 61152), 1, none⟩] c750 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨56793, (some 61152), 1, none⟩] 4 56805 LibAOmega5C08.c751 c752 (by decide) LibAOmega5C08.ok751 ok752

def c720 : RCert := RCert.splitP 4 56792 c721 c750
theorem ok720 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61152), 1, none⟩] c720 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61152), 1, none⟩] 4 56792 c721 c750 (by decide) ok721 ok750

def c719 : RCert := RCert.splitP 4 61152 c720 LibAOmega5C09.c779
theorem ok719 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61154), 1, none⟩] c719 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61154), 1, none⟩] 4 61152 c720 LibAOmega5C09.c779 (by decide) ok720 LibAOmega5C09.ok779

def c788 : RCert := RCert.splitP 4 61700 LibAOmega5C09.c789 LibAOmega5C09.c790
theorem ok788 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62232), 1, none⟩] c788 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62232), 1, none⟩] 4 61700 LibAOmega5C09.c789 LibAOmega5C09.c790 (by decide) LibAOmega5C09.ok789 LibAOmega5C09.ok790

def c787 : RCert := RCert.splitP 4 62232 c788 LibAOmega5C09.c791
theorem ok787 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62252), 1, none⟩] c787 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62252), 1, none⟩] 4 62232 c788 LibAOmega5C09.c791 (by decide) ok788 LibAOmega5C09.ok791

def c798 : RCert := RCert.splitP 4 63077 LibAOmega5C09.c799 LibAOmega5C09.c800
theorem ok798 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62818, (some 63336), 1, none⟩] c798 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62818, (some 63336), 1, none⟩] 4 63077 LibAOmega5C09.c799 LibAOmega5C09.c800 (by decide) LibAOmega5C09.ok799 LibAOmega5C09.ok800

def c796 : RCert := RCert.splitP 4 62817 LibAOmega5C09.c797 c798
theorem ok796 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62805, (some 63336), 1, none⟩] c796 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62805, (some 63336), 1, none⟩] 4 62817 LibAOmega5C09.c797 c798 (by decide) LibAOmega5C09.ok797 ok798

def c794 : RCert := RCert.splitP 4 62804 LibAOmega5C09.c795 c796
theorem ok794 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62272, (some 63336), 1, none⟩] c794 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62272, (some 63336), 1, none⟩] 4 62804 LibAOmega5C09.c795 c796 (by decide) LibAOmega5C09.ok795 ok796

def c792 : RCert := RCert.splitP 4 62271 LibAOmega5C09.c793 c794
theorem ok792 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62253, (some 63336), 1, none⟩] c792 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨62253, (some 63336), 1, none⟩] 4 62271 LibAOmega5C09.c793 c794 (by decide) LibAOmega5C09.ok793 ok794

def c786 : RCert := RCert.splitP 4 62252 c787 c792
theorem ok786 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63336), 1, none⟩] c786 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63336), 1, none⟩] 4 62252 c787 c792 (by decide) ok787 ok792

def c785 : RCert := RCert.splitP 4 63336 c786 LibAOmega5C09.c801
theorem ok785 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63344), 1, none⟩] c785 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63344), 1, none⟩] 4 63336 c786 LibAOmega5C09.c801 (by decide) ok786 LibAOmega5C09.ok801

def c808 : RCert := RCert.splitP 4 63604 LibAOmega5C09.c809 LibAOmega5C09.c810
theorem ok808 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63862), 1, none⟩] c808 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63862), 1, none⟩] 4 63604 LibAOmega5C09.c809 LibAOmega5C09.c810 (by decide) LibAOmega5C09.ok809 LibAOmega5C09.ok810

def c807 : RCert := RCert.splitP 4 63862 c808 LibAOmega5C09.c811
theorem ok807 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63889), 1, none⟩] c807 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63889), 1, none⟩] 4 63862 c808 LibAOmega5C09.c811 (by decide) ok808 LibAOmega5C09.ok811

def c814 : RCert := RCert.splitP 4 64166 LibAOmega5C09.c815 LibAOmega5C09.c816
theorem ok814 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63900, (some 64432), 1, none⟩] c814 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63900, (some 64432), 1, none⟩] 4 64166 LibAOmega5C09.c815 LibAOmega5C09.c816 (by decide) LibAOmega5C09.ok815 LibAOmega5C09.ok816

def c812 : RCert := RCert.splitP 4 63899 LibAOmega5C09.c813 c814
theorem ok812 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63890, (some 64432), 1, none⟩] c812 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63890, (some 64432), 1, none⟩] 4 63899 LibAOmega5C09.c813 c814 (by decide) LibAOmega5C09.ok813 ok814

def c806 : RCert := RCert.splitP 4 63889 c807 c812
theorem ok806 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64432), 1, none⟩] c806 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64432), 1, none⟩] 4 63889 c807 c812 (by decide) ok807 ok812

def c805 : RCert := RCert.splitP 4 64432 c806 LibAOmega5C09.c817
theorem ok805 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64433), 1, none⟩] c805 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64433), 1, none⟩] 4 64432 c806 LibAOmega5C09.c817 (by decide) ok806 LibAOmega5C09.ok817

def c822 : RCert := RCert.splitP 4 64703 LibAOmega5C09.c823 LibAOmega5C10.c824
theorem ok822 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64968), 1, none⟩] c822 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64968), 1, none⟩] 4 64703 LibAOmega5C09.c823 LibAOmega5C10.c824 (by decide) LibAOmega5C09.ok823 LibAOmega5C10.ok824

def c821 : RCert := RCert.splitP 4 64968 c822 LibAOmega5C10.c825
theorem ok821 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64979), 1, none⟩] c821 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64979), 1, none⟩] 4 64968 c822 LibAOmega5C10.c825 (by decide) ok822 LibAOmega5C10.ok825

def c832 : RCert := RCert.splitP 4 65393 LibAOmega5C10.c833 LibAOmega5C10.c834
theorem ok832 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65520), 1, none⟩] c832 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65520), 1, none⟩] 4 65393 LibAOmega5C10.c833 LibAOmega5C10.c834 (by decide) LibAOmega5C10.ok833 LibAOmega5C10.ok834

def c830 : RCert := RCert.splitP 4 65265 LibAOmega5C10.c831 c832
theorem ok830 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨65259, (some 65520), 1, none⟩] c830 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨65259, (some 65520), 1, none⟩] 4 65265 LibAOmega5C10.c831 c832 (by decide) LibAOmega5C10.ok831 ok832

def c828 : RCert := RCert.splitP 4 65258 LibAOmega5C10.c829 c830
theorem ok828 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65520), 1, none⟩] c828 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65520), 1, none⟩] 4 65258 LibAOmega5C10.c829 c830 (by decide) LibAOmega5C10.ok829 ok830

def c826 : RCert := RCert.splitP 4 64995 LibAOmega5C10.c827 c828
theorem ok826 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64980, (some 65520), 1, none⟩] c826 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64980, (some 65520), 1, none⟩] 4 64995 LibAOmega5C10.c827 c828 (by decide) LibAOmega5C10.ok827 ok828

def c820 : RCert := RCert.splitP 4 64979 c821 c826
theorem ok820 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 65520), 1, none⟩] c820 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 65520), 1, none⟩] 4 64979 c821 c826 (by decide) ok821 ok826

def c818 : RCert := RCert.splitP 4 64437 LibAOmega5C09.c819 c820
theorem ok818 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64434, (some 65520), 1, none⟩] c818 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨64434, (some 65520), 1, none⟩] 4 64437 LibAOmega5C09.c819 c820 (by decide) LibAOmega5C09.ok819 ok820

def c804 : RCert := RCert.splitP 4 64433 c805 c818
theorem ok804 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 65520), 1, none⟩] c804 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 65520), 1, none⟩] 4 64433 c805 c818 (by decide) ok805 ok818

def c802 : RCert := RCert.splitP 4 63345 LibAOmega5C09.c803 c804
theorem ok802 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63345, (some 65520), 1, none⟩] c802 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨63345, (some 65520), 1, none⟩] 4 63345 LibAOmega5C09.c803 c804 (by decide) LibAOmega5C09.ok803 ok804

def c784 : RCert := RCert.splitP 4 63344 c785 c802
theorem ok784 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65520), 1, none⟩] c784 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65520), 1, none⟩] 4 63344 c785 c802 (by decide) ok785 ok802

def c783 : RCert := RCert.splitP 4 65520 c784 LibAOmega5C10.c835
theorem ok783 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65522), 1, none⟩] c783 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65522), 1, none⟩] 4 65520 c784 LibAOmega5C10.c835 (by decide) ok784 LibAOmega5C10.ok835

def c782 : RCert := RCert.splitP 4 65522 c783 LibAOmega5C10.c836
theorem ok782 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 69876), 1, none⟩] c782 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 69876), 1, none⟩] 4 65522 c783 LibAOmega5C10.c836 (by decide) ok783 LibAOmega5C10.ok836

def c780 : RCert := RCert.splitP 4 61167 LibAOmega5C09.c781 c782
theorem ok780 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61155, (some 69876), 1, none⟩] c780 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨61155, (some 69876), 1, none⟩] 4 61167 LibAOmega5C09.c781 c782 (by decide) LibAOmega5C09.ok781 ok782

def c718 : RCert := RCert.splitP 4 61154 c719 c780
theorem ok718 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 69876), 1, none⟩] c718 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 69876), 1, none⟩] 4 61154 c719 c780 (by decide) ok719 ok780

def c716 : RCert := RCert.splitP 4 52431 LibAOmega5C07.c717 c718
theorem ok716 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52408, (some 69876), 1, none⟩] c716 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨52408, (some 69876), 1, none⟩] 4 52431 LibAOmega5C07.c717 c718 (by decide) LibAOmega5C07.ok717 ok718

def c642 : RCert := RCert.splitP 4 52407 c643 c716
theorem ok642 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69876), 1, none⟩] c642 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69876), 1, none⟩] 4 52407 c643 c716 (by decide) ok643 ok716

def c641 : RCert := RCert.splitP 4 69876 c642 LibAOmega5C10.c837
theorem ok641 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69877), 1, none⟩] c641 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69877), 1, none⟩] 4 69876 c642 LibAOmega5C10.c837 (by decide) ok642 LibAOmega5C10.ok837

def c640 : RCert := RCert.splitP 4 69877 c641 LibAOmega5C10.c838
theorem ok640 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, none, 1, none⟩] c640 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, none, 1, none⟩] 4 69877 c641 LibAOmega5C10.c838 (by decide) ok641 LibAOmega5C10.ok838

def c638 : RCert := RCert.splitP 4 34937 LibAOmega5C05.c639 c640
theorem ok638 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34934, none, 1, none⟩] c638 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨34934, none, 1, none⟩] 4 34937 LibAOmega5C05.c639 c640 (by decide) LibAOmega5C05.ok639 ok640

def c578 : RCert := RCert.splitP 4 34933 c579 c638
theorem ok578 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, none, 1, none⟩] c578 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, none, 1, none⟩] 4 34933 c579 c638 (by decide) ok579 ok638

def c576 : RCert := RCert.splitP 4 17465 LibAOmega5C03.c577 c578
theorem ok576 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17462, none, 1, none⟩] c576 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨17462, none, 1, none⟩] 4 17465 LibAOmega5C03.c577 c578 (by decide) LibAOmega5C03.ok577 ok578

def c562 : RCert := RCert.splitP 4 17461 c563 c576
theorem ok562 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, none, 1, none⟩] c562 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, none, 1, none⟩] 4 17461 c563 c576 (by decide) ok563 ok576

def c560 : RCert := RCert.splitP 4 8729 LibAOmega5C03.c561 c562
theorem ok560 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8726, none, 1, none⟩] c560 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨8726, none, 1, none⟩] 4 8729 LibAOmega5C03.c561 c562 (by decide) LibAOmega5C03.ok561 ok562

def c558 : RCert := RCert.splitP 4 8725 LibAOmega5C03.c559 c560
theorem ok558 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨4362, none, 1, none⟩] c558 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨4362, none, 1, none⟩] 4 8725 LibAOmega5C03.c559 c560 (by decide) LibAOmega5C03.ok559 ok560

def c556 : RCert := RCert.splitP 4 4361 LibAOmega5C03.c557 c558
theorem ok556 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨4358, none, 1, none⟩] c556 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨4358, none, 1, none⟩] 4 4361 LibAOmega5C03.c557 c558 (by decide) LibAOmega5C03.ok557 ok558

def c554 : RCert := RCert.splitP 4 4357 LibAOmega5C03.c555 c556
theorem ok554 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨2178, none, 1, none⟩] c554 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨2178, none, 1, none⟩] 4 4357 LibAOmega5C03.c555 c556 (by decide) LibAOmega5C03.ok555 ok556

def c552 : RCert := RCert.splitP 4 2177 LibAOmega5C03.c553 c554
theorem ok552 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨2174, none, 1, none⟩] c552 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨2174, none, 1, none⟩] 4 2177 LibAOmega5C03.c553 c554 (by decide) LibAOmega5C03.ok553 ok554

def c550 : RCert := RCert.splitP 4 2173 LibAOmega5C03.c551 c552
theorem ok550 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨1086, none, 1, none⟩] c550 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨1086, none, 1, none⟩] 4 2173 LibAOmega5C03.c551 c552 (by decide) LibAOmega5C03.ok551 ok552

def c548 : RCert := RCert.splitP 4 1085 LibAOmega5C03.c549 c550
theorem ok548 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨1082, none, 1, none⟩] c548 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨1082, none, 1, none⟩] 4 1085 LibAOmega5C03.c549 c550 (by decide) LibAOmega5C03.ok549 ok550

def c546 : RCert := RCert.splitP 4 1081 LibAOmega5C03.c547 c548
theorem ok546 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨540, none, 1, none⟩] c546 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨540, none, 1, none⟩] 4 1081 LibAOmega5C03.c547 c548 (by decide) LibAOmega5C03.ok547 ok548

def c544 : RCert := RCert.splitP 4 539 LibAOmega5C03.c545 c546
theorem ok544 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨526, none, 1, none⟩] c544 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨526, none, 1, none⟩] 4 539 LibAOmega5C03.c545 c546 (by decide) LibAOmega5C03.ok545 ok546

def c542 : RCert := RCert.splitP 4 525 LibAOmega5C03.c543 c544
theorem ok542 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨262, none, 1, none⟩] c542 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 8, none⟩, ⟨262, none, 1, none⟩] 4 525 LibAOmega5C03.c543 c544 (by decide) LibAOmega5C03.ok543 ok544

def c540 : RCert := RCert.splitE 3 7 LibAOmega5C03.c541 c542
theorem ok540 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 7, none⟩, ⟨262, none, 1, none⟩] c540 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 7, none⟩, ⟨262, none, 1, none⟩] 3 7 LibAOmega5C03.c541 c542 (by decide) LibAOmega5C03.ok541 ok542

def c538 : RCert := RCert.splitE 3 6 LibAOmega5C03.c539 c540
theorem ok538 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 6, none⟩, ⟨262, none, 1, none⟩] c538 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 6, none⟩, ⟨262, none, 1, none⟩] 3 6 LibAOmega5C03.c539 c540 (by decide) LibAOmega5C03.ok539 ok540

def c536 : RCert := RCert.splitE 3 5 LibAOmega5C03.c537 c538
theorem ok536 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 5, none⟩, ⟨262, none, 1, none⟩] c536 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 5, none⟩, ⟨262, none, 1, none⟩] 3 5 LibAOmega5C03.c537 c538 (by decide) LibAOmega5C03.ok537 ok538

def c534 : RCert := RCert.splitE 3 4 LibAOmega5C03.c535 c536
theorem ok534 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 4, none⟩, ⟨262, none, 1, none⟩] c534 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 4, none⟩, ⟨262, none, 1, none⟩] 3 4 LibAOmega5C03.c535 c536 (by decide) LibAOmega5C03.ok535 ok536

def c532 : RCert := RCert.splitE 3 3 LibAOmega5C03.c533 c534
theorem ok532 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 3, none⟩, ⟨262, none, 1, none⟩] c532 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 3, none⟩, ⟨262, none, 1, none⟩] 3 3 LibAOmega5C03.c533 c534 (by decide) LibAOmega5C03.ok533 ok534

def c530 : RCert := RCert.splitE 3 2 LibAOmega5C03.c531 c532
theorem ok530 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 2, none⟩, ⟨262, none, 1, none⟩] c530 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 2, none⟩, ⟨262, none, 1, none⟩] 3 2 LibAOmega5C03.c531 c532 (by decide) LibAOmega5C03.ok531 ok532

def c528 : RCert := RCert.splitE 3 1 LibAOmega5C03.c529 c530
theorem ok528 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 1, none⟩, ⟨262, none, 1, none⟩] c528 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 1, none⟩, ⟨262, none, 1, none⟩] 3 1 LibAOmega5C03.c529 c530 (by decide) LibAOmega5C03.ok529 ok530

def c526 : RCert := RCert.splitP 4 261 LibAOmega5C03.c527 c528
theorem ok526 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 1, none⟩, ⟨257, none, 1, none⟩] c526 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 1, none⟩, ⟨257, none, 1, none⟩] 4 261 LibAOmega5C03.c527 c528 (by decide) LibAOmega5C03.ok527 ok528

def c525 : RCert := RCert.tight 3 c526
theorem ok525 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] c525 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨256, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 3 c526 (by decide) ok526

def c523 : RCert := RCert.splitP 3 255 LibAOmega5C03.c524 c525
theorem ok523 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨254, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] c523 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨254, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 3 255 LibAOmega5C03.c524 c525 (by decide) LibAOmega5C03.ok524 ok525

def c521 : RCert := RCert.splitP 3 253 LibAOmega5C03.c522 c523
theorem ok521 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] c521 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 3 253 LibAOmega5C03.c522 c523 (by decide) LibAOmega5C03.ok522 ok523

def c876 : RCert := RCert.splitP 4 7083 LibAOmega5C10.c877 LibAOmega5C10.c878
theorem ok876 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7620), 1, none⟩] c876 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7620), 1, none⟩] 4 7083 LibAOmega5C10.c877 LibAOmega5C10.c878 (by decide) LibAOmega5C10.ok877 LibAOmega5C10.ok878

def c875 : RCert := RCert.splitP 4 7620 c876 LibAOmega5C10.c879
theorem ok875 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7632), 1, none⟩] c875 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7632), 1, none⟩] 4 7620 c876 LibAOmega5C10.c879 (by decide) ok876 LibAOmega5C10.ok879

def c882 : RCert := RCert.splitP 4 8178 LibAOmega5C10.c883 LibAOmega5C10.c884
theorem ok882 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7638, (some 8718), 1, none⟩] c882 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7638, (some 8718), 1, none⟩] 4 8178 LibAOmega5C10.c883 LibAOmega5C10.c884 (by decide) LibAOmega5C10.ok883 LibAOmega5C10.ok884

def c880 : RCert := RCert.splitP 4 7637 LibAOmega5C10.c881 c882
theorem ok880 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7633, (some 8718), 1, none⟩] c880 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7633, (some 8718), 1, none⟩] 4 7637 LibAOmega5C10.c881 c882 (by decide) LibAOmega5C10.ok881 ok882

def c874 : RCert := RCert.splitP 4 7632 c875 c880
theorem ok874 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 8718), 1, none⟩] c874 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 8718), 1, none⟩] 4 7632 c875 c880 (by decide) ok875 ok880

def c872 : RCert := RCert.splitP 4 6545 LibAOmega5C10.c873 c874
theorem ok872 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6541, (some 8718), 1, none⟩] c872 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6541, (some 8718), 1, none⟩] 4 6545 LibAOmega5C10.c873 c874 (by decide) LibAOmega5C10.ok873 ok874

def c870 : RCert := RCert.splitP 4 6540 LibAOmega5C10.c871 c872
theorem ok870 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8718), 1, none⟩] c870 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8718), 1, none⟩] 4 6540 LibAOmega5C10.c871 c872 (by decide) LibAOmega5C10.ok871 ok872

def c869 : RCert := RCert.splitP 4 8718 c870 LibAOmega5C10.c885
theorem ok869 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8725), 1, none⟩] c869 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8725), 1, none⟩] 4 8718 c870 LibAOmega5C10.c885 (by decide) ok870 LibAOmega5C10.ok885

def c895 : RCert := RCert.splitP 4 9270 LibAOmega5C10.c896 LibAOmega5C10.c897
theorem ok895 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 9810), 1, none⟩] c895 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 9810), 1, none⟩] 4 9270 LibAOmega5C10.c896 LibAOmega5C10.c897 (by decide) LibAOmega5C10.ok896 LibAOmega5C10.ok897

def c894 : RCert := RCert.splitP 4 9810 c895 LibAOmega5C10.c898
theorem ok894 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10890), 1, none⟩] c894 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10890), 1, none⟩] 4 9810 c895 LibAOmega5C10.c898 (by decide) ok895 LibAOmega5C10.ok898

def c893 : RCert := RCert.splitP 4 10890 c894 LibAOmega5C10.c899
theorem ok893 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10896), 1, none⟩] c893 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10896), 1, none⟩] 4 10890 c894 LibAOmega5C10.c899 (by decide) ok894 LibAOmega5C10.ok899

def c892 : RCert := RCert.splitP 4 10896 c893 LibAOmega5C10.c900
theorem ok892 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13062), 1, none⟩] c892 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13062), 1, none⟩] 4 10896 c893 LibAOmega5C10.c900 (by decide) ok893 LibAOmega5C10.ok900

def c891 : RCert := RCert.splitP 4 13062 c892 LibAOmega5C10.c901
theorem ok891 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13089), 1, none⟩] c891 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13089), 1, none⟩] 4 13062 c892 LibAOmega5C10.c901 (by decide) ok892 LibAOmega5C10.ok901

def c890 : RCert := RCert.splitP 4 13089 c891 LibAOmega5C10.c902
theorem ok890 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17448), 1, none⟩] c890 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17448), 1, none⟩] 4 13089 c891 LibAOmega5C10.c902 (by decide) ok891 LibAOmega5C10.ok902

def c889 : RCert := RCert.splitP 4 17448 c890 LibAOmega5C10.c903
theorem ok889 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17461), 1, none⟩] c889 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17461), 1, none⟩] 4 17448 c890 LibAOmega5C10.c903 (by decide) ok890 LibAOmega5C10.ok903

def c888 : RCert := RCert.splitP 4 17461 c889 LibAOmega5C10.c904
theorem ok888 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, none, 1, none⟩] c888 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, none, 1, none⟩] 4 17461 c889 LibAOmega5C10.c904 (by decide) ok889 LibAOmega5C10.ok904

def c886 : RCert := RCert.splitP 4 8729 LibAOmega5C10.c887 c888
theorem ok886 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8726, none, 1, none⟩] c886 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8726, none, 1, none⟩] 4 8729 LibAOmega5C10.c887 c888 (by decide) LibAOmega5C10.ok887 ok888

def c868 : RCert := RCert.splitP 4 8725 c869 c886
theorem ok868 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, none, 1, none⟩] c868 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, none, 1, none⟩] 4 8725 c869 c886 (by decide) ok869 ok886

def c866 : RCert := RCert.splitP 4 4361 LibAOmega5C10.c867 c868
theorem ok866 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4358, none, 1, none⟩] c866 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4358, none, 1, none⟩] 4 4361 LibAOmega5C10.c867 c868 (by decide) LibAOmega5C10.ok867 ok868

def c864 : RCert := RCert.splitP 4 4357 LibAOmega5C10.c865 c866
theorem ok864 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2178, none, 1, none⟩] c864 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2178, none, 1, none⟩] 4 4357 LibAOmega5C10.c865 c866 (by decide) LibAOmega5C10.ok865 ok866

def c862 : RCert := RCert.splitP 4 2177 LibAOmega5C10.c863 c864
theorem ok862 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2174, none, 1, none⟩] c862 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2174, none, 1, none⟩] 4 2177 LibAOmega5C10.c863 c864 (by decide) LibAOmega5C10.ok863 ok864

def c860 : RCert := RCert.splitP 4 2173 LibAOmega5C10.c861 c862
theorem ok860 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1086, none, 1, none⟩] c860 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1086, none, 1, none⟩] 4 2173 LibAOmega5C10.c861 c862 (by decide) LibAOmega5C10.ok861 ok862

def c858 : RCert := RCert.splitP 4 1085 LibAOmega5C10.c859 c860
theorem ok858 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1082, none, 1, none⟩] c858 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1082, none, 1, none⟩] 4 1085 LibAOmega5C10.c859 c860 (by decide) LibAOmega5C10.ok859 ok860

def c856 : RCert := RCert.splitP 4 1081 LibAOmega5C10.c857 c858
theorem ok856 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨540, none, 1, none⟩] c856 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨540, none, 1, none⟩] 4 1081 LibAOmega5C10.c857 c858 (by decide) LibAOmega5C10.ok857 ok858

def c854 : RCert := RCert.splitP 4 539 LibAOmega5C10.c855 c856
theorem ok854 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨538, none, 1, none⟩] c854 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨538, none, 1, none⟩] 4 539 LibAOmega5C10.c855 c856 (by decide) LibAOmega5C10.ok855 ok856

def c852 : RCert := RCert.splitP 4 537 LibAOmega5C10.c853 c854
theorem ok852 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] c852 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 4 537 LibAOmega5C10.c853 c854 (by decide) LibAOmega5C10.ok853 ok854

def c935 : RCert := RCert.splitP 4 7083 LibAOmega5C10.c936 LibAOmega5C10.c937
theorem ok935 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7620), 1, none⟩] c935 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7620), 1, none⟩] 4 7083 LibAOmega5C10.c936 LibAOmega5C10.c937 (by decide) LibAOmega5C10.ok936 LibAOmega5C10.ok937

def c934 : RCert := RCert.splitP 4 7620 c935 LibAOmega5C10.c938
theorem ok934 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7632), 1, none⟩] c934 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7632), 1, none⟩] 4 7620 c935 LibAOmega5C10.c938 (by decide) ok935 LibAOmega5C10.ok938

def c941 : RCert := RCert.splitP 4 8178 LibAOmega5C10.c942 LibAOmega5C10.c943
theorem ok941 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨7638, (some 8718), 1, none⟩] c941 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨7638, (some 8718), 1, none⟩] 4 8178 LibAOmega5C10.c942 LibAOmega5C10.c943 (by decide) LibAOmega5C10.ok942 LibAOmega5C10.ok943

def c939 : RCert := RCert.splitP 4 7637 LibAOmega5C10.c940 c941
theorem ok939 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨7633, (some 8718), 1, none⟩] c939 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨7633, (some 8718), 1, none⟩] 4 7637 LibAOmega5C10.c940 c941 (by decide) LibAOmega5C10.ok940 ok941

def c933 : RCert := RCert.splitP 4 7632 c934 c939
theorem ok933 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 8718), 1, none⟩] c933 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 8718), 1, none⟩] 4 7632 c934 c939 (by decide) ok934 ok939

def c931 : RCert := RCert.splitP 4 6545 LibAOmega5C10.c932 c933
theorem ok931 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6541, (some 8718), 1, none⟩] c931 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨6541, (some 8718), 1, none⟩] 4 6545 LibAOmega5C10.c932 c933 (by decide) LibAOmega5C10.ok932 ok933

def c929 : RCert := RCert.splitP 4 6540 LibAOmega5C10.c930 c931
theorem ok929 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8718), 1, none⟩] c929 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8718), 1, none⟩] 4 6540 LibAOmega5C10.c930 c931 (by decide) LibAOmega5C10.ok930 ok931

def c928 : RCert := RCert.splitP 4 8718 c929 LibAOmega5C10.c944
theorem ok928 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8725), 1, none⟩] c928 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8725), 1, none⟩] 4 8718 c929 LibAOmega5C10.c944 (by decide) ok929 LibAOmega5C10.ok944

def c954 : RCert := RCert.splitP 4 9270 LibAOmega5C11.c955 LibAOmega5C11.c956
theorem ok954 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 9810), 1, none⟩] c954 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 9810), 1, none⟩] 4 9270 LibAOmega5C11.c955 LibAOmega5C11.c956 (by decide) LibAOmega5C11.ok955 LibAOmega5C11.ok956

def c953 : RCert := RCert.splitP 4 9810 c954 LibAOmega5C11.c957
theorem ok953 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10890), 1, none⟩] c953 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10890), 1, none⟩] 4 9810 c954 LibAOmega5C11.c957 (by decide) ok954 LibAOmega5C11.ok957

def c952 : RCert := RCert.splitP 4 10890 c953 LibAOmega5C11.c958
theorem ok952 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10896), 1, none⟩] c952 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10896), 1, none⟩] 4 10890 c953 LibAOmega5C11.c958 (by decide) ok953 LibAOmega5C11.ok958

def c951 : RCert := RCert.splitP 4 10896 c952 LibAOmega5C11.c959
theorem ok951 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13062), 1, none⟩] c951 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13062), 1, none⟩] 4 10896 c952 LibAOmega5C11.c959 (by decide) ok952 LibAOmega5C11.ok959

def c950 : RCert := RCert.splitP 4 13062 c951 LibAOmega5C11.c960
theorem ok950 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13089), 1, none⟩] c950 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13089), 1, none⟩] 4 13062 c951 LibAOmega5C11.c960 (by decide) ok951 LibAOmega5C11.ok960

def c949 : RCert := RCert.splitP 4 13089 c950 LibAOmega5C11.c961
theorem ok949 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] c949 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] 4 13089 c950 LibAOmega5C11.c961 (by decide) ok950 LibAOmega5C11.ok961

def c948 : RCert := RCert.splitP 4 17448 c949 LibAOmega5C11.c962
theorem ok948 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] c948 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] 4 17448 c949 LibAOmega5C11.c962 (by decide) ok949 LibAOmega5C11.ok962

def c947 : RCert := RCert.splitP 4 17461 c948 LibAOmega5C11.c963
theorem ok947 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, none, 1, none⟩] c947 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, none, 1, none⟩] 4 17461 c948 LibAOmega5C11.c963 (by decide) ok948 LibAOmega5C11.ok963

def c945 : RCert := RCert.splitP 4 8729 LibAOmega5C10.c946 c947
theorem ok945 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8726, none, 1, none⟩] c945 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨8726, none, 1, none⟩] 4 8729 LibAOmega5C10.c946 c947 (by decide) LibAOmega5C10.ok946 ok947

def c927 : RCert := RCert.splitP 4 8725 c928 c945
theorem ok927 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, none, 1, none⟩] c927 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, none, 1, none⟩] 4 8725 c928 c945 (by decide) ok928 ok945

def c925 : RCert := RCert.splitP 4 4361 LibAOmega5C10.c926 c927
theorem ok925 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4358, none, 1, none⟩] c925 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨4358, none, 1, none⟩] 4 4361 LibAOmega5C10.c926 c927 (by decide) LibAOmega5C10.ok926 ok927

def c923 : RCert := RCert.splitP 4 4357 LibAOmega5C10.c924 c925
theorem ok923 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨2178, none, 1, none⟩] c923 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨2178, none, 1, none⟩] 4 4357 LibAOmega5C10.c924 c925 (by decide) LibAOmega5C10.ok924 ok925

def c921 : RCert := RCert.splitP 4 2177 LibAOmega5C10.c922 c923
theorem ok921 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨2174, none, 1, none⟩] c921 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨2174, none, 1, none⟩] 4 2177 LibAOmega5C10.c922 c923 (by decide) LibAOmega5C10.ok922 ok923

def c919 : RCert := RCert.splitP 4 2173 LibAOmega5C10.c920 c921
theorem ok919 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨1086, none, 1, none⟩] c919 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨1086, none, 1, none⟩] 4 2173 LibAOmega5C10.c920 c921 (by decide) LibAOmega5C10.ok920 ok921

def c917 : RCert := RCert.splitP 4 1085 LibAOmega5C10.c918 c919
theorem ok917 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨1082, none, 1, none⟩] c917 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨1082, none, 1, none⟩] 4 1085 LibAOmega5C10.c918 c919 (by decide) LibAOmega5C10.ok918 ok919

def c915 : RCert := RCert.splitP 4 1081 LibAOmega5C10.c916 c917
theorem ok915 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨540, none, 1, none⟩] c915 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨540, none, 1, none⟩] 4 1081 LibAOmega5C10.c916 c917 (by decide) LibAOmega5C10.ok916 ok917

def c913 : RCert := RCert.splitP 4 539 LibAOmega5C10.c914 c915
theorem ok913 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨538, none, 1, none⟩] c913 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨538, none, 1, none⟩] 4 539 LibAOmega5C10.c914 c915 (by decide) LibAOmega5C10.ok914 ok915

def c911 : RCert := RCert.splitP 4 537 LibAOmega5C10.c912 c913
theorem ok911 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨268, none, 1, none⟩] c911 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 8, none⟩, ⟨268, none, 1, none⟩] 4 537 LibAOmega5C10.c912 c913 (by decide) LibAOmega5C10.ok912 ok913

def c909 : RCert := RCert.splitE 3 7 LibAOmega5C10.c910 c911
theorem ok909 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 7, none⟩, ⟨268, none, 1, none⟩] c909 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 7, none⟩, ⟨268, none, 1, none⟩] 3 7 LibAOmega5C10.c910 c911 (by decide) LibAOmega5C10.ok910 ok911

def c907 : RCert := RCert.splitE 3 6 LibAOmega5C10.c908 c909
theorem ok907 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] c907 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 3 6 LibAOmega5C10.c908 c909 (by decide) LibAOmega5C10.ok908 ok909

def c905 : RCert := RCert.splitE 3 5 LibAOmega5C10.c906 c907
theorem ok905 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 5, none⟩, ⟨268, none, 1, none⟩] c905 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 5, none⟩, ⟨268, none, 1, none⟩] 3 5 LibAOmega5C10.c906 c907 (by decide) LibAOmega5C10.ok906 ok907

def c851 : RCert := RCert.splitE 3 4 c852 c905
theorem ok851 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] c851 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 3 4 c852 c905 (by decide) ok852 ok905

def c849 : RCert := RCert.splitE 3 3 LibAOmega5C10.c850 c851
theorem ok849 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 3, none⟩, ⟨268, none, 1, none⟩] c849 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 3, none⟩, ⟨268, none, 1, none⟩] 3 3 LibAOmega5C10.c850 c851 (by decide) LibAOmega5C10.ok850 ok851

def c847 : RCert := RCert.splitE 3 2 LibAOmega5C10.c848 c849
theorem ok847 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] c847 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 3 2 LibAOmega5C10.c848 c849 (by decide) LibAOmega5C10.ok848 ok849

def c845 : RCert := RCert.splitE 3 1 LibAOmega5C10.c846 c847
theorem ok845 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] c845 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] 3 1 LibAOmega5C10.c846 c847 (by decide) LibAOmega5C10.ok846 ok847

def c843 : RCert := RCert.splitP 4 267 LibAOmega5C10.c844 c845
theorem ok843 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 1, none⟩, ⟨263, none, 1, none⟩] c843 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 1, none⟩, ⟨263, none, 1, none⟩] 4 267 LibAOmega5C10.c844 c845 (by decide) LibAOmega5C10.ok844 ok845

def c842 : RCert := RCert.tight 3 c843
theorem ok842 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] c842 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨262, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] 3 c843 (by decide) ok843

def c840 : RCert := RCert.splitP 3 261 LibAOmega5C10.c841 c842
theorem ok840 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨257, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] c840 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨257, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] 3 261 LibAOmega5C10.c841 c842 (by decide) LibAOmega5C10.ok841 ok842

def c839 : RCert := RCert.tight 3 c840
theorem ok839 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨257, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] c839 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨257, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] 3 c840 (by decide) ok840

def c520 : RCert := RCert.splitP 3 256 c521 c839
theorem ok520 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] c520 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] 3 256 c521 c839 (by decide) ok521 ok839

def c519 : RCert := RCert.splitP 3 262 c520 LibAOmega5C11.c964
theorem ok519 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 266), 1, none⟩, ⟨256, none, 1, none⟩] c519 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 266), 1, none⟩, ⟨256, none, 1, none⟩] 3 262 c520 LibAOmega5C11.c964 (by decide) ok520 LibAOmega5C11.ok964

def c988 : RCert := RCert.splitP 4 4405 LibAOmega5C11.c989 LibAOmega5C11.c990
theorem ok988 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, none, 1, none⟩] c988 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, none, 1, none⟩] 4 4405 LibAOmega5C11.c989 LibAOmega5C11.c990 (by decide) LibAOmega5C11.ok989 LibAOmega5C11.ok990

def c986 : RCert := RCert.splitP 4 2201 LibAOmega5C11.c987 c988
theorem ok986 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, none, 1, none⟩] c986 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, none, 1, none⟩] 4 2201 LibAOmega5C11.c987 c988 (by decide) LibAOmega5C11.ok987 ok988

def c984 : RCert := RCert.splitP 4 2193 LibAOmega5C11.c985 c986
theorem ok984 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, none, 1, none⟩] c984 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, none, 1, none⟩] 4 2193 LibAOmega5C11.c985 c986 (by decide) LibAOmega5C11.ok985 ok986

def c982 : RCert := RCert.splitP 4 1095 LibAOmega5C11.c983 c984
theorem ok982 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, none, 1, none⟩] c982 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, none, 1, none⟩] 4 1095 LibAOmega5C11.c983 c984 (by decide) LibAOmega5C11.ok983 ok984

def c980 : RCert := RCert.splitP 4 1093 LibAOmega5C11.c981 c982
theorem ok980 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, none, 1, none⟩] c980 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, none, 1, none⟩] 4 1093 LibAOmega5C11.c981 c982 (by decide) LibAOmega5C11.ok981 ok982

def c978 : RCert := RCert.splitP 4 545 LibAOmega5C11.c979 c980
theorem ok978 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, none, 1, none⟩] c978 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, none, 1, none⟩] 4 545 LibAOmega5C11.c979 c980 (by decide) LibAOmega5C11.ok979 ok980

def c976 : RCert := RCert.splitP 4 541 LibAOmega5C11.c977 c978
theorem ok976 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] c976 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 4 541 LibAOmega5C11.c977 c978 (by decide) LibAOmega5C11.ok977 ok978

def c1015 : RCert := RCert.splitP 4 4405 LibAOmega5C11.c1016 LibAOmega5C11.c1017
theorem ok1015 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, none, 1, none⟩] c1015 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, none, 1, none⟩] 4 4405 LibAOmega5C11.c1016 LibAOmega5C11.c1017 (by decide) LibAOmega5C11.ok1016 LibAOmega5C11.ok1017

def c1013 : RCert := RCert.splitP 4 2201 LibAOmega5C11.c1014 c1015
theorem ok1013 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, none, 1, none⟩] c1013 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, none, 1, none⟩] 4 2201 LibAOmega5C11.c1014 c1015 (by decide) LibAOmega5C11.ok1014 ok1015

def c1011 : RCert := RCert.splitP 4 2193 LibAOmega5C11.c1012 c1013
theorem ok1011 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, none, 1, none⟩] c1011 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, none, 1, none⟩] 4 2193 LibAOmega5C11.c1012 c1013 (by decide) LibAOmega5C11.ok1012 ok1013

def c1009 : RCert := RCert.splitP 4 1095 LibAOmega5C11.c1010 c1011
theorem ok1009 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, none, 1, none⟩] c1009 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, none, 1, none⟩] 4 1095 LibAOmega5C11.c1010 c1011 (by decide) LibAOmega5C11.ok1010 ok1011

def c1007 : RCert := RCert.splitP 4 1093 LibAOmega5C11.c1008 c1009
theorem ok1007 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨546, none, 1, none⟩] c1007 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨546, none, 1, none⟩] 4 1093 LibAOmega5C11.c1008 c1009 (by decide) LibAOmega5C11.ok1008 ok1009

def c1005 : RCert := RCert.splitP 4 545 LibAOmega5C11.c1006 c1007
theorem ok1005 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨542, none, 1, none⟩] c1005 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨542, none, 1, none⟩] 4 545 LibAOmega5C11.c1006 c1007 (by decide) LibAOmega5C11.ok1006 ok1007

def c1003 : RCert := RCert.splitP 4 541 LibAOmega5C11.c1004 c1005
theorem ok1003 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨270, none, 1, none⟩] c1003 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 8, none⟩, ⟨270, none, 1, none⟩] 4 541 LibAOmega5C11.c1004 c1005 (by decide) LibAOmega5C11.ok1004 ok1005

def c1001 : RCert := RCert.splitE 3 7 LibAOmega5C11.c1002 c1003
theorem ok1001 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 7, none⟩, ⟨270, none, 1, none⟩] c1001 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 7, none⟩, ⟨270, none, 1, none⟩] 3 7 LibAOmega5C11.c1002 c1003 (by decide) LibAOmega5C11.ok1002 ok1003

def c999 : RCert := RCert.splitE 3 6 LibAOmega5C11.c1000 c1001
theorem ok999 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] c999 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 3 6 LibAOmega5C11.c1000 c1001 (by decide) LibAOmega5C11.ok1000 ok1001

def c997 : RCert := RCert.splitE 3 5 LibAOmega5C11.c998 c999
theorem ok997 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 5, none⟩, ⟨270, none, 1, none⟩] c997 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 5, none⟩, ⟨270, none, 1, none⟩] 3 5 LibAOmega5C11.c998 c999 (by decide) LibAOmega5C11.ok998 ok999

def c995 : RCert := RCert.splitE 3 4 LibAOmega5C11.c996 c997
theorem ok995 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] c995 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 3 4 LibAOmega5C11.c996 c997 (by decide) LibAOmega5C11.ok996 ok997

def c993 : RCert := RCert.splitE 3 3 LibAOmega5C11.c994 c995
theorem ok993 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 3, none⟩, ⟨270, none, 1, none⟩] c993 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 3, none⟩, ⟨270, none, 1, none⟩] 3 3 LibAOmega5C11.c994 c995 (by decide) LibAOmega5C11.ok994 ok995

def c991 : RCert := RCert.splitE 3 2 LibAOmega5C11.c992 c993
theorem ok991 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] c991 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 3 2 LibAOmega5C11.c992 c993 (by decide) LibAOmega5C11.ok992 ok993

def c975 : RCert := RCert.splitE 3 1 c976 c991
theorem ok975 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] c975 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 3 1 c976 c991 (by decide) ok976 ok991

def c974 : RCert := RCert.splitP 3 268 c975 LibAOmega5C11.c1018
theorem ok974 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 269), 1, none⟩, ⟨270, none, 1, none⟩] c974 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 269), 1, none⟩, ⟨270, none, 1, none⟩] 3 268 c975 LibAOmega5C11.c1018 (by decide) ok975 LibAOmega5C11.ok1018

def c1048 : RCert := RCert.splitP 4 4473 LibAOmega5C11.c1049 LibAOmega5C11.c1050
theorem ok1048 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, none, 1, none⟩] c1048 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, none, 1, none⟩] 4 4473 LibAOmega5C11.c1049 LibAOmega5C11.c1050 (by decide) LibAOmega5C11.ok1049 LibAOmega5C11.ok1050

def c1046 : RCert := RCert.splitP 4 2235 LibAOmega5C11.c1047 c1048
theorem ok1046 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, none, 1, none⟩] c1046 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, none, 1, none⟩] 4 2235 LibAOmega5C11.c1047 c1048 (by decide) LibAOmega5C11.ok1047 ok1048

def c1044 : RCert := RCert.splitP 4 2233 LibAOmega5C11.c1045 c1046
theorem ok1044 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, none, 1, none⟩] c1044 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, none, 1, none⟩] 4 2233 LibAOmega5C11.c1045 c1046 (by decide) LibAOmega5C11.ok1045 ok1046

def c1042 : RCert := RCert.splitP 4 1115 LibAOmega5C11.c1043 c1044
theorem ok1042 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, none, 1, none⟩] c1042 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, none, 1, none⟩] 4 1115 LibAOmega5C11.c1043 c1044 (by decide) LibAOmega5C11.ok1043 ok1044

def c1040 : RCert := RCert.splitP 4 1113 LibAOmega5C11.c1041 c1042
theorem ok1040 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨556, none, 1, none⟩] c1040 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨556, none, 1, none⟩] 4 1113 LibAOmega5C11.c1041 c1042 (by decide) LibAOmega5C11.ok1041 ok1042

def c1038 : RCert := RCert.splitP 4 555 LibAOmega5C11.c1039 c1040
theorem ok1038 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨554, none, 1, none⟩] c1038 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨554, none, 1, none⟩] 4 555 LibAOmega5C11.c1039 c1040 (by decide) LibAOmega5C11.ok1039 ok1040

def c1036 : RCert := RCert.splitP 4 553 LibAOmega5C11.c1037 c1038
theorem ok1036 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨276, none, 1, none⟩] c1036 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 8, none⟩, ⟨276, none, 1, none⟩] 4 553 LibAOmega5C11.c1037 c1038 (by decide) LibAOmega5C11.ok1037 ok1038

def c1034 : RCert := RCert.splitE 3 7 LibAOmega5C11.c1035 c1036
theorem ok1034 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 7, none⟩, ⟨276, none, 1, none⟩] c1034 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 7, none⟩, ⟨276, none, 1, none⟩] 3 7 LibAOmega5C11.c1035 c1036 (by decide) LibAOmega5C11.ok1035 ok1036

def c1032 : RCert := RCert.splitE 3 6 LibAOmega5C11.c1033 c1034
theorem ok1032 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] c1032 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 3 6 LibAOmega5C11.c1033 c1034 (by decide) LibAOmega5C11.ok1033 ok1034

def c1030 : RCert := RCert.splitE 3 5 LibAOmega5C11.c1031 c1032
theorem ok1030 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 5, none⟩, ⟨276, none, 1, none⟩] c1030 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 5, none⟩, ⟨276, none, 1, none⟩] 3 5 LibAOmega5C11.c1031 c1032 (by decide) LibAOmega5C11.ok1031 ok1032

def c1028 : RCert := RCert.splitE 3 4 LibAOmega5C11.c1029 c1030
theorem ok1028 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] c1028 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 3 4 LibAOmega5C11.c1029 c1030 (by decide) LibAOmega5C11.ok1029 ok1030

def c1026 : RCert := RCert.splitE 3 3 LibAOmega5C11.c1027 c1028
theorem ok1026 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 3, none⟩, ⟨276, none, 1, none⟩] c1026 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 3, none⟩, ⟨276, none, 1, none⟩] 3 3 LibAOmega5C11.c1027 c1028 (by decide) LibAOmega5C11.ok1027 ok1028

def c1024 : RCert := RCert.splitE 3 2 LibAOmega5C11.c1025 c1026
theorem ok1024 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] c1024 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 3 2 LibAOmega5C11.c1025 c1026 (by decide) LibAOmega5C11.ok1025 ok1026

def c1022 : RCert := RCert.splitE 3 1 LibAOmega5C11.c1023 c1024
theorem ok1022 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] c1022 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] 3 1 LibAOmega5C11.c1023 c1024 (by decide) LibAOmega5C11.ok1023 ok1024

def c1020 : RCert := RCert.splitP 4 275 LibAOmega5C11.c1021 c1022
theorem ok1020 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 1, none⟩, ⟨271, none, 1, none⟩] c1020 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 1, none⟩, ⟨271, none, 1, none⟩] 4 275 LibAOmega5C11.c1021 c1022 (by decide) LibAOmega5C11.ok1021 ok1022

def c1019 : RCert := RCert.tight 3 c1020
theorem ok1019 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] c1019 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨270, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] 3 c1020 (by decide) ok1020

def c973 : RCert := RCert.splitP 3 269 c974 c1019
theorem ok973 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] c973 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] 3 269 c974 c1019 (by decide) ok974 ok1019

def c972 : RCert := RCert.splitP 3 270 c973 LibAOmega5C11.c1051
theorem ok972 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 275), 1, none⟩, ⟨270, none, 1, none⟩] c972 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 275), 1, none⟩, ⟨270, none, 1, none⟩] 3 270 c973 LibAOmega5C11.c1051 (by decide) ok973 LibAOmega5C11.ok1051

def c1063 : RCert := RCert.splitE 3 4 LibAOmega5C11.c1064 LibAOmega5C11.c1065
theorem ok1063 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 4, none⟩, ⟨280, none, 1, none⟩] c1063 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 4, none⟩, ⟨280, none, 1, none⟩] 3 4 LibAOmega5C11.c1064 LibAOmega5C11.c1065 (by decide) LibAOmega5C11.ok1064 LibAOmega5C11.ok1065

def c1061 : RCert := RCert.splitE 3 3 LibAOmega5C11.c1062 c1063
theorem ok1061 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 3, none⟩, ⟨280, none, 1, none⟩] c1061 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 3, none⟩, ⟨280, none, 1, none⟩] 3 3 LibAOmega5C11.c1062 c1063 (by decide) LibAOmega5C11.ok1062 ok1063

def c1059 : RCert := RCert.splitE 3 2 LibAOmega5C11.c1060 c1061
theorem ok1059 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 2, none⟩, ⟨280, none, 1, none⟩] c1059 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 2, none⟩, ⟨280, none, 1, none⟩] 3 2 LibAOmega5C11.c1060 c1061 (by decide) LibAOmega5C11.ok1060 ok1061

def c1057 : RCert := RCert.splitE 3 1 LibAOmega5C11.c1058 c1059
theorem ok1057 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 1, none⟩, ⟨280, none, 1, none⟩] c1057 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 276), 1, none⟩, ⟨280, none, 1, none⟩] 3 1 LibAOmega5C11.c1058 c1059 (by decide) LibAOmega5C11.ok1058 ok1059

def c1056 : RCert := RCert.splitP 3 276 c1057 LibAOmega5C11.c1066
theorem ok1056 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 279), 1, none⟩, ⟨280, none, 1, none⟩] c1056 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 279), 1, none⟩, ⟨280, none, 1, none⟩] 3 276 c1057 LibAOmega5C11.c1066 (by decide) ok1057 LibAOmega5C11.ok1066

def c1055 : RCert := RCert.splitP 3 279 c1056 LibAOmega5C11.c1067
theorem ok1055 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 282), 1, none⟩, ⟨280, none, 1, none⟩] c1055 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 282), 1, none⟩, ⟨280, none, 1, none⟩] 3 279 c1056 LibAOmega5C11.c1067 (by decide) ok1056 LibAOmega5C11.ok1067

def c1053 : RCert := RCert.splitP 4 279 LibAOmega5C11.c1054 c1055
theorem ok1053 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 282), 1, none⟩, ⟨277, none, 1, none⟩] c1053 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 282), 1, none⟩, ⟨277, none, 1, none⟩] 4 279 LibAOmega5C11.c1054 c1055 (by decide) LibAOmega5C11.ok1054 ok1055

def c1052 : RCert := RCert.tight 3 c1053
theorem ok1052 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] c1052 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨276, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] 3 c1053 (by decide) ok1053

def c971 : RCert := RCert.splitP 3 275 c972 c1052
theorem ok971 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] c971 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] 3 275 c972 c1052 (by decide) ok972 ok1052

def c969 : RCert := RCert.splitP 4 269 LibAOmega5C11.c970 c971
theorem ok969 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 282), 1, none⟩, ⟨269, none, 1, none⟩] c969 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 282), 1, none⟩, ⟨269, none, 1, none⟩] 4 269 LibAOmega5C11.c970 c971 (by decide) LibAOmega5C11.ok970 ok971

def c968 : RCert := RCert.tight 3 c969
theorem ok968 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] c968 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨268, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] 3 c969 (by decide) ok969

def c966 : RCert := RCert.splitP 3 267 LibAOmega5C11.c967 c968
theorem ok966 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨267, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] c966 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨267, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] 3 267 LibAOmega5C11.c967 c968 (by decide) LibAOmega5C11.ok967 ok968

def c965 : RCert := RCert.tight 3 c966
theorem ok965 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨267, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] c965 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨267, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] 3 c966 (by decide) ok966

def c518 : RCert := RCert.splitP 3 266 c519 c965
theorem ok518 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] c518 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] 3 266 c519 c965 (by decide) ok519 ok965

def c517 : RCert := RCert.splitP 3 282 c518 LibAOmega5C11.c1068
theorem ok517 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 290), 1, none⟩, ⟨256, none, 1, none⟩] c517 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 290), 1, none⟩, ⟨256, none, 1, none⟩] 3 282 c518 LibAOmega5C11.c1068 (by decide) ok518 LibAOmega5C11.ok1068

def c1075 : RCert := RCert.splitP 3 311 LibAOmega5C11.c1076 LibAOmega5C12.c1077
theorem ok1075 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨292, (some 330), 1, none⟩, ⟨306, none, 1, none⟩] c1075 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨292, (some 330), 1, none⟩, ⟨306, none, 1, none⟩] 3 311 LibAOmega5C11.c1076 LibAOmega5C12.c1077 (by decide) LibAOmega5C11.ok1076 LibAOmega5C12.ok1077

def c1073 : RCert := RCert.splitP 4 305 LibAOmega5C11.c1074 c1075
theorem ok1073 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨292, (some 330), 1, none⟩, ⟨293, none, 1, none⟩] c1073 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨292, (some 330), 1, none⟩, ⟨293, none, 1, none⟩] 4 305 LibAOmega5C11.c1074 c1075 (by decide) LibAOmega5C11.ok1074 ok1075

def c1072 : RCert := RCert.tight 3 c1073
theorem ok1072 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨292, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] c1072 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨292, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] 3 c1073 (by decide) ok1073

def c1070 : RCert := RCert.splitP 3 291 LibAOmega5C11.c1071 c1072
theorem ok1070 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨291, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] c1070 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨291, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] 3 291 LibAOmega5C11.c1071 c1072 (by decide) LibAOmega5C11.ok1071 ok1072

def c1069 : RCert := RCert.tight 3 c1070
theorem ok1069 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨291, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] c1069 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨291, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] 3 c1070 (by decide) ok1070

def c516 : RCert := RCert.splitP 3 290 c517 c1069
theorem ok516 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] c516 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] 3 290 c517 c1069 (by decide) ok517 ok1069

def c514 : RCert := RCert.splitP 4 255 LibAOmega5C03.c515 c516
theorem ok514 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 330), 1, none⟩, ⟨251, none, 1, none⟩] c514 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 330), 1, none⟩, ⟨251, none, 1, none⟩] 4 255 LibAOmega5C03.c515 c516 (by decide) LibAOmega5C03.ok515 ok516

def c513 : RCert := RCert.tight 3 c514
theorem ok513 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] c513 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨250, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] 3 c514 (by decide) ok514

def c511 : RCert := RCert.splitP 3 249 LibAOmega5C03.c512 c513
theorem ok511 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨249, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] c511 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨249, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] 3 249 LibAOmega5C03.c512 c513 (by decide) LibAOmega5C03.ok512 ok513

def c510 : RCert := RCert.tight 3 c511
theorem ok510 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨249, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] c510 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨249, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] 3 c511 (by decide) ok511

def c508 : RCert := RCert.splitP 3 248 LibAOmega5C03.c509 c510
theorem ok508 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] c508 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] 3 248 LibAOmega5C03.c509 c510 (by decide) LibAOmega5C03.ok509 ok510

def c507 : RCert := RCert.splitP 3 330 c508 LibAOmega5C12.c1078
theorem ok507 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, (some 333), 1, none⟩, ⟨172, none, 1, none⟩] c507 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, (some 333), 1, none⟩, ⟨172, none, 1, none⟩] 3 330 c508 LibAOmega5C12.c1078 (by decide) ok508 LibAOmega5C12.ok1078

def c1091 : RCert := RCert.splitP 3 377 LibAOmega5C12.c1092 LibAOmega5C12.c1093
theorem ok1091 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 418), 1, none⟩, ⟨346, none, 1, none⟩] c1091 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 418), 1, none⟩, ⟨346, none, 1, none⟩] 3 377 LibAOmega5C12.c1092 LibAOmega5C12.c1093 (by decide) LibAOmega5C12.ok1092 LibAOmega5C12.ok1093

def c1090 : RCert := RCert.splitP 3 418 c1091 LibAOmega5C12.c1094
theorem ok1090 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 419), 1, none⟩, ⟨346, none, 1, none⟩] c1090 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 419), 1, none⟩, ⟨346, none, 1, none⟩] 3 418 c1091 LibAOmega5C12.c1094 (by decide) ok1091 LibAOmega5C12.ok1094

def c1089 : RCert := RCert.splitP 3 419 c1090 LibAOmega5C12.c1095
theorem ok1089 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 502), 1, none⟩, ⟨346, none, 1, none⟩] c1089 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 502), 1, none⟩, ⟨346, none, 1, none⟩] 3 419 c1090 LibAOmega5C12.c1095 (by decide) ok1090 LibAOmega5C12.ok1095

def c1088 : RCert := RCert.splitP 3 502 c1089 LibAOmega5C12.c1096
theorem ok1088 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 504), 1, none⟩, ⟨346, none, 1, none⟩] c1088 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 504), 1, none⟩, ⟨346, none, 1, none⟩] 3 502 c1089 LibAOmega5C12.c1096 (by decide) ok1089 LibAOmega5C12.ok1096

def c1087 : RCert := RCert.splitP 3 504 c1088 LibAOmega5C12.c1097
theorem ok1087 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 672), 1, none⟩, ⟨346, none, 1, none⟩] c1087 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 672), 1, none⟩, ⟨346, none, 1, none⟩] 3 504 c1088 LibAOmega5C12.c1097 (by decide) ok1088 LibAOmega5C12.ok1097

def c1086 : RCert := RCert.splitP 3 672 c1087 LibAOmega5C12.c1098
theorem ok1086 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 673), 1, none⟩, ⟨346, none, 1, none⟩] c1086 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, (some 673), 1, none⟩, ⟨346, none, 1, none⟩] 3 672 c1087 LibAOmega5C12.c1098 (by decide) ok1087 LibAOmega5C12.ok1098

def c1085 : RCert := RCert.splitP 3 673 c1086 LibAOmega5C12.c1099
theorem ok1085 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, none, 1, none⟩, ⟨346, none, 1, none⟩] c1085 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, none, 1, none⟩, ⟨346, none, 1, none⟩] 3 673 c1086 LibAOmega5C12.c1099 (by decide) ok1086 LibAOmega5C12.ok1099

def c1083 : RCert := RCert.splitP 4 345 LibAOmega5C12.c1084 c1085
theorem ok1083 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, none, 1, none⟩, ⟨337, none, 1, none⟩] c1083 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, none, 1, none⟩, ⟨337, none, 1, none⟩] 4 345 LibAOmega5C12.c1084 c1085 (by decide) LibAOmega5C12.ok1084 ok1085

def c1082 : RCert := RCert.tight 3 c1083
theorem ok1082 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, none, 1, none⟩, ⟨335, none, 1, none⟩] c1082 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨336, none, 1, none⟩, ⟨335, none, 1, none⟩] 3 c1083 (by decide) ok1083

def c1080 : RCert := RCert.splitP 3 335 LibAOmega5C12.c1081 c1082
theorem ok1080 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨334, none, 1, none⟩, ⟨335, none, 1, none⟩] c1080 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨334, none, 1, none⟩, ⟨335, none, 1, none⟩] 3 335 LibAOmega5C12.c1081 c1082 (by decide) LibAOmega5C12.ok1081 ok1082

def c1079 : RCert := RCert.tight 3 c1080
theorem ok1079 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨334, none, 1, none⟩, ⟨172, none, 1, none⟩] c1079 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨334, none, 1, none⟩, ⟨172, none, 1, none⟩] 3 c1080 (by decide) ok1080

def c506 : RCert := RCert.splitP 3 333 c507 c1079
theorem ok506 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, none, 1, none⟩, ⟨172, none, 1, none⟩] c506 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, none, 1, none⟩, ⟨172, none, 1, none⟩] 3 333 c507 c1079 (by decide) ok507 ok1079

def c504 : RCert := RCert.splitP 4 171 LibAOmega5C03.c505 c506
theorem ok504 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, none, 1, none⟩, ⟨167, none, 1, none⟩] c504 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, none, 1, none⟩, ⟨167, none, 1, none⟩] 4 171 LibAOmega5C03.c505 c506 (by decide) LibAOmega5C03.ok505 ok506

def c503 : RCert := RCert.tight 3 c504
theorem ok503 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, none, 1, none⟩, ⟨88, none, 1, none⟩] c503 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨166, none, 1, none⟩, ⟨88, none, 1, none⟩] 3 c504 (by decide) ok504

def c501 : RCert := RCert.splitP 3 165 LibAOmega5C03.c502 c503
theorem ok501 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨82, none, 1, none⟩, ⟨88, none, 1, none⟩] c501 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨82, none, 1, none⟩, ⟨88, none, 1, none⟩] 3 165 LibAOmega5C03.c502 c503 (by decide) LibAOmega5C03.ok502 ok503

def c499 : RCert := RCert.splitP 4 87 LibAOmega5C03.c500 c501
theorem ok499 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨82, none, 1, none⟩, ⟨83, none, 1, none⟩] c499 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨82, none, 1, none⟩, ⟨83, none, 1, none⟩] 4 87 LibAOmega5C03.c500 c501 (by decide) LibAOmega5C03.ok500 ok501

def c498 : RCert := RCert.tight 3 c499
theorem ok498 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨82, none, 1, none⟩, ⟨42, none, 1, none⟩] c498 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨82, none, 1, none⟩, ⟨42, none, 1, none⟩] 3 c499 (by decide) ok499

def c496 : RCert := RCert.splitP 3 81 LibAOmega5C03.c497 c498
theorem ok496 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨40, none, 1, none⟩, ⟨42, none, 1, none⟩] c496 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨40, none, 1, none⟩, ⟨42, none, 1, none⟩] 3 81 LibAOmega5C03.c497 c498 (by decide) LibAOmega5C03.ok497 ok498

def c494 : RCert := RCert.splitP 4 41 LibAOmega5C03.c495 c496
theorem ok494 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨40, none, 1, none⟩, ⟨41, none, 1, none⟩] c494 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨40, none, 1, none⟩, ⟨41, none, 1, none⟩] 4 41 LibAOmega5C03.c495 c496 (by decide) LibAOmega5C03.ok495 ok496

def c493 : RCert := RCert.tight 3 c494
theorem ok493 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨40, none, 1, none⟩, ⟨39, none, 1, none⟩] c493 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨40, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 c494 (by decide) ok494

def c491 : RCert := RCert.splitP 3 39 LibAOmega5C03.c492 c493
theorem ok491 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] c491 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 39 LibAOmega5C03.c492 c493 (by decide) LibAOmega5C03.ok492 ok493

def c490 : RCert := RCert.tight 3 c491
theorem ok490 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨38, none, 1, none⟩, ⟨22, none, 1, none⟩] c490 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨38, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 c491 (by decide) ok491

def c488 : RCert := RCert.splitP 3 37 LibAOmega5C03.c489 c490
theorem ok488 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c488 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, (some 6)⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 37 LibAOmega5C03.c489 c490 (by decide) LibAOmega5C03.ok489 ok490

def c1186 : RCert := RCert.splitP 4 16362 LibAOmega5C12.c1187 LibAOmega5C12.c1188
theorem ok1186 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨15276, (some 17448), 1, none⟩] c1186 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨15276, (some 17448), 1, none⟩] 4 16362 LibAOmega5C12.c1187 LibAOmega5C12.c1188 (by decide) LibAOmega5C12.ok1187 LibAOmega5C12.ok1188

def c1184 : RCert := RCert.splitP 4 15275 LibAOmega5C12.c1185 c1186
theorem ok1184 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨15271, (some 17448), 1, none⟩] c1184 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨15271, (some 17448), 1, none⟩] 4 15275 LibAOmega5C12.c1185 c1186 (by decide) LibAOmega5C12.ok1185 ok1186

def c1182 : RCert := RCert.splitP 4 15270 LibAOmega5C12.c1183 c1184
theorem ok1182 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨13092, (some 17448), 1, none⟩] c1182 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨13092, (some 17448), 1, none⟩] 4 15270 LibAOmega5C12.c1183 c1184 (by decide) LibAOmega5C12.ok1183 ok1184

def c1180 : RCert := RCert.splitP 4 13091 LibAOmega5C12.c1181 c1182
theorem ok1180 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨13090, (some 17448), 1, none⟩] c1180 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨13090, (some 17448), 1, none⟩] 4 13091 LibAOmega5C12.c1181 c1182 (by decide) LibAOmega5C12.ok1181 ok1182

def c1178 : RCert := RCert.splitP 4 13089 LibAOmega5C12.c1179 c1180
theorem ok1178 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] c1178 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] 4 13089 LibAOmega5C12.c1179 c1180 (by decide) LibAOmega5C12.ok1179 ok1180

def c1177 : RCert := RCert.splitP 4 17448 c1178 LibAOmega5C12.c1189
theorem ok1177 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] c1177 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] 4 17448 c1178 LibAOmega5C12.c1189 (by decide) ok1178 LibAOmega5C12.ok1189

def c1200 : RCert := RCert.splitP 4 18537 LibAOmega5C12.c1201 LibAOmega5C12.c1202
theorem ok1200 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19608), 1, none⟩] c1200 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19608), 1, none⟩] 4 18537 LibAOmega5C12.c1201 LibAOmega5C12.c1202 (by decide) LibAOmega5C12.ok1201 LibAOmega5C12.ok1202

def c1199 : RCert := RCert.splitP 4 19608 c1200 LibAOmega5C12.c1203
theorem ok1199 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19643), 1, none⟩] c1199 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 19643), 1, none⟩] 4 19608 c1200 LibAOmega5C12.c1203 (by decide) ok1200 LibAOmega5C12.ok1203

def c1206 : RCert := RCert.splitP 4 20740 LibAOmega5C12.c1207 LibAOmega5C13.c1208
theorem ok1206 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨19660, (some 21820), 1, none⟩] c1206 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨19660, (some 21820), 1, none⟩] 4 20740 LibAOmega5C12.c1207 LibAOmega5C13.c1208 (by decide) LibAOmega5C12.ok1207 LibAOmega5C13.ok1208

def c1204 : RCert := RCert.splitP 4 19659 LibAOmega5C12.c1205 c1206
theorem ok1204 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨19644, (some 21820), 1, none⟩] c1204 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨19644, (some 21820), 1, none⟩] 4 19659 LibAOmega5C12.c1205 c1206 (by decide) LibAOmega5C12.ok1205 ok1206

def c1198 : RCert := RCert.splitP 4 19643 c1199 c1204
theorem ok1198 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21820), 1, none⟩] c1198 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21820), 1, none⟩] 4 19643 c1199 c1204 (by decide) ok1199 ok1204

def c1197 : RCert := RCert.splitP 4 21820 c1198 LibAOmega5C13.c1209
theorem ok1197 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21827), 1, none⟩] c1197 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 21827), 1, none⟩] 4 21820 c1198 LibAOmega5C13.c1209 (by decide) ok1198 LibAOmega5C13.ok1209

def c1214 : RCert := RCert.splitP 4 22922 LibAOmega5C13.c1215 LibAOmega5C13.c1216
theorem ok1214 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24006), 1, none⟩] c1214 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24006), 1, none⟩] 4 22922 LibAOmega5C13.c1215 LibAOmega5C13.c1216 (by decide) LibAOmega5C13.ok1215 LibAOmega5C13.ok1216

def c1213 : RCert := RCert.splitP 4 24006 c1214 LibAOmega5C13.c1217
theorem ok1213 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24013), 1, none⟩] c1213 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 24013), 1, none⟩] 4 24006 c1214 LibAOmega5C13.c1217 (by decide) ok1214 LibAOmega5C13.ok1217

def c1220 : RCert := RCert.splitP 4 25103 LibAOmega5C13.c1221 LibAOmega5C13.c1222
theorem ok1220 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨24018, (some 26188), 1, none⟩] c1220 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨24018, (some 26188), 1, none⟩] 4 25103 LibAOmega5C13.c1221 LibAOmega5C13.c1222 (by decide) LibAOmega5C13.ok1221 LibAOmega5C13.ok1222

def c1218 : RCert := RCert.splitP 4 24017 LibAOmega5C13.c1219 c1220
theorem ok1218 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨24014, (some 26188), 1, none⟩] c1218 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨24014, (some 26188), 1, none⟩] 4 24017 LibAOmega5C13.c1219 c1220 (by decide) LibAOmega5C13.ok1219 ok1220

def c1212 : RCert := RCert.splitP 4 24013 c1213 c1218
theorem ok1212 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 26188), 1, none⟩] c1212 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21838, (some 26188), 1, none⟩] 4 24013 c1213 c1218 (by decide) ok1213 ok1218

def c1210 : RCert := RCert.splitP 4 21837 LibAOmega5C13.c1211 c1212
theorem ok1210 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21828, (some 26188), 1, none⟩] c1210 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨21828, (some 26188), 1, none⟩] 4 21837 LibAOmega5C13.c1211 c1212 (by decide) LibAOmega5C13.ok1211 ok1212

def c1196 : RCert := RCert.splitP 4 21827 c1197 c1210
theorem ok1196 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26188), 1, none⟩] c1196 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26188), 1, none⟩] 4 21827 c1197 c1210 (by decide) ok1197 ok1210

def c1195 : RCert := RCert.splitP 4 26188 c1196 LibAOmega5C13.c1223
theorem ok1195 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26192), 1, none⟩] c1195 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 26192), 1, none⟩] 4 26188 c1196 LibAOmega5C13.c1223 (by decide) ok1196 LibAOmega5C13.ok1223

def c1230 : RCert := RCert.splitP 4 27276 LibAOmega5C13.c1231 LibAOmega5C13.c1232
theorem ok1230 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28350), 1, none⟩] c1230 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28350), 1, none⟩] 4 27276 LibAOmega5C13.c1231 LibAOmega5C13.c1232 (by decide) LibAOmega5C13.ok1231 LibAOmega5C13.ok1232

def c1229 : RCert := RCert.splitP 4 28350 c1230 LibAOmega5C13.c1233
theorem ok1229 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28380), 1, none⟩] c1229 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 28380), 1, none⟩] 4 28350 c1230 LibAOmega5C13.c1233 (by decide) ok1230 LibAOmega5C13.ok1233

def c1236 : RCert := RCert.splitP 4 29472 LibAOmega5C13.c1237 LibAOmega5C13.c1238
theorem ok1236 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨28386, (some 30558), 1, none⟩] c1236 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨28386, (some 30558), 1, none⟩] 4 29472 LibAOmega5C13.c1237 LibAOmega5C13.c1238 (by decide) LibAOmega5C13.ok1237 LibAOmega5C13.ok1238

def c1234 : RCert := RCert.splitP 4 28385 LibAOmega5C13.c1235 c1236
theorem ok1234 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨28381, (some 30558), 1, none⟩] c1234 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨28381, (some 30558), 1, none⟩] 4 28385 LibAOmega5C13.c1235 c1236 (by decide) LibAOmega5C13.ok1235 ok1236

def c1228 : RCert := RCert.splitP 4 28380 c1229 c1234
theorem ok1228 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30558), 1, none⟩] c1228 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30558), 1, none⟩] 4 28380 c1229 c1234 (by decide) ok1229 ok1234

def c1227 : RCert := RCert.splitP 4 30558 c1228 LibAOmega5C13.c1239
theorem ok1227 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30560), 1, none⟩] c1227 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 30560), 1, none⟩] 4 30558 c1228 LibAOmega5C13.c1239 (by decide) ok1228 LibAOmega5C13.ok1239

def c1244 : RCert := RCert.splitP 4 31647 LibAOmega5C14.c1245 LibAOmega5C14.c1246
theorem ok1244 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32718), 1, none⟩] c1244 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32718), 1, none⟩] 4 31647 LibAOmega5C14.c1245 LibAOmega5C14.c1246 (by decide) LibAOmega5C14.ok1245 LibAOmega5C14.ok1246

def c1243 : RCert := RCert.splitP 4 32718 c1244 LibAOmega5C14.c1247
theorem ok1243 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32747), 1, none⟩] c1243 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 32747), 1, none⟩] 4 32718 c1244 LibAOmega5C14.c1247 (by decide) ok1244 LibAOmega5C14.ok1247

def c1248 : RCert := RCert.splitP 4 33833 LibAOmega5C14.c1249 LibAOmega5C14.c1250
theorem ok1248 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨32748, (some 34918), 1, none⟩] c1248 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨32748, (some 34918), 1, none⟩] 4 33833 LibAOmega5C14.c1249 LibAOmega5C14.c1250 (by decide) LibAOmega5C14.ok1249 LibAOmega5C14.ok1250

def c1242 : RCert := RCert.splitP 4 32747 c1243 c1248
theorem ok1242 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 34918), 1, none⟩] c1242 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30576, (some 34918), 1, none⟩] 4 32747 c1243 c1248 (by decide) ok1243 ok1248

def c1240 : RCert := RCert.splitP 4 30575 LibAOmega5C13.c1241 c1242
theorem ok1240 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30561, (some 34918), 1, none⟩] c1240 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨30561, (some 34918), 1, none⟩] 4 30575 LibAOmega5C13.c1241 c1242 (by decide) LibAOmega5C13.ok1241 ok1242

def c1226 : RCert := RCert.splitP 4 30560 c1227 c1240
theorem ok1226 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 34918), 1, none⟩] c1226 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26202, (some 34918), 1, none⟩] 4 30560 c1227 c1240 (by decide) ok1227 ok1240

def c1224 : RCert := RCert.splitP 4 26201 LibAOmega5C13.c1225 c1226
theorem ok1224 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26193, (some 34918), 1, none⟩] c1224 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨26193, (some 34918), 1, none⟩] 4 26201 LibAOmega5C13.c1225 c1226 (by decide) LibAOmega5C13.ok1225 ok1226

def c1194 : RCert := RCert.splitP 4 26192 c1195 c1224
theorem ok1194 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34918), 1, none⟩] c1194 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34918), 1, none⟩] 4 26192 c1195 c1224 (by decide) ok1195 ok1224

def c1193 : RCert := RCert.splitP 4 34918 c1194 LibAOmega5C14.c1251
theorem ok1193 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34933), 1, none⟩] c1193 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, (some 34933), 1, none⟩] 4 34918 c1194 LibAOmega5C14.c1251 (by decide) ok1194 LibAOmega5C14.ok1251

def c1264 : RCert := RCert.splitP 4 36017 LibAOmega5C14.c1265 LibAOmega5C14.c1266
theorem ok1264 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37096), 1, none⟩] c1264 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37096), 1, none⟩] 4 36017 LibAOmega5C14.c1265 LibAOmega5C14.c1266 (by decide) LibAOmega5C14.ok1265 LibAOmega5C14.ok1266

def c1263 : RCert := RCert.splitP 4 37096 c1264 LibAOmega5C14.c1267
theorem ok1263 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37115), 1, none⟩] c1263 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 37115), 1, none⟩] 4 37096 c1264 LibAOmega5C14.c1267 (by decide) ok1264 LibAOmega5C14.ok1267

def c1268 : RCert := RCert.splitP 4 38204 LibAOmega5C14.c1269 LibAOmega5C14.c1270
theorem ok1268 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨37116, (some 39292), 1, none⟩] c1268 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨37116, (some 39292), 1, none⟩] 4 38204 LibAOmega5C14.c1269 LibAOmega5C14.c1270 (by decide) LibAOmega5C14.ok1269 LibAOmega5C14.ok1270

def c1262 : RCert := RCert.splitP 4 37115 c1263 c1268
theorem ok1262 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39292), 1, none⟩] c1262 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39292), 1, none⟩] 4 37115 c1263 c1268 (by decide) ok1263 ok1268

def c1261 : RCert := RCert.splitP 4 39292 c1262 LibAOmega5C14.c1271
theorem ok1261 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39299), 1, none⟩] c1261 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 39299), 1, none⟩] 4 39292 c1262 LibAOmega5C14.c1271 (by decide) ok1262 LibAOmega5C14.ok1271

def c1274 : RCert := RCert.splitP 4 40389 LibAOmega5C14.c1275 LibAOmega5C15.c1276
theorem ok1274 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41478), 1, none⟩] c1274 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41478), 1, none⟩] 4 40389 LibAOmega5C14.c1275 LibAOmega5C15.c1276 (by decide) LibAOmega5C14.ok1275 LibAOmega5C15.ok1276

def c1273 : RCert := RCert.splitP 4 41478 c1274 LibAOmega5C15.c1277
theorem ok1273 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41480), 1, none⟩] c1273 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 41480), 1, none⟩] 4 41478 c1274 LibAOmega5C15.c1277 (by decide) ok1274 LibAOmega5C15.ok1277

def c1280 : RCert := RCert.splitP 4 42575 LibAOmega5C15.c1281 LibAOmega5C15.c1282
theorem ok1280 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨41490, (some 43660), 1, none⟩] c1280 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨41490, (some 43660), 1, none⟩] 4 42575 LibAOmega5C15.c1281 LibAOmega5C15.c1282 (by decide) LibAOmega5C15.ok1281 LibAOmega5C15.ok1282

def c1278 : RCert := RCert.splitP 4 41489 LibAOmega5C15.c1279 c1280
theorem ok1278 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨41481, (some 43660), 1, none⟩] c1278 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨41481, (some 43660), 1, none⟩] 4 41489 LibAOmega5C15.c1279 c1280 (by decide) LibAOmega5C15.ok1279 ok1280

def c1272 : RCert := RCert.splitP 4 41480 c1273 c1278
theorem ok1272 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 43660), 1, none⟩] c1272 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨39300, (some 43660), 1, none⟩] 4 41480 c1273 c1278 (by decide) ok1273 ok1278

def c1260 : RCert := RCert.splitP 4 39299 c1261 c1272
theorem ok1260 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43660), 1, none⟩] c1260 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43660), 1, none⟩] 4 39299 c1261 c1272 (by decide) ok1261 ok1272

def c1259 : RCert := RCert.splitP 4 43660 c1260 LibAOmega5C15.c1283
theorem ok1259 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43664), 1, none⟩] c1259 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 43664), 1, none⟩] 4 43660 c1260 LibAOmega5C15.c1283 (by decide) ok1260 LibAOmega5C15.ok1283

def c1290 : RCert := RCert.splitP 4 44754 LibAOmega5C15.c1291 LibAOmega5C15.c1292
theorem ok1290 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45840), 1, none⟩] c1290 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45840), 1, none⟩] 4 44754 LibAOmega5C15.c1291 LibAOmega5C15.c1292 (by decide) LibAOmega5C15.ok1291 LibAOmega5C15.ok1292

def c1289 : RCert := RCert.splitP 4 45840 c1290 LibAOmega5C15.c1293
theorem ok1289 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45848), 1, none⟩] c1289 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 45848), 1, none⟩] 4 45840 c1290 LibAOmega5C15.c1293 (by decide) ok1290 LibAOmega5C15.ok1293

def c1300 : RCert := RCert.splitP 4 47492 LibAOmega5C15.c1301 LibAOmega5C15.c1302
theorem ok1300 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨46956, (some 48028), 1, none⟩] c1300 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨46956, (some 48028), 1, none⟩] 4 47492 LibAOmega5C15.c1301 LibAOmega5C15.c1302 (by decide) LibAOmega5C15.ok1301 LibAOmega5C15.ok1302

def c1298 : RCert := RCert.splitP 4 46955 LibAOmega5C15.c1299 c1300
theorem ok1298 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨46941, (some 48028), 1, none⟩] c1298 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨46941, (some 48028), 1, none⟩] 4 46955 LibAOmega5C15.c1299 c1300 (by decide) LibAOmega5C15.ok1299 ok1300

def c1296 : RCert := RCert.splitP 4 46940 LibAOmega5C15.c1297 c1298
theorem ok1296 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨45852, (some 48028), 1, none⟩] c1296 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨45852, (some 48028), 1, none⟩] 4 46940 LibAOmega5C15.c1297 c1298 (by decide) LibAOmega5C15.ok1297 ok1298

def c1294 : RCert := RCert.splitP 4 45851 LibAOmega5C15.c1295 c1296
theorem ok1294 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨45849, (some 48028), 1, none⟩] c1294 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨45849, (some 48028), 1, none⟩] 4 45851 LibAOmega5C15.c1295 c1296 (by decide) LibAOmega5C15.ok1295 ok1296

def c1288 : RCert := RCert.splitP 4 45848 c1289 c1294
theorem ok1288 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48028), 1, none⟩] c1288 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48028), 1, none⟩] 4 45848 c1289 c1294 (by decide) ok1289 ok1294

def c1287 : RCert := RCert.splitP 4 48028 c1288 LibAOmega5C15.c1303
theorem ok1287 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48029), 1, none⟩] c1287 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 48029), 1, none⟩] 4 48028 c1288 LibAOmega5C15.c1303 (by decide) ok1288 LibAOmega5C15.ok1303

def c1310 : RCert := RCert.splitP 4 48585 LibAOmega5C15.c1311 LibAOmega5C15.c1312
theorem ok1310 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49122), 1, none⟩] c1310 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49122), 1, none⟩] 4 48585 LibAOmega5C15.c1311 LibAOmega5C15.c1312 (by decide) LibAOmega5C15.ok1311 LibAOmega5C15.ok1312

def c1309 : RCert := RCert.splitP 4 49122 c1310 LibAOmega5C15.c1313
theorem ok1309 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49127), 1, none⟩] c1309 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 49127), 1, none⟩] 4 49122 c1310 LibAOmega5C15.c1313 (by decide) ok1310 LibAOmega5C15.ok1313

def c1316 : RCert := RCert.splitP 4 49672 LibAOmega5C16.c1317 LibAOmega5C16.c1318
theorem ok1316 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨49138, (some 50206), 1, none⟩] c1316 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨49138, (some 50206), 1, none⟩] 4 49672 LibAOmega5C16.c1317 LibAOmega5C16.c1318 (by decide) LibAOmega5C16.ok1317 LibAOmega5C16.ok1318

def c1314 : RCert := RCert.splitP 4 49137 LibAOmega5C15.c1315 c1316
theorem ok1314 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨49128, (some 50206), 1, none⟩] c1314 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨49128, (some 50206), 1, none⟩] 4 49137 LibAOmega5C15.c1315 c1316 (by decide) LibAOmega5C15.ok1315 ok1316

def c1308 : RCert := RCert.splitP 4 49127 c1309 c1314
theorem ok1308 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50206), 1, none⟩] c1308 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50206), 1, none⟩] 4 49127 c1309 c1314 (by decide) ok1309 ok1314

def c1307 : RCert := RCert.splitP 4 50206 c1308 LibAOmega5C16.c1319
theorem ok1307 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50219), 1, none⟩] c1307 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 50219), 1, none⟩] 4 50206 c1308 LibAOmega5C16.c1319 (by decide) ok1308 LibAOmega5C16.ok1319

def c1322 : RCert := RCert.splitP 4 50753 LibAOmega5C16.c1323 LibAOmega5C16.c1324
theorem ok1322 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51286), 1, none⟩] c1322 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51286), 1, none⟩] 4 50753 LibAOmega5C16.c1323 LibAOmega5C16.c1324 (by decide) LibAOmega5C16.ok1323 LibAOmega5C16.ok1324

def c1321 : RCert := RCert.splitP 4 51286 c1322 LibAOmega5C16.c1325
theorem ok1321 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51305), 1, none⟩] c1321 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 51305), 1, none⟩] 4 51286 c1322 LibAOmega5C16.c1325 (by decide) ok1322 LibAOmega5C16.ok1325

def c1328 : RCert := RCert.splitP 4 51572 LibAOmega5C16.c1329 LibAOmega5C16.c1330
theorem ok1328 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 51838), 1, none⟩] c1328 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 51838), 1, none⟩] 4 51572 LibAOmega5C16.c1329 LibAOmega5C16.c1330 (by decide) LibAOmega5C16.ok1329 LibAOmega5C16.ok1330

def c1327 : RCert := RCert.splitP 4 51838 c1328 LibAOmega5C16.c1331
theorem ok1327 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 51848), 1, none⟩] c1327 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 51848), 1, none⟩] 4 51838 c1328 LibAOmega5C16.c1331 (by decide) ok1328 LibAOmega5C16.ok1331

def c1326 : RCert := RCert.splitP 4 51848 c1327 LibAOmega5C16.c1332
theorem ok1326 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 52390), 1, none⟩] c1326 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨51306, (some 52390), 1, none⟩] 4 51848 c1327 LibAOmega5C16.c1332 (by decide) ok1327 LibAOmega5C16.ok1332

def c1320 : RCert := RCert.splitP 4 51305 c1321 c1326
theorem ok1320 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 52390), 1, none⟩] c1320 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨50220, (some 52390), 1, none⟩] 4 51305 c1321 c1326 (by decide) ok1321 ok1326

def c1306 : RCert := RCert.splitP 4 50219 c1307 c1320
theorem ok1306 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 52390), 1, none⟩] c1306 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48048, (some 52390), 1, none⟩] 4 50219 c1307 c1320 (by decide) ok1307 ok1320

def c1304 : RCert := RCert.splitP 4 48047 LibAOmega5C15.c1305 c1306
theorem ok1304 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48030, (some 52390), 1, none⟩] c1304 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨48030, (some 52390), 1, none⟩] 4 48047 LibAOmega5C15.c1305 c1306 (by decide) LibAOmega5C15.ok1305 ok1306

def c1286 : RCert := RCert.splitP 4 48029 c1287 c1304
theorem ok1286 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 52390), 1, none⟩] c1286 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43668, (some 52390), 1, none⟩] 4 48029 c1287 c1304 (by decide) ok1287 ok1304

def c1284 : RCert := RCert.splitP 4 43667 LibAOmega5C15.c1285 c1286
theorem ok1284 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43665, (some 52390), 1, none⟩] c1284 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨43665, (some 52390), 1, none⟩] 4 43667 LibAOmega5C15.c1285 c1286 (by decide) LibAOmega5C15.ok1285 ok1286

def c1258 : RCert := RCert.splitP 4 43664 c1259 c1284
theorem ok1258 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52390), 1, none⟩] c1258 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52390), 1, none⟩] 4 43664 c1259 c1284 (by decide) ok1259 ok1284

def c1257 : RCert := RCert.splitP 4 52390 c1258 LibAOmega5C16.c1333
theorem ok1257 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52407), 1, none⟩] c1257 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 52407), 1, none⟩] 4 52390 c1258 LibAOmega5C16.c1333 (by decide) ok1258 LibAOmega5C16.ok1333

def c1344 : RCert := RCert.splitP 4 52969 LibAOmega5C16.c1345 LibAOmega5C16.c1346
theorem ok1344 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53506), 1, none⟩] c1344 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53506), 1, none⟩] 4 52969 LibAOmega5C16.c1345 LibAOmega5C16.c1346 (by decide) LibAOmega5C16.ok1345 LibAOmega5C16.ok1346

def c1343 : RCert := RCert.splitP 4 53506 c1344 LibAOmega5C16.c1347
theorem ok1343 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53516), 1, none⟩] c1343 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 53516), 1, none⟩] 4 53506 c1344 LibAOmega5C16.c1347 (by decide) ok1344 LibAOmega5C16.ok1347

def c1350 : RCert := RCert.splitP 4 54063 LibAOmega5C16.c1351 LibAOmega5C17.c1352
theorem ok1350 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨53526, (some 54600), 1, none⟩] c1350 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨53526, (some 54600), 1, none⟩] 4 54063 LibAOmega5C16.c1351 LibAOmega5C17.c1352 (by decide) LibAOmega5C16.ok1351 LibAOmega5C17.ok1352

def c1348 : RCert := RCert.splitP 4 53525 LibAOmega5C16.c1349 c1350
theorem ok1348 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨53517, (some 54600), 1, none⟩] c1348 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨53517, (some 54600), 1, none⟩] 4 53525 LibAOmega5C16.c1349 c1350 (by decide) LibAOmega5C16.ok1349 ok1350

def c1342 : RCert := RCert.splitP 4 53516 c1343 c1348
theorem ok1342 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54600), 1, none⟩] c1342 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54600), 1, none⟩] 4 53516 c1343 c1348 (by decide) ok1343 ok1348

def c1341 : RCert := RCert.splitP 4 54600 c1342 LibAOmega5C17.c1353
theorem ok1341 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54607), 1, none⟩] c1341 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 54607), 1, none⟩] 4 54600 c1342 LibAOmega5C17.c1353 (by decide) ok1342 LibAOmega5C17.ok1353

def c1358 : RCert := RCert.splitP 4 55156 LibAOmega5C17.c1359 LibAOmega5C17.c1360
theorem ok1358 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55696), 1, none⟩] c1358 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55696), 1, none⟩] 4 55156 LibAOmega5C17.c1359 LibAOmega5C17.c1360 (by decide) LibAOmega5C17.ok1359 LibAOmega5C17.ok1360

def c1357 : RCert := RCert.splitP 4 55696 c1358 LibAOmega5C17.c1361
theorem ok1357 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55699), 1, none⟩] c1357 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 55699), 1, none⟩] 4 55696 c1358 LibAOmega5C17.c1361 (by decide) ok1358 LibAOmega5C17.ok1361

def c1364 : RCert := RCert.splitP 4 56246 LibAOmega5C17.c1365 LibAOmega5C17.c1366
theorem ok1364 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨55710, (some 56782), 1, none⟩] c1364 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨55710, (some 56782), 1, none⟩] 4 56246 LibAOmega5C17.c1365 LibAOmega5C17.c1366 (by decide) LibAOmega5C17.ok1365 LibAOmega5C17.ok1366

def c1362 : RCert := RCert.splitP 4 55709 LibAOmega5C17.c1363 c1364
theorem ok1362 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨55700, (some 56782), 1, none⟩] c1362 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨55700, (some 56782), 1, none⟩] 4 55709 LibAOmega5C17.c1363 c1364 (by decide) LibAOmega5C17.ok1363 ok1364

def c1356 : RCert := RCert.splitP 4 55699 c1357 c1362
theorem ok1356 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 56782), 1, none⟩] c1356 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54616, (some 56782), 1, none⟩] 4 55699 c1357 c1362 (by decide) ok1357 ok1362

def c1354 : RCert := RCert.splitP 4 54615 LibAOmega5C17.c1355 c1356
theorem ok1354 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54608, (some 56782), 1, none⟩] c1354 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨54608, (some 56782), 1, none⟩] 4 54615 LibAOmega5C17.c1355 c1356 (by decide) LibAOmega5C17.ok1355 ok1356

def c1340 : RCert := RCert.splitP 4 54607 c1341 c1354
theorem ok1340 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56782), 1, none⟩] c1340 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56782), 1, none⟩] 4 54607 c1341 c1354 (by decide) ok1341 ok1354

def c1339 : RCert := RCert.splitP 4 56782 c1340 LibAOmega5C17.c1367
theorem ok1339 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56792), 1, none⟩] c1339 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 56792), 1, none⟩] 4 56782 c1340 LibAOmega5C17.c1367 (by decide) ok1340 LibAOmega5C17.ok1367

def c1376 : RCert := RCert.splitP 4 57068 LibAOmega5C17.c1377 LibAOmega5C17.c1378
theorem ok1376 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57330), 1, none⟩] c1376 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57330), 1, none⟩] 4 57068 LibAOmega5C17.c1377 LibAOmega5C17.c1378 (by decide) LibAOmega5C17.ok1377 LibAOmega5C17.ok1378

def c1375 : RCert := RCert.splitP 4 57330 c1376 LibAOmega5C17.c1379
theorem ok1375 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57343), 1, none⟩] c1375 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57343), 1, none⟩] 4 57330 c1376 LibAOmega5C17.c1379 (by decide) ok1376 LibAOmega5C17.ok1379

def c1374 : RCert := RCert.splitP 4 57343 c1375 LibAOmega5C17.c1380
theorem ok1374 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57880), 1, none⟩] c1374 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57880), 1, none⟩] 4 57343 c1375 LibAOmega5C17.c1380 (by decide) ok1375 LibAOmega5C17.ok1380

def c1373 : RCert := RCert.splitP 4 57880 c1374 LibAOmega5C17.c1381
theorem ok1373 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57892), 1, none⟩] c1373 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 57892), 1, none⟩] 4 57880 c1374 LibAOmega5C17.c1381 (by decide) ok1374 LibAOmega5C17.ok1381

def c1384 : RCert := RCert.splitP 4 58438 LibAOmega5C17.c1385 LibAOmega5C17.c1386
theorem ok1384 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨57898, (some 58978), 1, none⟩] c1384 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨57898, (some 58978), 1, none⟩] 4 58438 LibAOmega5C17.c1385 LibAOmega5C17.c1386 (by decide) LibAOmega5C17.ok1385 LibAOmega5C17.ok1386

def c1382 : RCert := RCert.splitP 4 57897 LibAOmega5C17.c1383 c1384
theorem ok1382 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨57893, (some 58978), 1, none⟩] c1382 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨57893, (some 58978), 1, none⟩] 4 57897 LibAOmega5C17.c1383 c1384 (by decide) LibAOmega5C17.ok1383 ok1384

def c1372 : RCert := RCert.splitP 4 57892 c1373 c1382
theorem ok1372 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58978), 1, none⟩] c1372 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58978), 1, none⟩] 4 57892 c1373 c1382 (by decide) ok1373 ok1382

def c1371 : RCert := RCert.splitP 4 58978 c1372 LibAOmega5C17.c1387
theorem ok1371 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58979), 1, none⟩] c1371 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 58979), 1, none⟩] 4 58978 c1372 LibAOmega5C17.c1387 (by decide) ok1372 LibAOmega5C17.ok1387

def c1394 : RCert := RCert.splitP 4 59251 LibAOmega5C18.c1395 LibAOmega5C18.c1396
theorem ok1394 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 59512), 1, none⟩] c1394 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 59512), 1, none⟩] 4 59251 LibAOmega5C18.c1395 LibAOmega5C18.c1396 (by decide) LibAOmega5C18.ok1395 LibAOmega5C18.ok1396

def c1393 : RCert := RCert.splitP 4 59512 c1394 LibAOmega5C18.c1397
theorem ok1393 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 59515), 1, none⟩] c1393 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 59515), 1, none⟩] 4 59512 c1394 LibAOmega5C18.c1397 (by decide) ok1394 LibAOmega5C18.ok1397

def c1392 : RCert := RCert.splitP 4 59515 c1393 LibAOmega5C18.c1398
theorem ok1392 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60040), 1, none⟩] c1392 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60040), 1, none⟩] 4 59515 c1393 LibAOmega5C18.c1398 (by decide) ok1393 LibAOmega5C18.ok1398

def c1391 : RCert := RCert.splitP 4 60040 c1392 LibAOmega5C18.c1399
theorem ok1391 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60071), 1, none⟩] c1391 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 60071), 1, none⟩] 4 60040 c1392 LibAOmega5C18.c1399 (by decide) ok1392 LibAOmega5C18.ok1399

def c1402 : RCert := RCert.splitP 4 60614 LibAOmega5C18.c1403 LibAOmega5C18.c1404
theorem ok1402 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨60076, (some 61152), 1, none⟩] c1402 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨60076, (some 61152), 1, none⟩] 4 60614 LibAOmega5C18.c1403 LibAOmega5C18.c1404 (by decide) LibAOmega5C18.ok1403 LibAOmega5C18.ok1404

def c1400 : RCert := RCert.splitP 4 60075 LibAOmega5C18.c1401 c1402
theorem ok1400 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨60072, (some 61152), 1, none⟩] c1400 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨60072, (some 61152), 1, none⟩] 4 60075 LibAOmega5C18.c1401 c1402 (by decide) LibAOmega5C18.ok1401 ok1402

def c1390 : RCert := RCert.splitP 4 60071 c1391 c1400
theorem ok1390 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 61152), 1, none⟩] c1390 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58990, (some 61152), 1, none⟩] 4 60071 c1391 c1400 (by decide) ok1391 ok1400

def c1388 : RCert := RCert.splitP 4 58989 LibAOmega5C17.c1389 c1390
theorem ok1388 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58980, (some 61152), 1, none⟩] c1388 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨58980, (some 61152), 1, none⟩] 4 58989 LibAOmega5C17.c1389 c1390 (by decide) LibAOmega5C17.ok1389 ok1390

def c1370 : RCert := RCert.splitP 4 58979 c1371 c1388
theorem ok1370 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 61152), 1, none⟩] c1370 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56806, (some 61152), 1, none⟩] 4 58979 c1371 c1388 (by decide) ok1371 ok1388

def c1368 : RCert := RCert.splitP 4 56805 LibAOmega5C17.c1369 c1370
theorem ok1368 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56793, (some 61152), 1, none⟩] c1368 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨56793, (some 61152), 1, none⟩] 4 56805 LibAOmega5C17.c1369 c1370 (by decide) LibAOmega5C17.ok1369 ok1370

def c1338 : RCert := RCert.splitP 4 56792 c1339 c1368
theorem ok1338 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61152), 1, none⟩] c1338 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61152), 1, none⟩] 4 56792 c1339 c1368 (by decide) ok1339 ok1368

def c1337 : RCert := RCert.splitP 4 61152 c1338 LibAOmega5C18.c1405
theorem ok1337 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61154), 1, none⟩] c1337 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 61154), 1, none⟩] 4 61152 c1338 LibAOmega5C18.c1405 (by decide) ok1338 LibAOmega5C18.ok1405

def c1414 : RCert := RCert.splitP 4 61700 LibAOmega5C18.c1415 LibAOmega5C18.c1416
theorem ok1414 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62232), 1, none⟩] c1414 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62232), 1, none⟩] 4 61700 LibAOmega5C18.c1415 LibAOmega5C18.c1416 (by decide) LibAOmega5C18.ok1415 LibAOmega5C18.ok1416

def c1413 : RCert := RCert.splitP 4 62232 c1414 LibAOmega5C18.c1417
theorem ok1413 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62252), 1, none⟩] c1413 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 62252), 1, none⟩] 4 62232 c1414 LibAOmega5C18.c1417 (by decide) ok1414 LibAOmega5C18.ok1417

def c1424 : RCert := RCert.splitP 4 63077 LibAOmega5C18.c1425 LibAOmega5C18.c1426
theorem ok1424 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62818, (some 63336), 1, none⟩] c1424 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62818, (some 63336), 1, none⟩] 4 63077 LibAOmega5C18.c1425 LibAOmega5C18.c1426 (by decide) LibAOmega5C18.ok1425 LibAOmega5C18.ok1426

def c1422 : RCert := RCert.splitP 4 62817 LibAOmega5C18.c1423 c1424
theorem ok1422 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62805, (some 63336), 1, none⟩] c1422 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62805, (some 63336), 1, none⟩] 4 62817 LibAOmega5C18.c1423 c1424 (by decide) LibAOmega5C18.ok1423 ok1424

def c1420 : RCert := RCert.splitP 4 62804 LibAOmega5C18.c1421 c1422
theorem ok1420 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62272, (some 63336), 1, none⟩] c1420 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62272, (some 63336), 1, none⟩] 4 62804 LibAOmega5C18.c1421 c1422 (by decide) LibAOmega5C18.ok1421 ok1422

def c1418 : RCert := RCert.splitP 4 62271 LibAOmega5C18.c1419 c1420
theorem ok1418 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62253, (some 63336), 1, none⟩] c1418 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨62253, (some 63336), 1, none⟩] 4 62271 LibAOmega5C18.c1419 c1420 (by decide) LibAOmega5C18.ok1419 ok1420

def c1412 : RCert := RCert.splitP 4 62252 c1413 c1418
theorem ok1412 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63336), 1, none⟩] c1412 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63336), 1, none⟩] 4 62252 c1413 c1418 (by decide) ok1413 ok1418

def c1411 : RCert := RCert.splitP 4 63336 c1412 LibAOmega5C18.c1427
theorem ok1411 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63344), 1, none⟩] c1411 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 63344), 1, none⟩] 4 63336 c1412 LibAOmega5C18.c1427 (by decide) ok1412 LibAOmega5C18.ok1427

def c1436 : RCert := RCert.splitP 4 63473 LibAOmega5C19.c1437 LibAOmega5C19.c1438
theorem ok1436 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63600), 1, none⟩] c1436 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63600), 1, none⟩] 4 63473 LibAOmega5C19.c1437 LibAOmega5C19.c1438 (by decide) LibAOmega5C19.ok1437 LibAOmega5C19.ok1438

def c1435 : RCert := RCert.splitP 4 63600 c1436 LibAOmega5C19.c1439
theorem ok1435 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63604), 1, none⟩] c1435 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63604), 1, none⟩] 4 63600 c1436 LibAOmega5C19.c1439 (by decide) ok1436 LibAOmega5C19.ok1439

def c1442 : RCert := RCert.splitP 4 63734 LibAOmega5C19.c1443 LibAOmega5C19.c1444
theorem ok1442 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63606, (some 63862), 1, none⟩] c1442 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63606, (some 63862), 1, none⟩] 4 63734 LibAOmega5C19.c1443 LibAOmega5C19.c1444 (by decide) LibAOmega5C19.ok1443 LibAOmega5C19.ok1444

def c1440 : RCert := RCert.splitP 4 63605 LibAOmega5C19.c1441 c1442
theorem ok1440 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63605, (some 63862), 1, none⟩] c1440 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63605, (some 63862), 1, none⟩] 4 63605 LibAOmega5C19.c1441 c1442 (by decide) LibAOmega5C19.ok1441 ok1442

def c1434 : RCert := RCert.splitP 4 63604 c1435 c1440
theorem ok1434 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63862), 1, none⟩] c1434 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63862), 1, none⟩] 4 63604 c1435 c1440 (by decide) ok1435 ok1440

def c1433 : RCert := RCert.splitP 4 63862 c1434 LibAOmega5C19.c1445
theorem ok1433 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63889), 1, none⟩] c1433 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 63889), 1, none⟩] 4 63862 c1434 LibAOmega5C19.c1445 (by decide) ok1434 LibAOmega5C19.ok1445

def c1448 : RCert := RCert.splitP 4 64166 LibAOmega5C19.c1449 LibAOmega5C19.c1450
theorem ok1448 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63900, (some 64432), 1, none⟩] c1448 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63900, (some 64432), 1, none⟩] 4 64166 LibAOmega5C19.c1449 LibAOmega5C19.c1450 (by decide) LibAOmega5C19.ok1449 LibAOmega5C19.ok1450

def c1446 : RCert := RCert.splitP 4 63899 LibAOmega5C19.c1447 c1448
theorem ok1446 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63890, (some 64432), 1, none⟩] c1446 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63890, (some 64432), 1, none⟩] 4 63899 LibAOmega5C19.c1447 c1448 (by decide) LibAOmega5C19.ok1447 ok1448

def c1432 : RCert := RCert.splitP 4 63889 c1433 c1446
theorem ok1432 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64432), 1, none⟩] c1432 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64432), 1, none⟩] 4 63889 c1433 c1446 (by decide) ok1433 ok1446

def c1431 : RCert := RCert.splitP 4 64432 c1432 LibAOmega5C19.c1451
theorem ok1431 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64433), 1, none⟩] c1431 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 64433), 1, none⟩] 4 64432 c1432 LibAOmega5C19.c1451 (by decide) ok1432 LibAOmega5C19.ok1451

def c1458 : RCert := RCert.splitP 4 64565 LibAOmega5C19.c1459 LibAOmega5C19.c1460
theorem ok1458 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64692), 1, none⟩] c1458 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64692), 1, none⟩] 4 64565 LibAOmega5C19.c1459 LibAOmega5C19.c1460 (by decide) LibAOmega5C19.ok1459 LibAOmega5C19.ok1460

def c1457 : RCert := RCert.splitP 4 64692 c1458 LibAOmega5C19.c1461
theorem ok1457 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64703), 1, none⟩] c1457 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64703), 1, none⟩] 4 64692 c1458 LibAOmega5C19.c1461 (by decide) ok1458 LibAOmega5C19.ok1461

def c1464 : RCert := RCert.splitP 4 64838 LibAOmega5C19.c1465 LibAOmega5C19.c1466
theorem ok1464 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64708, (some 64968), 1, none⟩] c1464 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64708, (some 64968), 1, none⟩] 4 64838 LibAOmega5C19.c1465 LibAOmega5C19.c1466 (by decide) LibAOmega5C19.ok1465 LibAOmega5C19.ok1466

def c1462 : RCert := RCert.splitP 4 64707 LibAOmega5C19.c1463 c1464
theorem ok1462 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64704, (some 64968), 1, none⟩] c1462 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64704, (some 64968), 1, none⟩] 4 64707 LibAOmega5C19.c1463 c1464 (by decide) LibAOmega5C19.ok1463 ok1464

def c1456 : RCert := RCert.splitP 4 64703 c1457 c1462
theorem ok1456 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64968), 1, none⟩] c1456 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64968), 1, none⟩] 4 64703 c1457 c1462 (by decide) ok1457 ok1462

def c1455 : RCert := RCert.splitP 4 64968 c1456 LibAOmega5C19.c1467
theorem ok1455 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64979), 1, none⟩] c1455 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 64979), 1, none⟩] 4 64968 c1456 LibAOmega5C19.c1467 (by decide) ok1456 LibAOmega5C19.ok1467

def c1472 : RCert := RCert.splitP 4 65126 LibAOmega5C19.c1473 LibAOmega5C19.c1474
theorem ok1472 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65256), 1, none⟩] c1472 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65256), 1, none⟩] 4 65126 LibAOmega5C19.c1473 LibAOmega5C19.c1474 (by decide) LibAOmega5C19.ok1473 LibAOmega5C19.ok1474

def c1471 : RCert := RCert.splitP 4 65256 c1472 LibAOmega5C19.c1475
theorem ok1471 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65258), 1, none⟩] c1471 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65258), 1, none⟩] 4 65256 c1472 LibAOmega5C19.c1475 (by decide) ok1472 LibAOmega5C19.ok1475

def c1480 : RCert := RCert.splitP 4 65329 LibAOmega5C20.c1481 LibAOmega5C20.c1482
theorem ok1480 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65392), 1, none⟩] c1480 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65392), 1, none⟩] 4 65329 LibAOmega5C20.c1481 LibAOmega5C20.c1482 (by decide) LibAOmega5C20.ok1481 LibAOmega5C20.ok1482

def c1479 : RCert := RCert.splitP 4 65392 c1480 LibAOmega5C20.c1483
theorem ok1479 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65393), 1, none⟩] c1479 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65393), 1, none⟩] 4 65392 c1480 LibAOmega5C20.c1483 (by decide) ok1480 LibAOmega5C20.ok1483

def c1486 : RCert := RCert.splitP 4 65463 LibAOmega5C20.c1487 LibAOmega5C20.c1488
theorem ok1486 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65406, (some 65520), 1, none⟩] c1486 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65406, (some 65520), 1, none⟩] 4 65463 LibAOmega5C20.c1487 LibAOmega5C20.c1488 (by decide) LibAOmega5C20.ok1487 LibAOmega5C20.ok1488

def c1484 : RCert := RCert.splitP 4 65405 LibAOmega5C20.c1485 c1486
theorem ok1484 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65394, (some 65520), 1, none⟩] c1484 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65394, (some 65520), 1, none⟩] 4 65405 LibAOmega5C20.c1485 c1486 (by decide) LibAOmega5C20.ok1485 ok1486

def c1478 : RCert := RCert.splitP 4 65393 c1479 c1484
theorem ok1478 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65520), 1, none⟩] c1478 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65266, (some 65520), 1, none⟩] 4 65393 c1479 c1484 (by decide) ok1479 ok1484

def c1476 : RCert := RCert.splitP 4 65265 LibAOmega5C19.c1477 c1478
theorem ok1476 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65259, (some 65520), 1, none⟩] c1476 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨65259, (some 65520), 1, none⟩] 4 65265 LibAOmega5C19.c1477 c1478 (by decide) LibAOmega5C19.ok1477 ok1478

def c1470 : RCert := RCert.splitP 4 65258 c1471 c1476
theorem ok1470 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65520), 1, none⟩] c1470 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64996, (some 65520), 1, none⟩] 4 65258 c1471 c1476 (by decide) ok1471 ok1476

def c1468 : RCert := RCert.splitP 4 64995 LibAOmega5C19.c1469 c1470
theorem ok1468 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64980, (some 65520), 1, none⟩] c1468 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64980, (some 65520), 1, none⟩] 4 64995 LibAOmega5C19.c1469 c1470 (by decide) LibAOmega5C19.ok1469 ok1470

def c1454 : RCert := RCert.splitP 4 64979 c1455 c1468
theorem ok1454 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 65520), 1, none⟩] c1454 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64438, (some 65520), 1, none⟩] 4 64979 c1455 c1468 (by decide) ok1455 ok1468

def c1452 : RCert := RCert.splitP 4 64437 LibAOmega5C19.c1453 c1454
theorem ok1452 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64434, (some 65520), 1, none⟩] c1452 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨64434, (some 65520), 1, none⟩] 4 64437 LibAOmega5C19.c1453 c1454 (by decide) LibAOmega5C19.ok1453 ok1454

def c1430 : RCert := RCert.splitP 4 64433 c1431 c1452
theorem ok1430 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 65520), 1, none⟩] c1430 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63346, (some 65520), 1, none⟩] 4 64433 c1431 c1452 (by decide) ok1431 ok1452

def c1428 : RCert := RCert.splitP 4 63345 LibAOmega5C18.c1429 c1430
theorem ok1428 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63345, (some 65520), 1, none⟩] c1428 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨63345, (some 65520), 1, none⟩] 4 63345 LibAOmega5C18.c1429 c1430 (by decide) LibAOmega5C18.ok1429 ok1430

def c1410 : RCert := RCert.splitP 4 63344 c1411 c1428
theorem ok1410 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65520), 1, none⟩] c1410 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65520), 1, none⟩] 4 63344 c1411 c1428 (by decide) ok1411 ok1428

def c1409 : RCert := RCert.splitP 4 65520 c1410 LibAOmega5C20.c1489
theorem ok1409 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65522), 1, none⟩] c1409 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 65522), 1, none⟩] 4 65520 c1410 LibAOmega5C20.c1489 (by decide) ok1410 LibAOmega5C20.ok1489

def c1408 : RCert := RCert.splitP 4 65522 c1409 LibAOmega5C20.c1490
theorem ok1408 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 69876), 1, none⟩] c1408 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61168, (some 69876), 1, none⟩] 4 65522 c1409 LibAOmega5C20.c1490 (by decide) ok1409 LibAOmega5C20.ok1490

def c1406 : RCert := RCert.splitP 4 61167 LibAOmega5C18.c1407 c1408
theorem ok1406 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61155, (some 69876), 1, none⟩] c1406 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨61155, (some 69876), 1, none⟩] 4 61167 LibAOmega5C18.c1407 c1408 (by decide) LibAOmega5C18.ok1407 ok1408

def c1336 : RCert := RCert.splitP 4 61154 c1337 c1406
theorem ok1336 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 69876), 1, none⟩] c1336 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52432, (some 69876), 1, none⟩] 4 61154 c1337 c1406 (by decide) ok1337 ok1406

def c1334 : RCert := RCert.splitP 4 52431 LibAOmega5C16.c1335 c1336
theorem ok1334 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52408, (some 69876), 1, none⟩] c1334 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨52408, (some 69876), 1, none⟩] 4 52431 LibAOmega5C16.c1335 c1336 (by decide) LibAOmega5C16.ok1335 ok1336

def c1256 : RCert := RCert.splitP 4 52407 c1257 c1334
theorem ok1256 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69876), 1, none⟩] c1256 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69876), 1, none⟩] 4 52407 c1257 c1334 (by decide) ok1257 ok1334

def c1255 : RCert := RCert.splitP 4 69876 c1256 LibAOmega5C20.c1491
theorem ok1255 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69877), 1, none⟩] c1255 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, (some 69877), 1, none⟩] 4 69876 c1256 LibAOmega5C20.c1491 (by decide) ok1256 LibAOmega5C20.ok1491

def c1254 : RCert := RCert.splitP 4 69877 c1255 LibAOmega5C20.c1492
theorem ok1254 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, none, 1, none⟩] c1254 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34938, none, 1, none⟩] 4 69877 c1255 LibAOmega5C20.c1492 (by decide) ok1255 LibAOmega5C20.ok1492

def c1252 : RCert := RCert.splitP 4 34937 LibAOmega5C14.c1253 c1254
theorem ok1252 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34934, none, 1, none⟩] c1252 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨34934, none, 1, none⟩] 4 34937 LibAOmega5C14.c1253 c1254 (by decide) LibAOmega5C14.ok1253 ok1254

def c1192 : RCert := RCert.splitP 4 34933 c1193 c1252
theorem ok1192 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, none, 1, none⟩] c1192 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17466, none, 1, none⟩] 4 34933 c1193 c1252 (by decide) ok1193 ok1252

def c1190 : RCert := RCert.splitP 4 17465 LibAOmega5C12.c1191 c1192
theorem ok1190 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17462, none, 1, none⟩] c1190 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨17462, none, 1, none⟩] 4 17465 LibAOmega5C12.c1191 c1192 (by decide) LibAOmega5C12.ok1191 ok1192

def c1176 : RCert := RCert.splitP 4 17461 c1177 c1190
theorem ok1176 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, none, 1, none⟩] c1176 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8730, none, 1, none⟩] 4 17461 c1177 c1190 (by decide) ok1177 ok1190

def c1174 : RCert := RCert.splitP 4 8729 LibAOmega5C12.c1175 c1176
theorem ok1174 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8726, none, 1, none⟩] c1174 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨8726, none, 1, none⟩] 4 8729 LibAOmega5C12.c1175 c1176 (by decide) LibAOmega5C12.ok1175 ok1176

def c1172 : RCert := RCert.splitP 4 8725 LibAOmega5C12.c1173 c1174
theorem ok1172 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨4362, none, 1, none⟩] c1172 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨4362, none, 1, none⟩] 4 8725 LibAOmega5C12.c1173 c1174 (by decide) LibAOmega5C12.ok1173 ok1174

def c1170 : RCert := RCert.splitP 4 4361 LibAOmega5C12.c1171 c1172
theorem ok1170 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨4358, none, 1, none⟩] c1170 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨4358, none, 1, none⟩] 4 4361 LibAOmega5C12.c1171 c1172 (by decide) LibAOmega5C12.ok1171 ok1172

def c1168 : RCert := RCert.splitP 4 4357 LibAOmega5C12.c1169 c1170
theorem ok1168 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨2178, none, 1, none⟩] c1168 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨2178, none, 1, none⟩] 4 4357 LibAOmega5C12.c1169 c1170 (by decide) LibAOmega5C12.ok1169 ok1170

def c1166 : RCert := RCert.splitP 4 2177 LibAOmega5C12.c1167 c1168
theorem ok1166 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨2174, none, 1, none⟩] c1166 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨2174, none, 1, none⟩] 4 2177 LibAOmega5C12.c1167 c1168 (by decide) LibAOmega5C12.ok1167 ok1168

def c1164 : RCert := RCert.splitP 4 2173 LibAOmega5C12.c1165 c1166
theorem ok1164 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨1086, none, 1, none⟩] c1164 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨1086, none, 1, none⟩] 4 2173 LibAOmega5C12.c1165 c1166 (by decide) LibAOmega5C12.ok1165 ok1166

def c1162 : RCert := RCert.splitP 4 1085 LibAOmega5C12.c1163 c1164
theorem ok1162 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨1082, none, 1, none⟩] c1162 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨1082, none, 1, none⟩] 4 1085 LibAOmega5C12.c1163 c1164 (by decide) LibAOmega5C12.ok1163 ok1164

def c1160 : RCert := RCert.splitP 4 1081 LibAOmega5C12.c1161 c1162
theorem ok1160 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨540, none, 1, none⟩] c1160 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨540, none, 1, none⟩] 4 1081 LibAOmega5C12.c1161 c1162 (by decide) LibAOmega5C12.ok1161 ok1162

def c1158 : RCert := RCert.splitP 4 539 LibAOmega5C12.c1159 c1160
theorem ok1158 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨526, none, 1, none⟩] c1158 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨526, none, 1, none⟩] 4 539 LibAOmega5C12.c1159 c1160 (by decide) LibAOmega5C12.ok1159 ok1160

def c1156 : RCert := RCert.splitP 4 525 LibAOmega5C12.c1157 c1158
theorem ok1156 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨262, none, 1, none⟩] c1156 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 8, none⟩, ⟨262, none, 1, none⟩] 4 525 LibAOmega5C12.c1157 c1158 (by decide) LibAOmega5C12.ok1157 ok1158

def c1154 : RCert := RCert.splitE 3 7 LibAOmega5C12.c1155 c1156
theorem ok1154 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 7, none⟩, ⟨262, none, 1, none⟩] c1154 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 7, none⟩, ⟨262, none, 1, none⟩] 3 7 LibAOmega5C12.c1155 c1156 (by decide) LibAOmega5C12.ok1155 ok1156

def c1152 : RCert := RCert.splitE 3 6 LibAOmega5C12.c1153 c1154
theorem ok1152 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 6, none⟩, ⟨262, none, 1, none⟩] c1152 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 6, none⟩, ⟨262, none, 1, none⟩] 3 6 LibAOmega5C12.c1153 c1154 (by decide) LibAOmega5C12.ok1153 ok1154

def c1150 : RCert := RCert.splitE 3 5 LibAOmega5C12.c1151 c1152
theorem ok1150 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 5, none⟩, ⟨262, none, 1, none⟩] c1150 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 5, none⟩, ⟨262, none, 1, none⟩] 3 5 LibAOmega5C12.c1151 c1152 (by decide) LibAOmega5C12.ok1151 ok1152

def c1148 : RCert := RCert.splitE 3 4 LibAOmega5C12.c1149 c1150
theorem ok1148 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 4, none⟩, ⟨262, none, 1, none⟩] c1148 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 4, none⟩, ⟨262, none, 1, none⟩] 3 4 LibAOmega5C12.c1149 c1150 (by decide) LibAOmega5C12.ok1149 ok1150

def c1146 : RCert := RCert.splitE 3 3 LibAOmega5C12.c1147 c1148
theorem ok1146 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 3, none⟩, ⟨262, none, 1, none⟩] c1146 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 3, none⟩, ⟨262, none, 1, none⟩] 3 3 LibAOmega5C12.c1147 c1148 (by decide) LibAOmega5C12.ok1147 ok1148

def c1144 : RCert := RCert.splitE 3 2 LibAOmega5C12.c1145 c1146
theorem ok1144 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 2, none⟩, ⟨262, none, 1, none⟩] c1144 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 2, none⟩, ⟨262, none, 1, none⟩] 3 2 LibAOmega5C12.c1145 c1146 (by decide) LibAOmega5C12.ok1145 ok1146

def c1142 : RCert := RCert.splitE 3 1 LibAOmega5C12.c1143 c1144
theorem ok1142 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 1, none⟩, ⟨262, none, 1, none⟩] c1142 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 1, none⟩, ⟨262, none, 1, none⟩] 3 1 LibAOmega5C12.c1143 c1144 (by decide) LibAOmega5C12.ok1143 ok1144

def c1140 : RCert := RCert.splitP 4 261 LibAOmega5C12.c1141 c1142
theorem ok1140 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 1, none⟩, ⟨257, none, 1, none⟩] c1140 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 1, none⟩, ⟨257, none, 1, none⟩] 4 261 LibAOmega5C12.c1141 c1142 (by decide) LibAOmega5C12.ok1141 ok1142

def c1139 : RCert := RCert.tight 3 c1140
theorem ok1139 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] c1139 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨256, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 3 c1140 (by decide) ok1140

def c1137 : RCert := RCert.splitP 3 255 LibAOmega5C12.c1138 c1139
theorem ok1137 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨254, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] c1137 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨254, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 3 255 LibAOmega5C12.c1138 c1139 (by decide) LibAOmega5C12.ok1138 ok1139

def c1135 : RCert := RCert.splitP 3 253 LibAOmega5C12.c1136 c1137
theorem ok1135 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] c1135 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 256), 1, none⟩, ⟨256, none, 1, none⟩] 3 253 LibAOmega5C12.c1136 c1137 (by decide) LibAOmega5C12.ok1136 ok1137

def c1530 : RCert := RCert.splitP 4 7083 LibAOmega5C20.c1531 LibAOmega5C20.c1532
theorem ok1530 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7620), 1, none⟩] c1530 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7620), 1, none⟩] 4 7083 LibAOmega5C20.c1531 LibAOmega5C20.c1532 (by decide) LibAOmega5C20.ok1531 LibAOmega5C20.ok1532

def c1529 : RCert := RCert.splitP 4 7620 c1530 LibAOmega5C20.c1533
theorem ok1529 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7632), 1, none⟩] c1529 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 7632), 1, none⟩] 4 7620 c1530 LibAOmega5C20.c1533 (by decide) ok1530 LibAOmega5C20.ok1533

def c1536 : RCert := RCert.splitP 4 8178 LibAOmega5C20.c1537 LibAOmega5C20.c1538
theorem ok1536 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7638, (some 8718), 1, none⟩] c1536 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7638, (some 8718), 1, none⟩] 4 8178 LibAOmega5C20.c1537 LibAOmega5C20.c1538 (by decide) LibAOmega5C20.ok1537 LibAOmega5C20.ok1538

def c1534 : RCert := RCert.splitP 4 7637 LibAOmega5C20.c1535 c1536
theorem ok1534 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7633, (some 8718), 1, none⟩] c1534 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨7633, (some 8718), 1, none⟩] 4 7637 LibAOmega5C20.c1535 c1536 (by decide) LibAOmega5C20.ok1535 ok1536

def c1528 : RCert := RCert.splitP 4 7632 c1529 c1534
theorem ok1528 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 8718), 1, none⟩] c1528 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6546, (some 8718), 1, none⟩] 4 7632 c1529 c1534 (by decide) ok1529 ok1534

def c1526 : RCert := RCert.splitP 4 6545 LibAOmega5C20.c1527 c1528
theorem ok1526 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6541, (some 8718), 1, none⟩] c1526 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨6541, (some 8718), 1, none⟩] 4 6545 LibAOmega5C20.c1527 c1528 (by decide) LibAOmega5C20.ok1527 ok1528

def c1524 : RCert := RCert.splitP 4 6540 LibAOmega5C20.c1525 c1526
theorem ok1524 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8718), 1, none⟩] c1524 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8718), 1, none⟩] 4 6540 LibAOmega5C20.c1525 c1526 (by decide) LibAOmega5C20.ok1525 ok1526

def c1523 : RCert := RCert.splitP 4 8718 c1524 LibAOmega5C20.c1539
theorem ok1523 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8725), 1, none⟩] c1523 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, (some 8725), 1, none⟩] 4 8718 c1524 LibAOmega5C20.c1539 (by decide) ok1524 LibAOmega5C20.ok1539

def c1549 : RCert := RCert.splitP 4 9270 LibAOmega5C20.c1550 LibAOmega5C20.c1551
theorem ok1549 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 9810), 1, none⟩] c1549 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 9810), 1, none⟩] 4 9270 LibAOmega5C20.c1550 LibAOmega5C20.c1551 (by decide) LibAOmega5C20.ok1550 LibAOmega5C20.ok1551

def c1548 : RCert := RCert.splitP 4 9810 c1549 LibAOmega5C20.c1552
theorem ok1548 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10890), 1, none⟩] c1548 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10890), 1, none⟩] 4 9810 c1549 LibAOmega5C20.c1552 (by decide) ok1549 LibAOmega5C20.ok1552

def c1547 : RCert := RCert.splitP 4 10890 c1548 LibAOmega5C20.c1553
theorem ok1547 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10896), 1, none⟩] c1547 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 10896), 1, none⟩] 4 10890 c1548 LibAOmega5C20.c1553 (by decide) ok1548 LibAOmega5C20.ok1553

def c1546 : RCert := RCert.splitP 4 10896 c1547 LibAOmega5C20.c1554
theorem ok1546 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13062), 1, none⟩] c1546 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13062), 1, none⟩] 4 10896 c1547 LibAOmega5C20.c1554 (by decide) ok1547 LibAOmega5C20.ok1554

def c1545 : RCert := RCert.splitP 4 13062 c1546 LibAOmega5C20.c1555
theorem ok1545 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13089), 1, none⟩] c1545 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 13089), 1, none⟩] 4 13062 c1546 LibAOmega5C20.c1555 (by decide) ok1546 LibAOmega5C20.ok1555

def c1544 : RCert := RCert.splitP 4 13089 c1545 LibAOmega5C20.c1556
theorem ok1544 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17448), 1, none⟩] c1544 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17448), 1, none⟩] 4 13089 c1545 LibAOmega5C20.c1556 (by decide) ok1545 LibAOmega5C20.ok1556

def c1543 : RCert := RCert.splitP 4 17448 c1544 LibAOmega5C20.c1557
theorem ok1543 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17461), 1, none⟩] c1543 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, (some 17461), 1, none⟩] 4 17448 c1544 LibAOmega5C20.c1557 (by decide) ok1544 LibAOmega5C20.ok1557

def c1542 : RCert := RCert.splitP 4 17461 c1543 LibAOmega5C20.c1558
theorem ok1542 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, none, 1, none⟩] c1542 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8730, none, 1, none⟩] 4 17461 c1543 LibAOmega5C20.c1558 (by decide) ok1543 LibAOmega5C20.ok1558

def c1540 : RCert := RCert.splitP 4 8729 LibAOmega5C20.c1541 c1542
theorem ok1540 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8726, none, 1, none⟩] c1540 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨8726, none, 1, none⟩] 4 8729 LibAOmega5C20.c1541 c1542 (by decide) LibAOmega5C20.ok1541 ok1542

def c1522 : RCert := RCert.splitP 4 8725 c1523 c1540
theorem ok1522 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, none, 1, none⟩] c1522 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4362, none, 1, none⟩] 4 8725 c1523 c1540 (by decide) ok1523 ok1540

def c1520 : RCert := RCert.splitP 4 4361 LibAOmega5C20.c1521 c1522
theorem ok1520 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4358, none, 1, none⟩] c1520 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨4358, none, 1, none⟩] 4 4361 LibAOmega5C20.c1521 c1522 (by decide) LibAOmega5C20.ok1521 ok1522

def c1518 : RCert := RCert.splitP 4 4357 LibAOmega5C20.c1519 c1520
theorem ok1518 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2178, none, 1, none⟩] c1518 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2178, none, 1, none⟩] 4 4357 LibAOmega5C20.c1519 c1520 (by decide) LibAOmega5C20.ok1519 ok1520

def c1516 : RCert := RCert.splitP 4 2177 LibAOmega5C20.c1517 c1518
theorem ok1516 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2174, none, 1, none⟩] c1516 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨2174, none, 1, none⟩] 4 2177 LibAOmega5C20.c1517 c1518 (by decide) LibAOmega5C20.ok1517 ok1518

def c1514 : RCert := RCert.splitP 4 2173 LibAOmega5C20.c1515 c1516
theorem ok1514 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1086, none, 1, none⟩] c1514 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1086, none, 1, none⟩] 4 2173 LibAOmega5C20.c1515 c1516 (by decide) LibAOmega5C20.ok1515 ok1516

def c1512 : RCert := RCert.splitP 4 1085 LibAOmega5C20.c1513 c1514
theorem ok1512 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1082, none, 1, none⟩] c1512 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨1082, none, 1, none⟩] 4 1085 LibAOmega5C20.c1513 c1514 (by decide) LibAOmega5C20.ok1513 ok1514

def c1510 : RCert := RCert.splitP 4 1081 LibAOmega5C20.c1511 c1512
theorem ok1510 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨540, none, 1, none⟩] c1510 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨540, none, 1, none⟩] 4 1081 LibAOmega5C20.c1511 c1512 (by decide) LibAOmega5C20.ok1511 ok1512

def c1508 : RCert := RCert.splitP 4 539 LibAOmega5C20.c1509 c1510
theorem ok1508 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨538, none, 1, none⟩] c1508 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨538, none, 1, none⟩] 4 539 LibAOmega5C20.c1509 c1510 (by decide) LibAOmega5C20.ok1509 ok1510

def c1506 : RCert := RCert.splitP 4 537 LibAOmega5C20.c1507 c1508
theorem ok1506 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] c1506 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, (some 4)⟩, ⟨268, none, 1, none⟩] 4 537 LibAOmega5C20.c1507 c1508 (by decide) LibAOmega5C20.ok1507 ok1508

def c1589 : RCert := RCert.splitP 4 7083 LibAOmega5C20.c1590 LibAOmega5C20.c1591
theorem ok1589 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7620), 1, none⟩] c1589 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7620), 1, none⟩] 4 7083 LibAOmega5C20.c1590 LibAOmega5C20.c1591 (by decide) LibAOmega5C20.ok1590 LibAOmega5C20.ok1591

def c1588 : RCert := RCert.splitP 4 7620 c1589 LibAOmega5C20.c1592
theorem ok1588 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7632), 1, none⟩] c1588 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 7632), 1, none⟩] 4 7620 c1589 LibAOmega5C20.c1592 (by decide) ok1589 LibAOmega5C20.ok1592

def c1595 : RCert := RCert.splitP 4 8178 LibAOmega5C20.c1596 LibAOmega5C20.c1597
theorem ok1595 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨7638, (some 8718), 1, none⟩] c1595 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨7638, (some 8718), 1, none⟩] 4 8178 LibAOmega5C20.c1596 LibAOmega5C20.c1597 (by decide) LibAOmega5C20.ok1596 LibAOmega5C20.ok1597

def c1593 : RCert := RCert.splitP 4 7637 LibAOmega5C20.c1594 c1595
theorem ok1593 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨7633, (some 8718), 1, none⟩] c1593 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨7633, (some 8718), 1, none⟩] 4 7637 LibAOmega5C20.c1594 c1595 (by decide) LibAOmega5C20.ok1594 ok1595

def c1587 : RCert := RCert.splitP 4 7632 c1588 c1593
theorem ok1587 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 8718), 1, none⟩] c1587 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6546, (some 8718), 1, none⟩] 4 7632 c1588 c1593 (by decide) ok1588 ok1593

def c1585 : RCert := RCert.splitP 4 6545 LibAOmega5C20.c1586 c1587
theorem ok1585 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6541, (some 8718), 1, none⟩] c1585 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨6541, (some 8718), 1, none⟩] 4 6545 LibAOmega5C20.c1586 c1587 (by decide) LibAOmega5C20.ok1586 ok1587

def c1583 : RCert := RCert.splitP 4 6540 LibAOmega5C20.c1584 c1585
theorem ok1583 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8718), 1, none⟩] c1583 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8718), 1, none⟩] 4 6540 LibAOmega5C20.c1584 c1585 (by decide) LibAOmega5C20.ok1584 ok1585

def c1582 : RCert := RCert.splitP 4 8718 c1583 LibAOmega5C20.c1598
theorem ok1582 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8725), 1, none⟩] c1582 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, (some 8725), 1, none⟩] 4 8718 c1583 LibAOmega5C20.c1598 (by decide) ok1583 LibAOmega5C20.ok1598

def c1608 : RCert := RCert.splitP 4 9270 LibAOmega5C21.c1609 LibAOmega5C21.c1610
theorem ok1608 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 9810), 1, none⟩] c1608 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 9810), 1, none⟩] 4 9270 LibAOmega5C21.c1609 LibAOmega5C21.c1610 (by decide) LibAOmega5C21.ok1609 LibAOmega5C21.ok1610

def c1607 : RCert := RCert.splitP 4 9810 c1608 LibAOmega5C21.c1611
theorem ok1607 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10890), 1, none⟩] c1607 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10890), 1, none⟩] 4 9810 c1608 LibAOmega5C21.c1611 (by decide) ok1608 LibAOmega5C21.ok1611

def c1606 : RCert := RCert.splitP 4 10890 c1607 LibAOmega5C21.c1612
theorem ok1606 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10896), 1, none⟩] c1606 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 10896), 1, none⟩] 4 10890 c1607 LibAOmega5C21.c1612 (by decide) ok1607 LibAOmega5C21.ok1612

def c1605 : RCert := RCert.splitP 4 10896 c1606 LibAOmega5C21.c1613
theorem ok1605 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13062), 1, none⟩] c1605 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13062), 1, none⟩] 4 10896 c1606 LibAOmega5C21.c1613 (by decide) ok1606 LibAOmega5C21.ok1613

def c1604 : RCert := RCert.splitP 4 13062 c1605 LibAOmega5C21.c1614
theorem ok1604 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13089), 1, none⟩] c1604 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 13089), 1, none⟩] 4 13062 c1605 LibAOmega5C21.c1614 (by decide) ok1605 LibAOmega5C21.ok1614

def c1603 : RCert := RCert.splitP 4 13089 c1604 LibAOmega5C21.c1615
theorem ok1603 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] c1603 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17448), 1, none⟩] 4 13089 c1604 LibAOmega5C21.c1615 (by decide) ok1604 LibAOmega5C21.ok1615

def c1602 : RCert := RCert.splitP 4 17448 c1603 LibAOmega5C21.c1616
theorem ok1602 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] c1602 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, (some 17461), 1, none⟩] 4 17448 c1603 LibAOmega5C21.c1616 (by decide) ok1603 LibAOmega5C21.ok1616

def c1601 : RCert := RCert.splitP 4 17461 c1602 LibAOmega5C21.c1617
theorem ok1601 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, none, 1, none⟩] c1601 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8730, none, 1, none⟩] 4 17461 c1602 LibAOmega5C21.c1617 (by decide) ok1602 LibAOmega5C21.ok1617

def c1599 : RCert := RCert.splitP 4 8729 LibAOmega5C20.c1600 c1601
theorem ok1599 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8726, none, 1, none⟩] c1599 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨8726, none, 1, none⟩] 4 8729 LibAOmega5C20.c1600 c1601 (by decide) LibAOmega5C20.ok1600 ok1601

def c1581 : RCert := RCert.splitP 4 8725 c1582 c1599
theorem ok1581 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, none, 1, none⟩] c1581 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4362, none, 1, none⟩] 4 8725 c1582 c1599 (by decide) ok1582 ok1599

def c1579 : RCert := RCert.splitP 4 4361 LibAOmega5C20.c1580 c1581
theorem ok1579 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4358, none, 1, none⟩] c1579 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨4358, none, 1, none⟩] 4 4361 LibAOmega5C20.c1580 c1581 (by decide) LibAOmega5C20.ok1580 ok1581

def c1577 : RCert := RCert.splitP 4 4357 LibAOmega5C20.c1578 c1579
theorem ok1577 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨2178, none, 1, none⟩] c1577 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨2178, none, 1, none⟩] 4 4357 LibAOmega5C20.c1578 c1579 (by decide) LibAOmega5C20.ok1578 ok1579

def c1575 : RCert := RCert.splitP 4 2177 LibAOmega5C20.c1576 c1577
theorem ok1575 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨2174, none, 1, none⟩] c1575 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨2174, none, 1, none⟩] 4 2177 LibAOmega5C20.c1576 c1577 (by decide) LibAOmega5C20.ok1576 ok1577

def c1573 : RCert := RCert.splitP 4 2173 LibAOmega5C20.c1574 c1575
theorem ok1573 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨1086, none, 1, none⟩] c1573 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨1086, none, 1, none⟩] 4 2173 LibAOmega5C20.c1574 c1575 (by decide) LibAOmega5C20.ok1574 ok1575

def c1571 : RCert := RCert.splitP 4 1085 LibAOmega5C20.c1572 c1573
theorem ok1571 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨1082, none, 1, none⟩] c1571 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨1082, none, 1, none⟩] 4 1085 LibAOmega5C20.c1572 c1573 (by decide) LibAOmega5C20.ok1572 ok1573

def c1569 : RCert := RCert.splitP 4 1081 LibAOmega5C20.c1570 c1571
theorem ok1569 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨540, none, 1, none⟩] c1569 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨540, none, 1, none⟩] 4 1081 LibAOmega5C20.c1570 c1571 (by decide) LibAOmega5C20.ok1570 ok1571

def c1567 : RCert := RCert.splitP 4 539 LibAOmega5C20.c1568 c1569
theorem ok1567 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨538, none, 1, none⟩] c1567 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨538, none, 1, none⟩] 4 539 LibAOmega5C20.c1568 c1569 (by decide) LibAOmega5C20.ok1568 ok1569

def c1565 : RCert := RCert.splitP 4 537 LibAOmega5C20.c1566 c1567
theorem ok1565 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨268, none, 1, none⟩] c1565 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 8, none⟩, ⟨268, none, 1, none⟩] 4 537 LibAOmega5C20.c1566 c1567 (by decide) LibAOmega5C20.ok1566 ok1567

def c1563 : RCert := RCert.splitE 3 7 LibAOmega5C20.c1564 c1565
theorem ok1563 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 7, none⟩, ⟨268, none, 1, none⟩] c1563 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 7, none⟩, ⟨268, none, 1, none⟩] 3 7 LibAOmega5C20.c1564 c1565 (by decide) LibAOmega5C20.ok1564 ok1565

def c1561 : RCert := RCert.splitE 3 6 LibAOmega5C20.c1562 c1563
theorem ok1561 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] c1561 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 6, none⟩, ⟨268, none, 1, none⟩] 3 6 LibAOmega5C20.c1562 c1563 (by decide) LibAOmega5C20.ok1562 ok1563

def c1559 : RCert := RCert.splitE 3 5 LibAOmega5C20.c1560 c1561
theorem ok1559 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 5, none⟩, ⟨268, none, 1, none⟩] c1559 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 5, none⟩, ⟨268, none, 1, none⟩] 3 5 LibAOmega5C20.c1560 c1561 (by decide) LibAOmega5C20.ok1560 ok1561

def c1505 : RCert := RCert.splitE 3 4 c1506 c1559
theorem ok1505 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] c1505 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 4, none⟩, ⟨268, none, 1, none⟩] 3 4 c1506 c1559 (by decide) ok1506 ok1559

def c1503 : RCert := RCert.splitE 3 3 LibAOmega5C20.c1504 c1505
theorem ok1503 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 3, none⟩, ⟨268, none, 1, none⟩] c1503 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 3, none⟩, ⟨268, none, 1, none⟩] 3 3 LibAOmega5C20.c1504 c1505 (by decide) LibAOmega5C20.ok1504 ok1505

def c1501 : RCert := RCert.splitE 3 2 LibAOmega5C20.c1502 c1503
theorem ok1501 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] c1501 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 2, none⟩, ⟨268, none, 1, none⟩] 3 2 LibAOmega5C20.c1502 c1503 (by decide) LibAOmega5C20.ok1502 ok1503

def c1499 : RCert := RCert.splitE 3 1 LibAOmega5C20.c1500 c1501
theorem ok1499 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] c1499 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 1, none⟩, ⟨268, none, 1, none⟩] 3 1 LibAOmega5C20.c1500 c1501 (by decide) LibAOmega5C20.ok1500 ok1501

def c1497 : RCert := RCert.splitP 4 267 LibAOmega5C20.c1498 c1499
theorem ok1497 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 1, none⟩, ⟨263, none, 1, none⟩] c1497 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 1, none⟩, ⟨263, none, 1, none⟩] 4 267 LibAOmega5C20.c1498 c1499 (by decide) LibAOmega5C20.ok1498 ok1499

def c1496 : RCert := RCert.tight 3 c1497
theorem ok1496 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] c1496 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨262, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] 3 c1497 (by decide) ok1497

def c1494 : RCert := RCert.splitP 3 261 LibAOmega5C20.c1495 c1496
theorem ok1494 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨257, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] c1494 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨257, (some 262), 1, none⟩, ⟨258, none, 1, none⟩] 3 261 LibAOmega5C20.c1495 c1496 (by decide) LibAOmega5C20.ok1495 ok1496

def c1493 : RCert := RCert.tight 3 c1494
theorem ok1493 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨257, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] c1493 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨257, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] 3 c1494 (by decide) ok1494

def c1134 : RCert := RCert.splitP 3 256 c1135 c1493
theorem ok1134 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] c1134 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 262), 1, none⟩, ⟨256, none, 1, none⟩] 3 256 c1135 c1493 (by decide) ok1135 ok1493

def c1133 : RCert := RCert.splitP 3 262 c1134 LibAOmega5C21.c1618
theorem ok1133 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 266), 1, none⟩, ⟨256, none, 1, none⟩] c1133 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 266), 1, none⟩, ⟨256, none, 1, none⟩] 3 262 c1134 LibAOmega5C21.c1618 (by decide) ok1134 LibAOmega5C21.ok1618

def c1642 : RCert := RCert.splitP 4 4405 LibAOmega5C21.c1643 LibAOmega5C21.c1644
theorem ok1642 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, none, 1, none⟩] c1642 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2202, none, 1, none⟩] 4 4405 LibAOmega5C21.c1643 LibAOmega5C21.c1644 (by decide) LibAOmega5C21.ok1643 LibAOmega5C21.ok1644

def c1640 : RCert := RCert.splitP 4 2201 LibAOmega5C21.c1641 c1642
theorem ok1640 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, none, 1, none⟩] c1640 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨2194, none, 1, none⟩] 4 2201 LibAOmega5C21.c1641 c1642 (by decide) LibAOmega5C21.ok1641 ok1642

def c1638 : RCert := RCert.splitP 4 2193 LibAOmega5C21.c1639 c1640
theorem ok1638 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, none, 1, none⟩] c1638 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1096, none, 1, none⟩] 4 2193 LibAOmega5C21.c1639 c1640 (by decide) LibAOmega5C21.ok1639 ok1640

def c1636 : RCert := RCert.splitP 4 1095 LibAOmega5C21.c1637 c1638
theorem ok1636 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, none, 1, none⟩] c1636 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨1094, none, 1, none⟩] 4 1095 LibAOmega5C21.c1637 c1638 (by decide) LibAOmega5C21.ok1637 ok1638

def c1634 : RCert := RCert.splitP 4 1093 LibAOmega5C21.c1635 c1636
theorem ok1634 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, none, 1, none⟩] c1634 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨546, none, 1, none⟩] 4 1093 LibAOmega5C21.c1635 c1636 (by decide) LibAOmega5C21.ok1635 ok1636

def c1632 : RCert := RCert.splitP 4 545 LibAOmega5C21.c1633 c1634
theorem ok1632 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, none, 1, none⟩] c1632 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨542, none, 1, none⟩] 4 545 LibAOmega5C21.c1633 c1634 (by decide) LibAOmega5C21.ok1633 ok1634

def c1630 : RCert := RCert.splitP 4 541 LibAOmega5C21.c1631 c1632
theorem ok1630 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] c1630 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, (some 1)⟩, ⟨270, none, 1, none⟩] 4 541 LibAOmega5C21.c1631 c1632 (by decide) LibAOmega5C21.ok1631 ok1632

def c1679 : RCert := RCert.splitP 4 4957 LibAOmega5C21.c1680 LibAOmega5C21.c1681
theorem ok1679 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 5506), 1, none⟩] c1679 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 5506), 1, none⟩] 4 4957 LibAOmega5C21.c1680 LibAOmega5C21.c1681 (by decide) LibAOmega5C21.ok1680 LibAOmega5C21.ok1681

def c1678 : RCert := RCert.splitP 4 5506 c1679 LibAOmega5C21.c1682
theorem ok1678 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 5507), 1, none⟩] c1678 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 5507), 1, none⟩] 4 5506 c1679 LibAOmega5C21.c1682 (by decide) ok1679 LibAOmega5C21.ok1682

def c1677 : RCert := RCert.splitP 4 5507 c1678 LibAOmega5C21.c1683
theorem ok1677 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 6606), 1, none⟩] c1677 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 6606), 1, none⟩] 4 5507 c1678 LibAOmega5C21.c1683 (by decide) ok1678 LibAOmega5C21.ok1683

def c1676 : RCert := RCert.splitP 4 6606 c1677 LibAOmega5C21.c1684
theorem ok1676 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 6607), 1, none⟩] c1676 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 6607), 1, none⟩] 4 6606 c1677 LibAOmega5C21.c1684 (by decide) ok1677 LibAOmega5C21.ok1684

def c1675 : RCert := RCert.splitP 4 6607 c1676 LibAOmega5C21.c1685
theorem ok1675 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 8806), 1, none⟩] c1675 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 8806), 1, none⟩] 4 6607 c1676 LibAOmega5C21.c1685 (by decide) ok1676 LibAOmega5C21.ok1685

def c1674 : RCert := RCert.splitP 4 8806 c1675 LibAOmega5C21.c1686
theorem ok1674 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 8817), 1, none⟩] c1674 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, (some 8817), 1, none⟩] 4 8806 c1675 LibAOmega5C21.c1686 (by decide) ok1675 LibAOmega5C21.ok1686

def c1673 : RCert := RCert.splitP 4 8817 c1674 LibAOmega5C21.c1687
theorem ok1673 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, none, 1, none⟩] c1673 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4408, none, 1, none⟩] 4 8817 c1674 LibAOmega5C21.c1687 (by decide) ok1674 LibAOmega5C21.ok1687

def c1671 : RCert := RCert.splitP 4 4407 LibAOmega5C21.c1672 c1673
theorem ok1671 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4406, none, 1, none⟩] c1671 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨4406, none, 1, none⟩] 4 4407 LibAOmega5C21.c1672 c1673 (by decide) LibAOmega5C21.ok1672 ok1673

def c1669 : RCert := RCert.splitP 4 4405 LibAOmega5C21.c1670 c1671
theorem ok1669 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, none, 1, none⟩] c1669 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2202, none, 1, none⟩] 4 4405 LibAOmega5C21.c1670 c1671 (by decide) LibAOmega5C21.ok1670 ok1671

def c1667 : RCert := RCert.splitP 4 2201 LibAOmega5C21.c1668 c1669
theorem ok1667 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, none, 1, none⟩] c1667 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨2194, none, 1, none⟩] 4 2201 LibAOmega5C21.c1668 c1669 (by decide) LibAOmega5C21.ok1668 ok1669

def c1665 : RCert := RCert.splitP 4 2193 LibAOmega5C21.c1666 c1667
theorem ok1665 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, none, 1, none⟩] c1665 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1096, none, 1, none⟩] 4 2193 LibAOmega5C21.c1666 c1667 (by decide) LibAOmega5C21.ok1666 ok1667

def c1663 : RCert := RCert.splitP 4 1095 LibAOmega5C21.c1664 c1665
theorem ok1663 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, none, 1, none⟩] c1663 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨1094, none, 1, none⟩] 4 1095 LibAOmega5C21.c1664 c1665 (by decide) LibAOmega5C21.ok1664 ok1665

def c1661 : RCert := RCert.splitP 4 1093 LibAOmega5C21.c1662 c1663
theorem ok1661 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨546, none, 1, none⟩] c1661 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨546, none, 1, none⟩] 4 1093 LibAOmega5C21.c1662 c1663 (by decide) LibAOmega5C21.ok1662 ok1663

def c1659 : RCert := RCert.splitP 4 545 LibAOmega5C21.c1660 c1661
theorem ok1659 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨542, none, 1, none⟩] c1659 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨542, none, 1, none⟩] 4 545 LibAOmega5C21.c1660 c1661 (by decide) LibAOmega5C21.ok1660 ok1661

def c1657 : RCert := RCert.splitP 4 541 LibAOmega5C21.c1658 c1659
theorem ok1657 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨270, none, 1, none⟩] c1657 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 8, none⟩, ⟨270, none, 1, none⟩] 4 541 LibAOmega5C21.c1658 c1659 (by decide) LibAOmega5C21.ok1658 ok1659

def c1655 : RCert := RCert.splitE 3 7 LibAOmega5C21.c1656 c1657
theorem ok1655 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 7, none⟩, ⟨270, none, 1, none⟩] c1655 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 7, none⟩, ⟨270, none, 1, none⟩] 3 7 LibAOmega5C21.c1656 c1657 (by decide) LibAOmega5C21.ok1656 ok1657

def c1653 : RCert := RCert.splitE 3 6 LibAOmega5C21.c1654 c1655
theorem ok1653 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] c1653 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 6, none⟩, ⟨270, none, 1, none⟩] 3 6 LibAOmega5C21.c1654 c1655 (by decide) LibAOmega5C21.ok1654 ok1655

def c1651 : RCert := RCert.splitE 3 5 LibAOmega5C21.c1652 c1653
theorem ok1651 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 5, none⟩, ⟨270, none, 1, none⟩] c1651 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 5, none⟩, ⟨270, none, 1, none⟩] 3 5 LibAOmega5C21.c1652 c1653 (by decide) LibAOmega5C21.ok1652 ok1653

def c1649 : RCert := RCert.splitE 3 4 LibAOmega5C21.c1650 c1651
theorem ok1649 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] c1649 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 4, none⟩, ⟨270, none, 1, none⟩] 3 4 LibAOmega5C21.c1650 c1651 (by decide) LibAOmega5C21.ok1650 ok1651

def c1647 : RCert := RCert.splitE 3 3 LibAOmega5C21.c1648 c1649
theorem ok1647 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 3, none⟩, ⟨270, none, 1, none⟩] c1647 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 3, none⟩, ⟨270, none, 1, none⟩] 3 3 LibAOmega5C21.c1648 c1649 (by decide) LibAOmega5C21.ok1648 ok1649

def c1645 : RCert := RCert.splitE 3 2 LibAOmega5C21.c1646 c1647
theorem ok1645 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] c1645 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 2, none⟩, ⟨270, none, 1, none⟩] 3 2 LibAOmega5C21.c1646 c1647 (by decide) LibAOmega5C21.ok1646 ok1647

def c1629 : RCert := RCert.splitE 3 1 c1630 c1645
theorem ok1629 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] c1629 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 268), 1, none⟩, ⟨270, none, 1, none⟩] 3 1 c1630 c1645 (by decide) ok1630 ok1645

def c1628 : RCert := RCert.splitP 3 268 c1629 LibAOmega5C21.c1688
theorem ok1628 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 269), 1, none⟩, ⟨270, none, 1, none⟩] c1628 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 269), 1, none⟩, ⟨270, none, 1, none⟩] 3 268 c1629 LibAOmega5C21.c1688 (by decide) ok1629 LibAOmega5C21.ok1688

def c1715 : RCert := RCert.splitP 4 4473 LibAOmega5C21.c1716 LibAOmega5C21.c1717
theorem ok1715 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2236, none, 1, none⟩] c1715 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2236, none, 1, none⟩] 4 4473 LibAOmega5C21.c1716 LibAOmega5C21.c1717 (by decide) LibAOmega5C21.ok1716 LibAOmega5C21.ok1717

def c1713 : RCert := RCert.splitP 4 2235 LibAOmega5C21.c1714 c1715
theorem ok1713 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2234, none, 1, none⟩] c1713 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨2234, none, 1, none⟩] 4 2235 LibAOmega5C21.c1714 c1715 (by decide) LibAOmega5C21.ok1714 ok1715

def c1711 : RCert := RCert.splitP 4 2233 LibAOmega5C21.c1712 c1713
theorem ok1711 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1116, none, 1, none⟩] c1711 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1116, none, 1, none⟩] 4 2233 LibAOmega5C21.c1712 c1713 (by decide) LibAOmega5C21.ok1712 ok1713

def c1709 : RCert := RCert.splitP 4 1115 LibAOmega5C21.c1710 c1711
theorem ok1709 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1114, none, 1, none⟩] c1709 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨1114, none, 1, none⟩] 4 1115 LibAOmega5C21.c1710 c1711 (by decide) LibAOmega5C21.ok1710 ok1711

def c1707 : RCert := RCert.splitP 4 1113 LibAOmega5C21.c1708 c1709
theorem ok1707 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨556, none, 1, none⟩] c1707 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨556, none, 1, none⟩] 4 1113 LibAOmega5C21.c1708 c1709 (by decide) LibAOmega5C21.ok1708 ok1709

def c1705 : RCert := RCert.splitP 4 555 LibAOmega5C21.c1706 c1707
theorem ok1705 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨554, none, 1, none⟩] c1705 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨554, none, 1, none⟩] 4 555 LibAOmega5C21.c1706 c1707 (by decide) LibAOmega5C21.ok1706 ok1707

def c1703 : RCert := RCert.splitP 4 553 LibAOmega5C21.c1704 c1705
theorem ok1703 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨276, none, 1, none⟩] c1703 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, (some 6)⟩, ⟨276, none, 1, none⟩] 4 553 LibAOmega5C21.c1704 c1705 (by decide) LibAOmega5C21.ok1704 ok1705

def c1732 : RCert := RCert.splitP 4 4473 LibAOmega5C21.c1733 LibAOmega5C21.c1734
theorem ok1732 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, none, 1, none⟩] c1732 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2236, none, 1, none⟩] 4 4473 LibAOmega5C21.c1733 LibAOmega5C21.c1734 (by decide) LibAOmega5C21.ok1733 LibAOmega5C21.ok1734

def c1730 : RCert := RCert.splitP 4 2235 LibAOmega5C21.c1731 c1732
theorem ok1730 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, none, 1, none⟩] c1730 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨2234, none, 1, none⟩] 4 2235 LibAOmega5C21.c1731 c1732 (by decide) LibAOmega5C21.ok1731 ok1732

def c1728 : RCert := RCert.splitP 4 2233 LibAOmega5C21.c1729 c1730
theorem ok1728 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, none, 1, none⟩] c1728 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1116, none, 1, none⟩] 4 2233 LibAOmega5C21.c1729 c1730 (by decide) LibAOmega5C21.ok1729 ok1730

def c1726 : RCert := RCert.splitP 4 1115 LibAOmega5C21.c1727 c1728
theorem ok1726 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, none, 1, none⟩] c1726 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨1114, none, 1, none⟩] 4 1115 LibAOmega5C21.c1727 c1728 (by decide) LibAOmega5C21.ok1727 ok1728

def c1724 : RCert := RCert.splitP 4 1113 LibAOmega5C21.c1725 c1726
theorem ok1724 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨556, none, 1, none⟩] c1724 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨556, none, 1, none⟩] 4 1113 LibAOmega5C21.c1725 c1726 (by decide) LibAOmega5C21.ok1725 ok1726

def c1722 : RCert := RCert.splitP 4 555 LibAOmega5C21.c1723 c1724
theorem ok1722 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨554, none, 1, none⟩] c1722 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨554, none, 1, none⟩] 4 555 LibAOmega5C21.c1723 c1724 (by decide) LibAOmega5C21.ok1723 ok1724

def c1720 : RCert := RCert.splitP 4 553 LibAOmega5C21.c1721 c1722
theorem ok1720 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨276, none, 1, none⟩] c1720 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 8, none⟩, ⟨276, none, 1, none⟩] 4 553 LibAOmega5C21.c1721 c1722 (by decide) LibAOmega5C21.ok1721 ok1722

def c1718 : RCert := RCert.splitE 3 7 LibAOmega5C21.c1719 c1720
theorem ok1718 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 7, none⟩, ⟨276, none, 1, none⟩] c1718 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 7, none⟩, ⟨276, none, 1, none⟩] 3 7 LibAOmega5C21.c1719 c1720 (by decide) LibAOmega5C21.ok1719 ok1720

def c1702 : RCert := RCert.splitE 3 6 c1703 c1718
theorem ok1702 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] c1702 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 6, none⟩, ⟨276, none, 1, none⟩] 3 6 c1703 c1718 (by decide) ok1703 ok1718

def c1700 : RCert := RCert.splitE 3 5 LibAOmega5C21.c1701 c1702
theorem ok1700 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 5, none⟩, ⟨276, none, 1, none⟩] c1700 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 5, none⟩, ⟨276, none, 1, none⟩] 3 5 LibAOmega5C21.c1701 c1702 (by decide) LibAOmega5C21.ok1701 ok1702

def c1698 : RCert := RCert.splitE 3 4 LibAOmega5C21.c1699 c1700
theorem ok1698 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] c1698 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 4, none⟩, ⟨276, none, 1, none⟩] 3 4 LibAOmega5C21.c1699 c1700 (by decide) LibAOmega5C21.ok1699 ok1700

def c1696 : RCert := RCert.splitE 3 3 LibAOmega5C21.c1697 c1698
theorem ok1696 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 3, none⟩, ⟨276, none, 1, none⟩] c1696 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 3, none⟩, ⟨276, none, 1, none⟩] 3 3 LibAOmega5C21.c1697 c1698 (by decide) LibAOmega5C21.ok1697 ok1698

def c1694 : RCert := RCert.splitE 3 2 LibAOmega5C21.c1695 c1696
theorem ok1694 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] c1694 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 2, none⟩, ⟨276, none, 1, none⟩] 3 2 LibAOmega5C21.c1695 c1696 (by decide) LibAOmega5C21.ok1695 ok1696

def c1692 : RCert := RCert.splitE 3 1 LibAOmega5C21.c1693 c1694
theorem ok1692 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] c1692 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 1, none⟩, ⟨276, none, 1, none⟩] 3 1 LibAOmega5C21.c1693 c1694 (by decide) LibAOmega5C21.ok1693 ok1694

def c1690 : RCert := RCert.splitP 4 275 LibAOmega5C21.c1691 c1692
theorem ok1690 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 1, none⟩, ⟨271, none, 1, none⟩] c1690 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 1, none⟩, ⟨271, none, 1, none⟩] 4 275 LibAOmega5C21.c1691 c1692 (by decide) LibAOmega5C21.ok1691 ok1692

def c1689 : RCert := RCert.tight 3 c1690
theorem ok1689 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] c1689 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨270, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] 3 c1690 (by decide) ok1690

def c1627 : RCert := RCert.splitP 3 269 c1628 c1689
theorem ok1627 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] c1627 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 270), 1, none⟩, ⟨270, none, 1, none⟩] 3 269 c1628 c1689 (by decide) ok1628 ok1689

def c1626 : RCert := RCert.splitP 3 270 c1627 LibAOmega5C21.c1735
theorem ok1626 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 275), 1, none⟩, ⟨270, none, 1, none⟩] c1626 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 275), 1, none⟩, ⟨270, none, 1, none⟩] 3 270 c1627 LibAOmega5C21.c1735 (by decide) ok1627 LibAOmega5C21.ok1735

def c1747 : RCert := RCert.splitE 3 4 LibAOmega5C21.c1748 LibAOmega5C21.c1749
theorem ok1747 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 4, none⟩, ⟨280, none, 1, none⟩] c1747 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 4, none⟩, ⟨280, none, 1, none⟩] 3 4 LibAOmega5C21.c1748 LibAOmega5C21.c1749 (by decide) LibAOmega5C21.ok1748 LibAOmega5C21.ok1749

def c1745 : RCert := RCert.splitE 3 3 LibAOmega5C21.c1746 c1747
theorem ok1745 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 3, none⟩, ⟨280, none, 1, none⟩] c1745 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 3, none⟩, ⟨280, none, 1, none⟩] 3 3 LibAOmega5C21.c1746 c1747 (by decide) LibAOmega5C21.ok1746 ok1747

def c1743 : RCert := RCert.splitE 3 2 LibAOmega5C21.c1744 c1745
theorem ok1743 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 2, none⟩, ⟨280, none, 1, none⟩] c1743 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 2, none⟩, ⟨280, none, 1, none⟩] 3 2 LibAOmega5C21.c1744 c1745 (by decide) LibAOmega5C21.ok1744 ok1745

def c1741 : RCert := RCert.splitE 3 1 LibAOmega5C21.c1742 c1743
theorem ok1741 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 1, none⟩, ⟨280, none, 1, none⟩] c1741 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 276), 1, none⟩, ⟨280, none, 1, none⟩] 3 1 LibAOmega5C21.c1742 c1743 (by decide) LibAOmega5C21.ok1742 ok1743

def c1740 : RCert := RCert.splitP 3 276 c1741 LibAOmega5C21.c1750
theorem ok1740 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 279), 1, none⟩, ⟨280, none, 1, none⟩] c1740 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 279), 1, none⟩, ⟨280, none, 1, none⟩] 3 276 c1741 LibAOmega5C21.c1750 (by decide) ok1741 LibAOmega5C21.ok1750

def c1739 : RCert := RCert.splitP 3 279 c1740 LibAOmega5C21.c1751
theorem ok1739 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 282), 1, none⟩, ⟨280, none, 1, none⟩] c1739 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 282), 1, none⟩, ⟨280, none, 1, none⟩] 3 279 c1740 LibAOmega5C21.c1751 (by decide) ok1740 LibAOmega5C21.ok1751

def c1737 : RCert := RCert.splitP 4 279 LibAOmega5C21.c1738 c1739
theorem ok1737 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 282), 1, none⟩, ⟨277, none, 1, none⟩] c1737 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 282), 1, none⟩, ⟨277, none, 1, none⟩] 4 279 LibAOmega5C21.c1738 c1739 (by decide) LibAOmega5C21.ok1738 ok1739

def c1736 : RCert := RCert.tight 3 c1737
theorem ok1736 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] c1736 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨276, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] 3 c1737 (by decide) ok1737

def c1625 : RCert := RCert.splitP 3 275 c1626 c1736
theorem ok1625 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] c1625 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 282), 1, none⟩, ⟨270, none, 1, none⟩] 3 275 c1626 c1736 (by decide) ok1626 ok1736

def c1623 : RCert := RCert.splitP 4 269 LibAOmega5C21.c1624 c1625
theorem ok1623 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 282), 1, none⟩, ⟨269, none, 1, none⟩] c1623 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 282), 1, none⟩, ⟨269, none, 1, none⟩] 4 269 LibAOmega5C21.c1624 c1625 (by decide) LibAOmega5C21.ok1624 ok1625

def c1622 : RCert := RCert.tight 3 c1623
theorem ok1622 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] c1622 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨268, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] 3 c1623 (by decide) ok1623

def c1620 : RCert := RCert.splitP 3 267 LibAOmega5C21.c1621 c1622
theorem ok1620 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨267, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] c1620 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨267, (some 282), 1, none⟩, ⟨268, none, 1, none⟩] 3 267 LibAOmega5C21.c1621 c1622 (by decide) LibAOmega5C21.ok1621 ok1622

def c1619 : RCert := RCert.tight 3 c1620
theorem ok1619 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨267, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] c1619 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨267, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] 3 c1620 (by decide) ok1620

def c1132 : RCert := RCert.splitP 3 266 c1133 c1619
theorem ok1132 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] c1132 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 282), 1, none⟩, ⟨256, none, 1, none⟩] 3 266 c1133 c1619 (by decide) ok1133 ok1619

def c1131 : RCert := RCert.splitP 3 282 c1132 LibAOmega5C21.c1752
theorem ok1131 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 290), 1, none⟩, ⟨256, none, 1, none⟩] c1131 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 290), 1, none⟩, ⟨256, none, 1, none⟩] 3 282 c1132 LibAOmega5C21.c1752 (by decide) ok1132 LibAOmega5C21.ok1752

def c1759 : RCert := RCert.splitP 3 311 LibAOmega5C22.c1760 LibAOmega5C22.c1761
theorem ok1759 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨292, (some 330), 1, none⟩, ⟨306, none, 1, none⟩] c1759 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨292, (some 330), 1, none⟩, ⟨306, none, 1, none⟩] 3 311 LibAOmega5C22.c1760 LibAOmega5C22.c1761 (by decide) LibAOmega5C22.ok1760 LibAOmega5C22.ok1761

def c1757 : RCert := RCert.splitP 4 305 LibAOmega5C21.c1758 c1759
theorem ok1757 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨292, (some 330), 1, none⟩, ⟨293, none, 1, none⟩] c1757 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨292, (some 330), 1, none⟩, ⟨293, none, 1, none⟩] 4 305 LibAOmega5C21.c1758 c1759 (by decide) LibAOmega5C21.ok1758 ok1759

def c1756 : RCert := RCert.tight 3 c1757
theorem ok1756 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨292, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] c1756 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨292, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] 3 c1757 (by decide) ok1757

def c1754 : RCert := RCert.splitP 3 291 LibAOmega5C21.c1755 c1756
theorem ok1754 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨291, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] c1754 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨291, (some 330), 1, none⟩, ⟨292, none, 1, none⟩] 3 291 LibAOmega5C21.c1755 c1756 (by decide) LibAOmega5C21.ok1755 ok1756

def c1753 : RCert := RCert.tight 3 c1754
theorem ok1753 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨291, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] c1753 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨291, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] 3 c1754 (by decide) ok1754

def c1130 : RCert := RCert.splitP 3 290 c1131 c1753
theorem ok1130 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] c1130 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 330), 1, none⟩, ⟨256, none, 1, none⟩] 3 290 c1131 c1753 (by decide) ok1131 ok1753

def c1128 : RCert := RCert.splitP 4 255 LibAOmega5C12.c1129 c1130
theorem ok1128 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 330), 1, none⟩, ⟨251, none, 1, none⟩] c1128 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 330), 1, none⟩, ⟨251, none, 1, none⟩] 4 255 LibAOmega5C12.c1129 c1130 (by decide) LibAOmega5C12.ok1129 ok1130

def c1127 : RCert := RCert.tight 3 c1128
theorem ok1127 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] c1127 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨250, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] 3 c1128 (by decide) ok1128

def c1125 : RCert := RCert.splitP 3 249 LibAOmega5C12.c1126 c1127
theorem ok1125 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨249, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] c1125 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨249, (some 330), 1, none⟩, ⟨250, none, 1, none⟩] 3 249 LibAOmega5C12.c1126 c1127 (by decide) LibAOmega5C12.ok1126 ok1127

def c1124 : RCert := RCert.tight 3 c1125
theorem ok1124 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨249, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] c1124 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨249, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] 3 c1125 (by decide) ok1125

def c1122 : RCert := RCert.splitP 3 248 LibAOmega5C12.c1123 c1124
theorem ok1122 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] c1122 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, (some 330), 1, none⟩, ⟨172, none, 1, none⟩] 3 248 LibAOmega5C12.c1123 c1124 (by decide) LibAOmega5C12.ok1123 ok1124

def c1121 : RCert := RCert.splitP 3 330 c1122 LibAOmega5C22.c1762
theorem ok1121 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, (some 333), 1, none⟩, ⟨172, none, 1, none⟩] c1121 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, (some 333), 1, none⟩, ⟨172, none, 1, none⟩] 3 330 c1122 LibAOmega5C22.c1762 (by decide) ok1122 LibAOmega5C22.ok1762

def c1777 : RCert := RCert.splitP 3 354 LibAOmega5C22.c1778 LibAOmega5C22.c1779
theorem ok1777 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 372), 1, none⟩, ⟨346, none, 1, none⟩] c1777 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 372), 1, none⟩, ⟨346, none, 1, none⟩] 3 354 LibAOmega5C22.c1778 LibAOmega5C22.c1779 (by decide) LibAOmega5C22.ok1778 LibAOmega5C22.ok1779

def c1776 : RCert := RCert.splitP 3 372 c1777 LibAOmega5C22.c1780
theorem ok1776 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 377), 1, none⟩, ⟨346, none, 1, none⟩] c1776 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 377), 1, none⟩, ⟨346, none, 1, none⟩] 3 372 c1777 LibAOmega5C22.c1780 (by decide) ok1777 LibAOmega5C22.ok1780

def c1775 : RCert := RCert.splitP 3 377 c1776 LibAOmega5C22.c1781
theorem ok1775 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 418), 1, none⟩, ⟨346, none, 1, none⟩] c1775 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 418), 1, none⟩, ⟨346, none, 1, none⟩] 3 377 c1776 LibAOmega5C22.c1781 (by decide) ok1776 LibAOmega5C22.ok1781

def c1774 : RCert := RCert.splitP 3 418 c1775 LibAOmega5C22.c1782
theorem ok1774 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 419), 1, none⟩, ⟨346, none, 1, none⟩] c1774 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 419), 1, none⟩, ⟨346, none, 1, none⟩] 3 418 c1775 LibAOmega5C22.c1782 (by decide) ok1775 LibAOmega5C22.ok1782

def c1773 : RCert := RCert.splitP 3 419 c1774 LibAOmega5C22.c1783
theorem ok1773 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 502), 1, none⟩, ⟨346, none, 1, none⟩] c1773 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 502), 1, none⟩, ⟨346, none, 1, none⟩] 3 419 c1774 LibAOmega5C22.c1783 (by decide) ok1774 LibAOmega5C22.ok1783

def c1772 : RCert := RCert.splitP 3 502 c1773 LibAOmega5C22.c1784
theorem ok1772 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 504), 1, none⟩, ⟨346, none, 1, none⟩] c1772 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 504), 1, none⟩, ⟨346, none, 1, none⟩] 3 502 c1773 LibAOmega5C22.c1784 (by decide) ok1773 LibAOmega5C22.ok1784

def c1771 : RCert := RCert.splitP 3 504 c1772 LibAOmega5C22.c1785
theorem ok1771 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 672), 1, none⟩, ⟨346, none, 1, none⟩] c1771 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 672), 1, none⟩, ⟨346, none, 1, none⟩] 3 504 c1772 LibAOmega5C22.c1785 (by decide) ok1772 LibAOmega5C22.ok1785

def c1770 : RCert := RCert.splitP 3 672 c1771 LibAOmega5C22.c1786
theorem ok1770 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 673), 1, none⟩, ⟨346, none, 1, none⟩] c1770 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, (some 673), 1, none⟩, ⟨346, none, 1, none⟩] 3 672 c1771 LibAOmega5C22.c1786 (by decide) ok1771 LibAOmega5C22.ok1786

def c1769 : RCert := RCert.splitP 3 673 c1770 LibAOmega5C22.c1787
theorem ok1769 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, none, 1, none⟩, ⟨346, none, 1, none⟩] c1769 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, none, 1, none⟩, ⟨346, none, 1, none⟩] 3 673 c1770 LibAOmega5C22.c1787 (by decide) ok1770 LibAOmega5C22.ok1787

def c1767 : RCert := RCert.splitP 4 345 LibAOmega5C22.c1768 c1769
theorem ok1767 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, none, 1, none⟩, ⟨337, none, 1, none⟩] c1767 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, none, 1, none⟩, ⟨337, none, 1, none⟩] 4 345 LibAOmega5C22.c1768 c1769 (by decide) LibAOmega5C22.ok1768 ok1769

def c1766 : RCert := RCert.tight 3 c1767
theorem ok1766 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, none, 1, none⟩, ⟨335, none, 1, none⟩] c1766 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨336, none, 1, none⟩, ⟨335, none, 1, none⟩] 3 c1767 (by decide) ok1767

def c1764 : RCert := RCert.splitP 3 335 LibAOmega5C22.c1765 c1766
theorem ok1764 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨334, none, 1, none⟩, ⟨335, none, 1, none⟩] c1764 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨334, none, 1, none⟩, ⟨335, none, 1, none⟩] 3 335 LibAOmega5C22.c1765 c1766 (by decide) LibAOmega5C22.ok1765 ok1766

def c1763 : RCert := RCert.tight 3 c1764
theorem ok1763 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨334, none, 1, none⟩, ⟨172, none, 1, none⟩] c1763 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨334, none, 1, none⟩, ⟨172, none, 1, none⟩] 3 c1764 (by decide) ok1764

def c1120 : RCert := RCert.splitP 3 333 c1121 c1763
theorem ok1120 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, none, 1, none⟩, ⟨172, none, 1, none⟩] c1120 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, none, 1, none⟩, ⟨172, none, 1, none⟩] 3 333 c1121 c1763 (by decide) ok1121 ok1763

def c1118 : RCert := RCert.splitP 4 171 LibAOmega5C12.c1119 c1120
theorem ok1118 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, none, 1, none⟩, ⟨167, none, 1, none⟩] c1118 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, none, 1, none⟩, ⟨167, none, 1, none⟩] 4 171 LibAOmega5C12.c1119 c1120 (by decide) LibAOmega5C12.ok1119 ok1120

def c1117 : RCert := RCert.tight 3 c1118
theorem ok1117 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, none, 1, none⟩, ⟨88, none, 1, none⟩] c1117 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨166, none, 1, none⟩, ⟨88, none, 1, none⟩] 3 c1118 (by decide) ok1118

def c1115 : RCert := RCert.splitP 3 165 LibAOmega5C12.c1116 c1117
theorem ok1115 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨82, none, 1, none⟩, ⟨88, none, 1, none⟩] c1115 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨82, none, 1, none⟩, ⟨88, none, 1, none⟩] 3 165 LibAOmega5C12.c1116 c1117 (by decide) LibAOmega5C12.ok1116 ok1117

def c1113 : RCert := RCert.splitP 4 87 LibAOmega5C12.c1114 c1115
theorem ok1113 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨82, none, 1, none⟩, ⟨83, none, 1, none⟩] c1113 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨82, none, 1, none⟩, ⟨83, none, 1, none⟩] 4 87 LibAOmega5C12.c1114 c1115 (by decide) LibAOmega5C12.ok1114 ok1115

def c1112 : RCert := RCert.tight 3 c1113
theorem ok1112 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨82, none, 1, none⟩, ⟨42, none, 1, none⟩] c1112 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨82, none, 1, none⟩, ⟨42, none, 1, none⟩] 3 c1113 (by decide) ok1113

def c1110 : RCert := RCert.splitP 3 81 LibAOmega5C12.c1111 c1112
theorem ok1110 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨40, none, 1, none⟩, ⟨42, none, 1, none⟩] c1110 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨40, none, 1, none⟩, ⟨42, none, 1, none⟩] 3 81 LibAOmega5C12.c1111 c1112 (by decide) LibAOmega5C12.ok1111 ok1112

def c1108 : RCert := RCert.splitP 4 41 LibAOmega5C12.c1109 c1110
theorem ok1108 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨40, none, 1, none⟩, ⟨41, none, 1, none⟩] c1108 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨40, none, 1, none⟩, ⟨41, none, 1, none⟩] 4 41 LibAOmega5C12.c1109 c1110 (by decide) LibAOmega5C12.ok1109 ok1110

def c1107 : RCert := RCert.tight 3 c1108
theorem ok1107 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨40, none, 1, none⟩, ⟨39, none, 1, none⟩] c1107 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨40, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 c1108 (by decide) ok1108

def c1105 : RCert := RCert.splitP 3 39 LibAOmega5C12.c1106 c1107
theorem ok1105 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] c1105 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨38, none, 1, none⟩, ⟨39, none, 1, none⟩] 3 39 LibAOmega5C12.c1106 c1107 (by decide) LibAOmega5C12.ok1106 ok1107

def c1104 : RCert := RCert.tight 3 c1105
theorem ok1104 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨38, none, 1, none⟩, ⟨22, none, 1, none⟩] c1104 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨38, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 c1105 (by decide) ok1105

def c1102 : RCert := RCert.splitP 3 37 LibAOmega5C12.c1103 c1104
theorem ok1102 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c1102 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 8, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 37 LibAOmega5C12.c1103 c1104 (by decide) LibAOmega5C12.ok1103 ok1104

def c1100 : RCert := RCert.splitE 2 7 LibAOmega5C12.c1101 c1102
theorem ok1100 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 7, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c1100 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 7, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 7 LibAOmega5C12.c1101 c1102 (by decide) LibAOmega5C12.ok1101 ok1102

def c487 : RCert := RCert.splitE 2 6 c488 c1100
theorem ok487 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c487 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 6, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 6 c488 c1100 (by decide) ok488 ok1100

def c485 : RCert := RCert.splitE 2 5 LibAOmega5C03.c486 c487
theorem ok485 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 5, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c485 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 5, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 5 LibAOmega5C03.c486 c487 (by decide) LibAOmega5C03.ok486 ok487

def c483 : RCert := RCert.splitE 2 4 LibAOmega5C03.c484 c485
theorem ok483 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 4, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c483 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 4, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 4 LibAOmega5C03.c484 c485 (by decide) LibAOmega5C03.ok484 ok485

def c481 : RCert := RCert.splitE 2 3 LibAOmega5C03.c482 c483
theorem ok481 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 3, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c481 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 3, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 3 LibAOmega5C03.c482 c483 (by decide) LibAOmega5C03.ok482 ok483

def c479 : RCert := RCert.splitE 2 2 LibAOmega5C03.c480 c481
theorem ok479 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c479 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 2, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 2 LibAOmega5C03.c480 c481 (by decide) LibAOmega5C03.ok480 ok481

def c271 : RCert := RCert.splitE 2 1 c272 c479
theorem ok271 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c271 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 16), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 1 c272 c479 (by decide) ok272 ok479

def c270 : RCert := RCert.splitP 2 16 c271 LibAOmega5C22.c1788
theorem ok270 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c270 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 17), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 16 c271 LibAOmega5C22.c1788 (by decide) ok271 LibAOmega5C22.ok1788

def c1872 : RCert := RCert.splitP 4 7807 LibAOmega5C22.c1873 LibAOmega5C22.c1874
theorem ok1872 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 8668), 1, none⟩] c1872 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 8668), 1, none⟩] 4 7807 LibAOmega5C22.c1873 LibAOmega5C22.c1874 (by decide) LibAOmega5C22.ok1873 LibAOmega5C22.ok1874

def c1871 : RCert := RCert.splitP 4 8668 c1872 LibAOmega5C22.c1875
theorem ok1871 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 8672), 1, none⟩] c1871 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 8672), 1, none⟩] 4 8668 c1872 LibAOmega5C22.c1875 (by decide) ok1872 LibAOmega5C22.ok1875

def c1880 : RCert := RCert.splitP 4 9104 LibAOmega5C22.c1881 LibAOmega5C22.c1882
theorem ok1880 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8676, (some 9532), 1, none⟩] c1880 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8676, (some 9532), 1, none⟩] 4 9104 LibAOmega5C22.c1881 LibAOmega5C22.c1882 (by decide) LibAOmega5C22.ok1881 LibAOmega5C22.ok1882

def c1879 : RCert := RCert.splitP 4 9532 c1880 LibAOmega5C22.c1883
theorem ok1879 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8676, (some 9537), 1, none⟩] c1879 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8676, (some 9537), 1, none⟩] 4 9532 c1880 LibAOmega5C22.c1883 (by decide) ok1880 LibAOmega5C22.ok1883

def c1878 : RCert := RCert.splitP 4 9537 c1879 LibAOmega5C22.c1884
theorem ok1878 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8676, (some 10398), 1, none⟩] c1878 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8676, (some 10398), 1, none⟩] 4 9537 c1879 LibAOmega5C22.c1884 (by decide) ok1879 LibAOmega5C22.ok1884

def c1876 : RCert := RCert.splitP 4 8675 LibAOmega5C22.c1877 c1878
theorem ok1876 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8673, (some 10398), 1, none⟩] c1876 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨8673, (some 10398), 1, none⟩] 4 8675 LibAOmega5C22.c1877 c1878 (by decide) LibAOmega5C22.ok1877 ok1878

def c1870 : RCert := RCert.splitP 4 8672 c1871 c1876
theorem ok1870 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 10398), 1, none⟩] c1870 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 10398), 1, none⟩] 4 8672 c1871 c1876 (by decide) ok1871 ok1876

def c1869 : RCert := RCert.splitP 4 10398 c1870 LibAOmega5C22.c1885
theorem ok1869 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 10414), 1, none⟩] c1869 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 10414), 1, none⟩] 4 10398 c1870 LibAOmega5C22.c1885 (by decide) ok1870 LibAOmega5C22.ok1885

def c1868 : RCert := RCert.splitP 4 10414 c1869 LibAOmega5C22.c1886
theorem ok1868 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 13882), 1, none⟩] c1868 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 13882), 1, none⟩] 4 10414 c1869 LibAOmega5C22.c1886 (by decide) ok1869 LibAOmega5C22.ok1886

def c1867 : RCert := RCert.splitP 4 13882 c1868 LibAOmega5C22.c1887
theorem ok1867 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 13893), 1, none⟩] c1867 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, (some 13893), 1, none⟩] 4 13882 c1868 LibAOmega5C22.c1887 (by decide) ok1868 LibAOmega5C22.ok1887

def c1866 : RCert := RCert.splitP 4 13893 c1867 LibAOmega5C22.c1888
theorem ok1866 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, none, 1, none⟩] c1866 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6946, none, 1, none⟩] 4 13893 c1867 LibAOmega5C22.c1888 (by decide) ok1867 LibAOmega5C22.ok1888

def c1864 : RCert := RCert.splitP 4 6945 LibAOmega5C22.c1865 c1866
theorem ok1864 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, none, 1, none⟩] c1864 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨6934, none, 1, none⟩] 4 6945 LibAOmega5C22.c1865 c1866 (by decide) LibAOmega5C22.ok1865 ok1866

def c1862 : RCert := RCert.splitP 4 6933 LibAOmega5C22.c1863 c1864
theorem ok1862 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, none, 1, none⟩] c1862 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨3466, none, 1, none⟩] 4 6933 LibAOmega5C22.c1863 c1864 (by decide) LibAOmega5C22.ok1863 ok1864

def c1860 : RCert := RCert.splitP 4 3465 LibAOmega5C22.c1861 c1862
theorem ok1860 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, none, 1, none⟩] c1860 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1732, none, 1, none⟩] 4 3465 LibAOmega5C22.c1861 c1862 (by decide) LibAOmega5C22.ok1861 ok1862

def c1858 : RCert := RCert.splitP 4 1731 LibAOmega5C22.c1859 c1860
theorem ok1858 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, none, 1, none⟩] c1858 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨1726, none, 1, none⟩] 4 1731 LibAOmega5C22.c1859 c1860 (by decide) LibAOmega5C22.ok1859 ok1860

def c1856 : RCert := RCert.splitP 4 1725 LibAOmega5C22.c1857 c1858
theorem ok1856 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨862, none, 1, none⟩] c1856 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨862, none, 1, none⟩] 4 1725 LibAOmega5C22.c1857 c1858 (by decide) LibAOmega5C22.ok1857 ok1858

def c1854 : RCert := RCert.splitP 4 861 LibAOmega5C22.c1855 c1856
theorem ok1854 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨430, none, 1, none⟩] c1854 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨430, none, 1, none⟩] 4 861 LibAOmega5C22.c1855 c1856 (by decide) LibAOmega5C22.ok1855 ok1856

def c1852 : RCert := RCert.splitP 4 429 LibAOmega5C22.c1853 c1854
theorem ok1852 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨422, none, 1, none⟩] c1852 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨422, none, 1, none⟩] 4 429 LibAOmega5C22.c1853 c1854 (by decide) LibAOmega5C22.ok1853 ok1854

def c1850 : RCert := RCert.splitP 4 421 LibAOmega5C22.c1851 c1852
theorem ok1850 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨210, none, 1, none⟩] c1850 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨210, none, 1, none⟩] 4 421 LibAOmega5C22.c1851 c1852 (by decide) LibAOmega5C22.ok1851 ok1852

def c1848 : RCert := RCert.splitP 4 209 LibAOmega5C22.c1849 c1850
theorem ok1848 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨202, none, 1, none⟩] c1848 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨202, none, 1, none⟩] 4 209 LibAOmega5C22.c1849 c1850 (by decide) LibAOmega5C22.ok1849 ok1850

def c1846 : RCert := RCert.splitP 4 201 LibAOmega5C22.c1847 c1848
theorem ok1846 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨100, none, 1, none⟩] c1846 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 8, none⟩, ⟨100, none, 1, none⟩] 4 201 LibAOmega5C22.c1847 c1848 (by decide) LibAOmega5C22.ok1847 ok1848

def c1844 : RCert := RCert.splitE 3 7 LibAOmega5C22.c1845 c1846
theorem ok1844 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 7, none⟩, ⟨100, none, 1, none⟩] c1844 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 7, none⟩, ⟨100, none, 1, none⟩] 3 7 LibAOmega5C22.c1845 c1846 (by decide) LibAOmega5C22.ok1845 ok1846

def c1842 : RCert := RCert.splitE 3 6 LibAOmega5C22.c1843 c1844
theorem ok1842 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] c1842 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 6, none⟩, ⟨100, none, 1, none⟩] 3 6 LibAOmega5C22.c1843 c1844 (by decide) LibAOmega5C22.ok1843 ok1844

def c1840 : RCert := RCert.splitE 3 5 LibAOmega5C22.c1841 c1842
theorem ok1840 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] c1840 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 5, none⟩, ⟨100, none, 1, none⟩] 3 5 LibAOmega5C22.c1841 c1842 (by decide) LibAOmega5C22.ok1841 ok1842

def c1838 : RCert := RCert.splitE 3 4 LibAOmega5C22.c1839 c1840
theorem ok1838 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] c1838 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 4, none⟩, ⟨100, none, 1, none⟩] 3 4 LibAOmega5C22.c1839 c1840 (by decide) LibAOmega5C22.ok1839 ok1840

def c1836 : RCert := RCert.splitE 3 3 LibAOmega5C22.c1837 c1838
theorem ok1836 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 3, none⟩, ⟨100, none, 1, none⟩] c1836 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 3, none⟩, ⟨100, none, 1, none⟩] 3 3 LibAOmega5C22.c1837 c1838 (by decide) LibAOmega5C22.ok1837 ok1838

def c1834 : RCert := RCert.splitE 3 2 LibAOmega5C22.c1835 c1836
theorem ok1834 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] c1834 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 2, none⟩, ⟨100, none, 1, none⟩] 3 2 LibAOmega5C22.c1835 c1836 (by decide) LibAOmega5C22.ok1835 ok1836

def c1832 : RCert := RCert.splitE 3 1 LibAOmega5C22.c1833 c1834
theorem ok1832 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] c1832 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 96), 1, none⟩, ⟨100, none, 1, none⟩] 3 1 LibAOmega5C22.c1833 c1834 (by decide) LibAOmega5C22.ok1833 ok1834

def c1831 : RCert := RCert.splitP 3 96 c1832 LibAOmega5C22.c1889
theorem ok1831 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 99), 1, none⟩, ⟨100, none, 1, none⟩] c1831 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 99), 1, none⟩, ⟨100, none, 1, none⟩] 3 96 c1832 LibAOmega5C22.c1889 (by decide) ok1832 LibAOmega5C22.ok1889

def c1830 : RCert := RCert.splitP 3 99 c1831 LibAOmega5C22.c1890
theorem ok1830 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 102), 1, none⟩, ⟨100, none, 1, none⟩] c1830 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 102), 1, none⟩, ⟨100, none, 1, none⟩] 3 99 c1831 LibAOmega5C22.c1890 (by decide) ok1831 LibAOmega5C22.ok1890

def c1829 : RCert := RCert.splitP 3 102 c1830 LibAOmega5C22.c1891
theorem ok1829 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 104), 1, none⟩, ⟨100, none, 1, none⟩] c1829 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 104), 1, none⟩, ⟨100, none, 1, none⟩] 3 102 c1830 LibAOmega5C22.c1891 (by decide) ok1830 LibAOmega5C22.ok1891

def c1828 : RCert := RCert.splitP 3 104 c1829 LibAOmega5C22.c1892
theorem ok1828 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 112), 1, none⟩, ⟨100, none, 1, none⟩] c1828 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 112), 1, none⟩, ⟨100, none, 1, none⟩] 3 104 c1829 LibAOmega5C22.c1892 (by decide) ok1829 LibAOmega5C22.ok1892

def c1827 : RCert := RCert.splitP 3 112 c1828 LibAOmega5C22.c1893
theorem ok1827 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 117), 1, none⟩, ⟨100, none, 1, none⟩] c1827 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 117), 1, none⟩, ⟨100, none, 1, none⟩] 3 112 c1828 LibAOmega5C22.c1893 (by decide) ok1828 LibAOmega5C22.ok1893

def c1826 : RCert := RCert.splitP 3 117 c1827 LibAOmega5C22.c1894
theorem ok1826 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 138), 1, none⟩, ⟨100, none, 1, none⟩] c1826 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 138), 1, none⟩, ⟨100, none, 1, none⟩] 3 117 c1827 LibAOmega5C22.c1894 (by decide) ok1827 LibAOmega5C22.ok1894

def c1825 : RCert := RCert.splitP 3 138 c1826 LibAOmega5C22.c1895
theorem ok1825 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 144), 1, none⟩, ⟨100, none, 1, none⟩] c1825 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 144), 1, none⟩, ⟨100, none, 1, none⟩] 3 138 c1826 LibAOmega5C22.c1895 (by decide) ok1826 LibAOmega5C22.ok1895

def c1824 : RCert := RCert.splitP 3 144 c1825 LibAOmega5C22.c1896
theorem ok1824 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 192), 1, none⟩, ⟨100, none, 1, none⟩] c1824 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 192), 1, none⟩, ⟨100, none, 1, none⟩] 3 144 c1825 LibAOmega5C22.c1896 (by decide) ok1825 LibAOmega5C22.ok1896

def c1823 : RCert := RCert.splitP 3 192 c1824 LibAOmega5C22.c1897
theorem ok1823 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 193), 1, none⟩, ⟨100, none, 1, none⟩] c1823 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, (some 193), 1, none⟩, ⟨100, none, 1, none⟩] 3 192 c1824 LibAOmega5C22.c1897 (by decide) ok1824 LibAOmega5C22.ok1897

def c1822 : RCert := RCert.splitP 3 193 c1823 LibAOmega5C22.c1898
theorem ok1822 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, none, 1, none⟩, ⟨100, none, 1, none⟩] c1822 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, none, 1, none⟩, ⟨100, none, 1, none⟩] 3 193 c1823 LibAOmega5C22.c1898 (by decide) ok1823 LibAOmega5C22.ok1898

def c1820 : RCert := RCert.splitP 4 99 LibAOmega5C22.c1821 c1822
theorem ok1820 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, none, 1, none⟩, ⟨97, none, 1, none⟩] c1820 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, none, 1, none⟩, ⟨97, none, 1, none⟩] 4 99 LibAOmega5C22.c1821 c1822 (by decide) LibAOmega5C22.ok1821 ok1822

def c1819 : RCert := RCert.tight 3 c1820
theorem ok1819 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, none, 1, none⟩, ⟨95, none, 1, none⟩] c1819 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨96, none, 1, none⟩, ⟨95, none, 1, none⟩] 3 c1820 (by decide) ok1820

def c1817 : RCert := RCert.splitP 3 95 LibAOmega5C22.c1818 c1819
theorem ok1817 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨94, none, 1, none⟩, ⟨95, none, 1, none⟩] c1817 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨94, none, 1, none⟩, ⟨95, none, 1, none⟩] 3 95 LibAOmega5C22.c1818 c1819 (by decide) LibAOmega5C22.ok1818 ok1819

def c1816 : RCert := RCert.tight 3 c1817
theorem ok1816 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨94, none, 1, none⟩, ⟨52, none, 1, none⟩] c1816 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨94, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 c1817 (by decide) ok1817

def c1814 : RCert := RCert.splitP 3 93 LibAOmega5C22.c1815 c1816
theorem ok1814 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] c1814 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨46, none, 1, none⟩, ⟨52, none, 1, none⟩] 3 93 LibAOmega5C22.c1815 c1816 (by decide) LibAOmega5C22.ok1815 ok1816

def c1812 : RCert := RCert.splitP 4 51 LibAOmega5C22.c1813 c1814
theorem ok1812 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨46, none, 1, none⟩, ⟨47, none, 1, none⟩] c1812 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨46, none, 1, none⟩, ⟨47, none, 1, none⟩] 4 51 LibAOmega5C22.c1813 c1814 (by decide) LibAOmega5C22.ok1813 ok1814

def c1811 : RCert := RCert.tight 3 c1812
theorem ok1811 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨46, none, 1, none⟩, ⟨28, none, 1, none⟩] c1811 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨46, none, 1, none⟩, ⟨28, none, 1, none⟩] 3 c1812 (by decide) ok1812

def c1809 : RCert := RCert.splitP 3 45 LibAOmega5C22.c1810 c1811
theorem ok1809 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1809 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 8, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 3 45 LibAOmega5C22.c1810 c1811 (by decide) LibAOmega5C22.ok1810 ok1811

def c1807 : RCert := RCert.splitE 2 7 LibAOmega5C22.c1808 c1809
theorem ok1807 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1807 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 7, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 7 LibAOmega5C22.c1808 c1809 (by decide) LibAOmega5C22.ok1808 ok1809

def c1805 : RCert := RCert.splitE 2 6 LibAOmega5C22.c1806 c1807
theorem ok1805 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1805 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 6, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 6 LibAOmega5C22.c1806 c1807 (by decide) LibAOmega5C22.ok1806 ok1807

def c1803 : RCert := RCert.splitE 2 5 LibAOmega5C22.c1804 c1805
theorem ok1803 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 5, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1803 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 5, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 5 LibAOmega5C22.c1804 c1805 (by decide) LibAOmega5C22.ok1804 ok1805

def c1801 : RCert := RCert.splitE 2 4 LibAOmega5C22.c1802 c1803
theorem ok1801 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 4, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1801 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 4, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 4 LibAOmega5C22.c1802 c1803 (by decide) LibAOmega5C22.ok1802 ok1803

def c1799 : RCert := RCert.splitE 2 3 LibAOmega5C22.c1800 c1801
theorem ok1799 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 3, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1799 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 3, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 3 LibAOmega5C22.c1800 c1801 (by decide) LibAOmega5C22.ok1800 ok1801

def c1797 : RCert := RCert.splitE 2 2 LibAOmega5C22.c1798 c1799
theorem ok1797 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1797 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 2, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 2 LibAOmega5C22.c1798 c1799 (by decide) LibAOmega5C22.ok1798 ok1799

def c1795 : RCert := RCert.splitE 2 1 LibAOmega5C22.c1796 c1797
theorem ok1795 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] c1795 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨28, none, 1, none⟩] 2 1 LibAOmega5C22.c1796 c1797 (by decide) LibAOmega5C22.ok1796 ok1797

def c1793 : RCert := RCert.splitP 4 27 LibAOmega5C22.c1794 c1795
theorem ok1793 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, none, 1, none⟩] c1793 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨23, none, 1, none⟩] 4 27 LibAOmega5C22.c1794 c1795 (by decide) LibAOmega5C22.ok1794 ok1795

def c1792 : RCert := RCert.tight 3 c1793
theorem ok1792 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨22, none, 1, none⟩] c1792 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨22, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 c1793 (by decide) ok1793

def c1790 : RCert := RCert.splitP 3 21 LibAOmega5C22.c1791 c1792
theorem ok1790 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨22, none, 1, none⟩] c1790 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨19, none, 1, none⟩, ⟨22, none, 1, none⟩] 3 21 LibAOmega5C22.c1791 c1792 (by decide) LibAOmega5C22.ok1791 ok1792

def c1789 : RCert := RCert.tight 2 c1790
theorem ok1789 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c1789 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨18, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 c1790 (by decide) ok1790

def c269 : RCert := RCert.splitP 2 17 c270 c1789
theorem ok269 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c269 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 18), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 17 c270 c1789 (by decide) ok270 ok1789

def c268 : RCert := RCert.splitP 2 18 c269 LibAOmega5C22.c1899
theorem ok268 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 19), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c268 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 19), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 18 c269 LibAOmega5C22.c1899 (by decide) ok269 LibAOmega5C22.ok1899

def c267 : RCert := RCert.splitP 2 19 c268 LibAOmega5C22.c1900
theorem ok267 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 22), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c267 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 22), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 19 c268 LibAOmega5C22.c1900 (by decide) ok268 LibAOmega5C22.ok1900

def c266 : RCert := RCert.splitP 2 22 c267 LibAOmega5C22.c1901
theorem ok266 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 23), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c266 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 23), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 22 c267 LibAOmega5C22.c1901 (by decide) ok267 LibAOmega5C22.ok1901

def c265 : RCert := RCert.splitP 2 23 c266 LibAOmega5C23.c1902
theorem ok265 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 30), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c265 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 30), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 23 c266 LibAOmega5C23.c1902 (by decide) ok266 LibAOmega5C23.ok1902

def c264 : RCert := RCert.splitP 2 30 c265 LibAOmega5C23.c1903
theorem ok264 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 33), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c264 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, (some 33), 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 30 c265 LibAOmega5C23.c1903 (by decide) ok265 LibAOmega5C23.ok1903

def c263 : RCert := RCert.splitP 2 33 c264 LibAOmega5C23.c1904
theorem ok263 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c263 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 33 c264 LibAOmega5C23.c1904 (by decide) ok264 LibAOmega5C23.ok1904

def c261 : RCert := RCert.splitP 4 21 LibAOmega5C01.c262 c263
theorem ok261 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] c261 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 4 21 LibAOmega5C01.c262 c263 (by decide) LibAOmega5C01.ok262 ok263

def c260 : RCert := RCert.tight 3 c261
theorem ok260 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] c260 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] 3 c261 (by decide) ok261

def c258 : RCert := RCert.splitP 3 17 LibAOmega5C01.c259 c260
theorem ok258 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] c258 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] 3 17 LibAOmega5C01.c259 c260 (by decide) LibAOmega5C01.ok259 ok260

def c257 : RCert := RCert.tight 3 c258
theorem ok257 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨16, none, 1, none⟩] c257 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨16, none, 1, none⟩] 3 c258 (by decide) ok258

def c256 : RCert := RCert.tight 2 c257
theorem ok256 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] c256 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨16, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 c257 (by decide) ok257

def c254 : RCert := RCert.splitP 2 15 LibAOmega5C01.c255 c256
theorem ok254 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] c254 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨16, none, 1, none⟩] 2 15 LibAOmega5C01.c255 c256 (by decide) LibAOmega5C01.ok255 ok256

def c253 : RCert := RCert.tight 3 c254
theorem ok253 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨12, none, 1, none⟩] c253 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 c254 (by decide) ok254

def c252 : RCert := RCert.tight 2 c253
theorem ok252 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c252 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨14, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 c253 (by decide) ok253

def c250 : RCert := RCert.splitP 2 13 LibAOmega5C01.c251 c252
theorem ok250 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c250 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 8, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 13 LibAOmega5C01.c251 c252 (by decide) LibAOmega5C01.ok251 ok252

def c248 : RCert := RCert.splitE 1 7 LibAOmega5C01.c249 c250
theorem ok248 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c248 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 7, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 7 LibAOmega5C01.c249 c250 (by decide) LibAOmega5C01.ok249 ok250

def c246 : RCert := RCert.splitE 1 6 LibAOmega5C01.c247 c248
theorem ok246 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c246 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 6, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 6 LibAOmega5C01.c247 c248 (by decide) LibAOmega5C01.ok247 ok248

def c244 : RCert := RCert.splitE 1 5 LibAOmega5C01.c245 c246
theorem ok244 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 5, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c244 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 5, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 5 LibAOmega5C01.c245 c246 (by decide) LibAOmega5C01.ok245 ok246

def c242 : RCert := RCert.splitE 1 4 LibAOmega5C01.c243 c244
theorem ok242 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 4, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c242 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 4, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 4 LibAOmega5C01.c243 c244 (by decide) LibAOmega5C01.ok243 ok244

def c240 : RCert := RCert.splitE 1 3 LibAOmega5C01.c241 c242
theorem ok240 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 3, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c240 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 3, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 3 LibAOmega5C01.c241 c242 (by decide) LibAOmega5C01.ok241 ok242

def c238 : RCert := RCert.splitE 1 2 LibAOmega5C01.c239 c240
theorem ok238 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c238 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 2, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 2 LibAOmega5C01.c239 c240 (by decide) LibAOmega5C01.ok239 ok240

def c52 : RCert := RCert.splitE 1 1 c53 c238
theorem ok52 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c52 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 4), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 1 c53 c238 (by decide) ok53 ok238

def c51 : RCert := RCert.splitP 1 4 c52 LibAOmega5C23.c1905
theorem ok51 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 5), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c51 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 5), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 4 c52 LibAOmega5C23.c1905 (by decide) ok52 LibAOmega5C23.ok1905

def c1921 : RCert := RCert.splitE 1 4 LibAOmega5C23.c1922 LibAOmega5C23.c1923
theorem ok1921 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c1921 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 4, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 1 4 LibAOmega5C23.c1922 LibAOmega5C23.c1923 (by decide) LibAOmega5C23.ok1922 LibAOmega5C23.ok1923

def c1919 : RCert := RCert.splitE 1 3 LibAOmega5C23.c1920 c1921
theorem ok1919 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c1919 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 3, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 1 3 LibAOmega5C23.c1920 c1921 (by decide) LibAOmega5C23.ok1920 ok1921

def c1917 : RCert := RCert.splitE 1 2 LibAOmega5C23.c1918 c1919
theorem ok1917 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c1917 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 2, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 1 2 LibAOmega5C23.c1918 c1919 (by decide) LibAOmega5C23.ok1918 ok1919

def c1915 : RCert := RCert.splitE 1 1 LibAOmega5C23.c1916 c1917
theorem ok1915 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] c1915 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩] 1 1 LibAOmega5C23.c1916 c1917 (by decide) LibAOmega5C23.ok1916 ok1917

def c1913 : RCert := RCert.splitP 4 15 LibAOmega5C23.c1914 c1915
theorem ok1913 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] c1913 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩] 4 15 LibAOmega5C23.c1914 c1915 (by decide) LibAOmega5C23.ok1914 ok1915

def c1912 : RCert := RCert.tight 3 c1913
theorem ok1912 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩] c1912 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 c1913 (by decide) ok1913

def c1910 : RCert := RCert.splitP 3 11 LibAOmega5C23.c1911 c1912
theorem ok1910 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩] c1910 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩] 3 11 LibAOmega5C23.c1911 c1912 (by decide) LibAOmega5C23.ok1911 ok1912

def c1909 : RCert := RCert.tight 2 c1910
theorem ok1909 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c1909 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨10, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 c1910 (by decide) ok1910

def c1907 : RCert := RCert.splitP 2 9 LibAOmega5C23.c1908 c1909
theorem ok1907 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c1907 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨7, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 2 9 LibAOmega5C23.c1908 c1909 (by decide) LibAOmega5C23.ok1908 ok1909

def c1906 : RCert := RCert.tight 1 c1907
theorem ok1906 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c1906 = true :=
  @tight_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 c1907 (by decide) ok1907

def c50 : RCert := RCert.splitP 1 5 c51 c1906
theorem ok50 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 6), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c50 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 6), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 5 c51 c1906 (by decide) ok51 ok1906

def c49 : RCert := RCert.splitP 1 6 c50 LibAOmega5C23.c1924
theorem ok49 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, (some 9), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c49 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, (some 9), 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 6 c50 LibAOmega5C23.c1924 (by decide) ok50 LibAOmega5C23.ok1924

def c48 : RCert := RCert.splitP 1 9 c49 LibAOmega5C23.c1925
theorem ok48 : checkR [⟨2, (some 2), 8, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c48 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 1 9 c49 LibAOmega5C23.c1925 (by decide) ok49 LibAOmega5C23.ok1925

def c46 : RCert := RCert.splitE 0 7 LibAOmega5C00.c47 c48
theorem ok46 : checkR [⟨2, (some 2), 7, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c46 = true :=
  @splitE_ok [⟨2, (some 2), 7, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 7 LibAOmega5C00.c47 c48 (by decide) LibAOmega5C00.ok47 ok48

def c34 : RCert := RCert.splitE 0 6 c35 c46
theorem ok34 : checkR [⟨2, (some 2), 6, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c34 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 6 c35 c46 (by decide) ok35 ok46

def c32 : RCert := RCert.splitE 0 5 LibAOmega5C00.c33 c34
theorem ok32 : checkR [⟨2, (some 2), 5, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c32 = true :=
  @splitE_ok [⟨2, (some 2), 5, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 5 LibAOmega5C00.c33 c34 (by decide) LibAOmega5C00.ok33 ok34

def c30 : RCert := RCert.splitE 0 4 LibAOmega5C00.c31 c32
theorem ok30 : checkR [⟨2, (some 2), 4, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c30 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 4 LibAOmega5C00.c31 c32 (by decide) LibAOmega5C00.ok31 ok32

def c28 : RCert := RCert.splitE 0 3 LibAOmega5C00.c29 c30
theorem ok28 : checkR [⟨2, (some 2), 3, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c28 = true :=
  @splitE_ok [⟨2, (some 2), 3, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 3 LibAOmega5C00.c29 c30 (by decide) LibAOmega5C00.ok29 ok30

def c20 : RCert := RCert.splitE 0 2 c21 c28
theorem ok20 : checkR [⟨2, (some 2), 2, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c20 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 2 c21 c28 (by decide) ok21 ok28

def c18 : RCert := RCert.splitE 0 1 LibAOmega5C00.c19 c20
theorem ok18 : checkR [⟨2, (some 2), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c18 = true :=
  @splitE_ok [⟨2, (some 2), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 1 LibAOmega5C00.c19 c20 (by decide) LibAOmega5C00.ok19 ok20

def c17 : RCert := RCert.splitP 0 2 c18 LibAOmega5C23.c1926
theorem ok17 : checkR [⟨2, (some 3), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c17 = true :=
  @splitP_ok [⟨2, (some 3), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 2 c18 LibAOmega5C23.c1926 (by decide) ok18 LibAOmega5C23.ok1926

def c16 : RCert := RCert.splitP 0 3 c17 LibAOmega5C23.c1927
theorem ok16 : checkR [⟨2, (some 4), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c16 = true :=
  @splitP_ok [⟨2, (some 4), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 3 c17 LibAOmega5C23.c1927 (by decide) ok17 LibAOmega5C23.ok1927

def c15 : RCert := RCert.splitP 0 4 c16 LibAOmega5C23.c1928
theorem ok15 : checkR [⟨2, (some 5), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c15 = true :=
  @splitP_ok [⟨2, (some 5), 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 4 c16 LibAOmega5C23.c1928 (by decide) ok16 LibAOmega5C23.ok1928

def c14 : RCert := RCert.splitP 0 5 c15 LibAOmega5C23.c1929
theorem ok14 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] c14 = true :=
  @splitP_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨12, none, 1, none⟩] 0 5 c15 LibAOmega5C23.c1929 (by decide) ok15 LibAOmega5C23.ok1929

def c12 : RCert := RCert.splitP 4 11 LibAOmega5C00.c13 c14
theorem ok12 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨11, none, 1, none⟩] c12 = true :=
  @splitP_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨11, none, 1, none⟩] 4 11 LibAOmega5C00.c13 c14 (by decide) LibAOmega5C00.ok13 ok14

def c11 : RCert := RCert.tight 3 c12
theorem ok11 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨8, none, 1, none⟩] c11 = true :=
  @tight_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨10, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 c12 (by decide) ok12

def c9 : RCert := RCert.splitP 3 9 LibAOmega5C00.c10 c11
theorem ok9 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] c9 = true :=
  @splitP_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨8, none, 1, none⟩] 3 9 LibAOmega5C00.c10 c11 (by decide) LibAOmega5C00.ok10 ok11

def c8 : RCert := RCert.tight 3 c9
theorem ok8 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨7, none, 1, none⟩] c8 = true :=
  @tight_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩, ⟨7, none, 1, none⟩] 3 c9 (by decide) ok9

def c7 : RCert := RCert.tight 2 c8
theorem ok7 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩] c7 = true :=
  @tight_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩] 2 c8 (by decide) ok8

def c5 : RCert := RCert.splitP 2 5 LibAOmega5C00.c6 c7
theorem ok5 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩] c5 = true :=
  @splitP_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨7, none, 1, none⟩] 2 5 LibAOmega5C00.c6 c7 (by decide) LibAOmega5C00.ok6 ok7

def c4 : RCert := RCert.tight 3 c5
theorem ok4 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨6, none, 1, none⟩] c4 = true :=
  @tight_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩, ⟨6, none, 1, none⟩] 3 c5 (by decide) ok5

def c3 : RCert := RCert.tight 2 c4
theorem ok3 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] c3 = true :=
  @tight_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] 2 c4 (by decide) ok4

def c2 : RCert := RCert.tight 1 c3
theorem ok2 : checkR [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] c2 = true :=
  @tight_ok [⟨2, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] 1 c3 (by decide) ok3

def c0 : RCert := RCert.splitP 1 3 LibAOmega5C00.c1 c2
theorem ok0 : checkR [⟨2, none, 1, none⟩, ⟨3, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] c0 = true :=
  @splitP_ok [⟨2, none, 1, none⟩, ⟨3, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] 1 3 LibAOmega5C00.c1 c2 (by decide) LibAOmega5C00.ok1 ok2

/-- The whole certificate on the open box. -/
theorem cert_ok : checkR [⟨2, none, 1, none⟩, ⟨3, none, 1, none⟩, ⟨4, none, 1, none⟩, ⟨5, none, 1, none⟩, ⟨6, none, 1, none⟩] c0 = true := ok0

end LibAOmega5Box

#print axioms LibAOmega5Box.cert_ok
