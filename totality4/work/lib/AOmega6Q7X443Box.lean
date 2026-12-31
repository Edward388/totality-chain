/-
  lib/AOmega6Q7X443Box.lean — T46 shared library: the certificate tree of AOmega6Q7X443 above the chunks (204 inner nodes, 205 chunks in 78 modules, 1258213 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.AOmega6Q7X443C00
import lib.AOmega6Q7X443C01
import lib.AOmega6Q7X443C02
import lib.AOmega6Q7X443C03
import lib.AOmega6Q7X443C04
import lib.AOmega6Q7X443C05
import lib.AOmega6Q7X443C06
import lib.AOmega6Q7X443C07
import lib.AOmega6Q7X443C08
import lib.AOmega6Q7X443C09
import lib.AOmega6Q7X443C10
import lib.AOmega6Q7X443C11
import lib.AOmega6Q7X443C12
import lib.AOmega6Q7X443C13
import lib.AOmega6Q7X443C14
import lib.AOmega6Q7X443C15
import lib.AOmega6Q7X443C16
import lib.AOmega6Q7X443C17
import lib.AOmega6Q7X443C18
import lib.AOmega6Q7X443C19
import lib.AOmega6Q7X443C20
import lib.AOmega6Q7X443C21
import lib.AOmega6Q7X443C22
import lib.AOmega6Q7X443C23
import lib.AOmega6Q7X443C24
import lib.AOmega6Q7X443C25
import lib.AOmega6Q7X443C26
import lib.AOmega6Q7X443C27
import lib.AOmega6Q7X443C28
import lib.AOmega6Q7X443C29
import lib.AOmega6Q7X443C30
import lib.AOmega6Q7X443C31
import lib.AOmega6Q7X443C32
import lib.AOmega6Q7X443C33
import lib.AOmega6Q7X443C34
import lib.AOmega6Q7X443C35
import lib.AOmega6Q7X443C36
import lib.AOmega6Q7X443C37
import lib.AOmega6Q7X443C38
import lib.AOmega6Q7X443C39
import lib.AOmega6Q7X443C40
import lib.AOmega6Q7X443C41
import lib.AOmega6Q7X443C42
import lib.AOmega6Q7X443C43
import lib.AOmega6Q7X443C44
import lib.AOmega6Q7X443C45
import lib.AOmega6Q7X443C46
import lib.AOmega6Q7X443C47
import lib.AOmega6Q7X443C48
import lib.AOmega6Q7X443C49
import lib.AOmega6Q7X443C50
import lib.AOmega6Q7X443C51
import lib.AOmega6Q7X443C52
import lib.AOmega6Q7X443C53
import lib.AOmega6Q7X443C54
import lib.AOmega6Q7X443C55
import lib.AOmega6Q7X443C56
import lib.AOmega6Q7X443C57
import lib.AOmega6Q7X443C58
import lib.AOmega6Q7X443C59
import lib.AOmega6Q7X443C60
import lib.AOmega6Q7X443C61
import lib.AOmega6Q7X443C62
import lib.AOmega6Q7X443C63
import lib.AOmega6Q7X443C64
import lib.AOmega6Q7X443C65
import lib.AOmega6Q7X443C66
import lib.AOmega6Q7X443C67
import lib.AOmega6Q7X443C68
import lib.AOmega6Q7X443C69
import lib.AOmega6Q7X443C70
import lib.AOmega6Q7X443C71
import lib.AOmega6Q7X443C72
import lib.AOmega6Q7X443C73
import lib.AOmega6Q7X443C74
import lib.AOmega6Q7X443C75
import lib.AOmega6Q7X443C76
import lib.AOmega6Q7X443C77

set_option maxRecDepth 100000

namespace LibAOmega6Q7X443Box
open LibABoxRange LibABoxSplit

def c65 : RCert := RCert.splitP 5 21977 LibAOmega6Q7X443C00.c66 LibAOmega6Q7X443C01.c67
theorem ok65 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14652, (some 29302), 1, none⟩] c65 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14652, (some 29302), 1, none⟩] 5 21977 LibAOmega6Q7X443C00.c66 LibAOmega6Q7X443C01.c67 (by decide) LibAOmega6Q7X443C00.ok66 LibAOmega6Q7X443C01.ok67

def c64 : RCert := RCert.splitP 5 29302 c65 LibAOmega6Q7X443C01.c68
theorem ok64 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14652, (some 29305), 1, none⟩] c64 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14652, (some 29305), 1, none⟩] 5 29302 c65 LibAOmega6Q7X443C01.c68 (by decide) ok65 LibAOmega6Q7X443C01.ok68

def c75 : RCert := RCert.splitP 5 36635 LibAOmega6Q7X443C02.c76 LibAOmega6Q7X443C03.c77
theorem ok75 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 43960), 1, none⟩] c75 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 43960), 1, none⟩] 5 36635 LibAOmega6Q7X443C02.c76 LibAOmega6Q7X443C03.c77 (by decide) LibAOmega6Q7X443C02.ok76 LibAOmega6Q7X443C03.ok77

def c74 : RCert := RCert.splitP 5 43960 c75 LibAOmega6Q7X443C03.c78
theorem ok74 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 43961), 1, none⟩] c74 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 43961), 1, none⟩] 5 43960 c75 LibAOmega6Q7X443C03.c78 (by decide) ok75 LibAOmega6Q7X443C03.ok78

def c79 : RCert := RCert.splitP 5 51287 LibAOmega6Q7X443C04.c80 LibAOmega6Q7X443C05.c81
theorem ok79 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨43962, (some 58612), 1, none⟩] c79 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨43962, (some 58612), 1, none⟩] 5 51287 LibAOmega6Q7X443C04.c80 LibAOmega6Q7X443C05.c81 (by decide) LibAOmega6Q7X443C04.ok80 LibAOmega6Q7X443C05.ok81

def c73 : RCert := RCert.splitP 5 43961 c74 c79
theorem ok73 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 58612), 1, none⟩] c73 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 58612), 1, none⟩] 5 43961 c74 c79 (by decide) ok74 ok79

def c72 : RCert := RCert.splitP 5 58612 c73 LibAOmega6Q7X443C05.c82
theorem ok72 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 58621), 1, none⟩] c72 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, (some 58621), 1, none⟩] 5 58612 c73 LibAOmega6Q7X443C05.c82 (by decide) ok73 LibAOmega6Q7X443C05.ok82

def c91 : RCert := RCert.splitP 5 65953 LibAOmega6Q7X443C06.c92 LibAOmega6Q7X443C07.c93
theorem ok91 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 73276), 1, none⟩] c91 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 73276), 1, none⟩] 5 65953 LibAOmega6Q7X443C06.c92 LibAOmega6Q7X443C07.c93 (by decide) LibAOmega6Q7X443C06.ok92 LibAOmega6Q7X443C07.ok93

def c90 : RCert := RCert.splitP 5 73276 c91 LibAOmega6Q7X443C07.c94
theorem ok90 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 73286), 1, none⟩] c90 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 73286), 1, none⟩] 5 73276 c91 LibAOmega6Q7X443C07.c94 (by decide) ok91 LibAOmega6Q7X443C07.ok94

def c97 : RCert := RCert.splitP 5 80616 LibAOmega6Q7X443C08.c98 LibAOmega6Q7X443C09.c99
theorem ok97 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨73290, (some 87942), 1, none⟩] c97 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨73290, (some 87942), 1, none⟩] 5 80616 LibAOmega6Q7X443C08.c98 LibAOmega6Q7X443C09.c99 (by decide) LibAOmega6Q7X443C08.ok98 LibAOmega6Q7X443C09.ok99

def c95 : RCert := RCert.splitP 5 73289 LibAOmega6Q7X443C07.c96 c97
theorem ok95 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨73287, (some 87942), 1, none⟩] c95 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨73287, (some 87942), 1, none⟩] 5 73289 LibAOmega6Q7X443C07.c96 c97 (by decide) LibAOmega6Q7X443C07.ok96 ok97

def c89 : RCert := RCert.splitP 5 73286 c90 c95
theorem ok89 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 87942), 1, none⟩] c89 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 87942), 1, none⟩] 5 73286 c90 c95 (by decide) ok90 ok95

def c88 : RCert := RCert.splitP 5 87942 c89 LibAOmega6Q7X443C09.c100
theorem ok88 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 87944), 1, none⟩] c88 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 87944), 1, none⟩] 5 87942 c89 LibAOmega6Q7X443C09.c100 (by decide) ok89 LibAOmega6Q7X443C09.ok100

def c109 : RCert := RCert.splitP 5 98946 LibAOmega6Q7X443C11.c110 LibAOmega6Q7X443C12.c111
theorem ok109 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨95286, (some 102606), 1, none⟩] c109 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨95286, (some 102606), 1, none⟩] 5 98946 LibAOmega6Q7X443C11.c110 LibAOmega6Q7X443C12.c111 (by decide) LibAOmega6Q7X443C11.ok110 LibAOmega6Q7X443C12.ok111

def c107 : RCert := RCert.splitP 5 95285 LibAOmega6Q7X443C10.c108 c109
theorem ok107 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨95283, (some 102606), 1, none⟩] c107 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨95283, (some 102606), 1, none⟩] 5 95285 LibAOmega6Q7X443C10.c108 c109 (by decide) LibAOmega6Q7X443C10.ok108 ok109

def c105 : RCert := RCert.splitP 5 95282 LibAOmega6Q7X443C10.c106 c107
theorem ok105 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87958, (some 102606), 1, none⟩] c105 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87958, (some 102606), 1, none⟩] 5 95282 LibAOmega6Q7X443C10.c106 c107 (by decide) LibAOmega6Q7X443C10.ok106 ok107

def c104 : RCert := RCert.splitP 5 102606 c105 LibAOmega6Q7X443C12.c112
theorem ok104 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87958, (some 102608), 1, none⟩] c104 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87958, (some 102608), 1, none⟩] 5 102606 c105 LibAOmega6Q7X443C12.c112 (by decide) ok105 LibAOmega6Q7X443C12.ok112

def c117 : RCert := RCert.splitP 5 106264 LibAOmega6Q7X443C13.c118 LibAOmega6Q7X443C14.c119
theorem ok117 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102610, (some 109918), 1, none⟩] c117 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102610, (some 109918), 1, none⟩] 5 106264 LibAOmega6Q7X443C13.c118 LibAOmega6Q7X443C14.c119 (by decide) LibAOmega6Q7X443C13.ok118 LibAOmega6Q7X443C14.ok119

def c116 : RCert := RCert.splitP 5 109918 c117 LibAOmega6Q7X443C14.c120
theorem ok116 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102610, (some 109934), 1, none⟩] c116 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102610, (some 109934), 1, none⟩] 5 109918 c117 LibAOmega6Q7X443C14.c120 (by decide) ok117 LibAOmega6Q7X443C14.ok120

def c123 : RCert := RCert.splitP 5 113597 LibAOmega6Q7X443C15.c124 LibAOmega6Q7X443C16.c125
theorem ok123 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨109936, (some 117258), 1, none⟩] c123 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨109936, (some 117258), 1, none⟩] 5 113597 LibAOmega6Q7X443C15.c124 LibAOmega6Q7X443C16.c125 (by decide) LibAOmega6Q7X443C15.ok124 LibAOmega6Q7X443C16.ok125

def c121 : RCert := RCert.splitP 5 109935 LibAOmega6Q7X443C14.c122 c123
theorem ok121 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨109935, (some 117258), 1, none⟩] c121 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨109935, (some 117258), 1, none⟩] 5 109935 LibAOmega6Q7X443C14.c122 c123 (by decide) LibAOmega6Q7X443C14.ok122 ok123

def c115 : RCert := RCert.splitP 5 109934 c116 c121
theorem ok115 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102610, (some 117258), 1, none⟩] c115 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102610, (some 117258), 1, none⟩] 5 109934 c116 c121 (by decide) ok116 ok121

def c113 : RCert := RCert.splitP 5 102609 LibAOmega6Q7X443C12.c114 c115
theorem ok113 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102609, (some 117258), 1, none⟩] c113 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨102609, (some 117258), 1, none⟩] 5 102609 LibAOmega6Q7X443C12.c114 c115 (by decide) LibAOmega6Q7X443C12.ok114 ok115

def c103 : RCert := RCert.splitP 5 102608 c104 c113
theorem ok103 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87958, (some 117258), 1, none⟩] c103 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87958, (some 117258), 1, none⟩] 5 102608 c104 c113 (by decide) ok104 ok113

def c101 : RCert := RCert.splitP 5 87957 LibAOmega6Q7X443C09.c102 c103
theorem ok101 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87945, (some 117258), 1, none⟩] c101 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨87945, (some 117258), 1, none⟩] 5 87957 LibAOmega6Q7X443C09.c102 c103 (by decide) LibAOmega6Q7X443C09.ok102 ok103

def c87 : RCert := RCert.splitP 5 87944 c88 c101
theorem ok87 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 117258), 1, none⟩] c87 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 117258), 1, none⟩] 5 87944 c88 c101 (by decide) ok88 ok101

def c86 : RCert := RCert.splitP 5 117258 c87 LibAOmega6Q7X443C16.c126
theorem ok86 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 117261), 1, none⟩] c86 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, (some 117261), 1, none⟩] 5 117258 c87 LibAOmega6Q7X443C16.c126 (by decide) ok87 LibAOmega6Q7X443C16.ok126

def c139 : RCert := RCert.splitP 5 120922 LibAOmega6Q7X443C17.c140 LibAOmega6Q7X443C18.c141
theorem ok139 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 124576), 1, none⟩] c139 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 124576), 1, none⟩] 5 120922 LibAOmega6Q7X443C17.c140 LibAOmega6Q7X443C18.c141 (by decide) LibAOmega6Q7X443C17.ok140 LibAOmega6Q7X443C18.ok141

def c138 : RCert := RCert.splitP 5 124576 c139 LibAOmega6Q7X443C18.c142
theorem ok138 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 124588), 1, none⟩] c138 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 124588), 1, none⟩] 5 124576 c139 LibAOmega6Q7X443C18.c142 (by decide) ok139 LibAOmega6Q7X443C18.ok142

def c145 : RCert := RCert.splitP 5 128254 LibAOmega6Q7X443C19.c146 LibAOmega6Q7X443C20.c147
theorem ok145 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨124600, (some 131908), 1, none⟩] c145 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨124600, (some 131908), 1, none⟩] 5 128254 LibAOmega6Q7X443C19.c146 LibAOmega6Q7X443C20.c147 (by decide) LibAOmega6Q7X443C19.ok146 LibAOmega6Q7X443C20.ok147

def c143 : RCert := RCert.splitP 5 124599 LibAOmega6Q7X443C18.c144 c145
theorem ok143 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨124589, (some 131908), 1, none⟩] c143 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨124589, (some 131908), 1, none⟩] 5 124599 LibAOmega6Q7X443C18.c144 c145 (by decide) LibAOmega6Q7X443C18.ok144 ok145

def c137 : RCert := RCert.splitP 5 124588 c138 c143
theorem ok137 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 131908), 1, none⟩] c137 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 131908), 1, none⟩] 5 124588 c138 c143 (by decide) ok138 ok143

def c136 : RCert := RCert.splitP 5 131908 c137 LibAOmega6Q7X443C20.c148
theorem ok136 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 131924), 1, none⟩] c136 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 131924), 1, none⟩] 5 131908 c137 LibAOmega6Q7X443C20.c148 (by decide) ok137 LibAOmega6Q7X443C20.ok148

def c153 : RCert := RCert.splitP 5 135583 LibAOmega6Q7X443C21.c154 LibAOmega6Q7X443C22.c155
theorem ok153 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131926, (some 139240), 1, none⟩] c153 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131926, (some 139240), 1, none⟩] 5 135583 LibAOmega6Q7X443C21.c154 LibAOmega6Q7X443C22.c155 (by decide) LibAOmega6Q7X443C21.ok154 LibAOmega6Q7X443C22.ok155

def c152 : RCert := RCert.splitP 5 139240 c153 LibAOmega6Q7X443C22.c156
theorem ok152 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131926, (some 139253), 1, none⟩] c152 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131926, (some 139253), 1, none⟩] 5 139240 c153 LibAOmega6Q7X443C22.c156 (by decide) ok153 LibAOmega6Q7X443C22.ok156

def c159 : RCert := RCert.splitP 5 142923 LibAOmega6Q7X443C23.c160 LibAOmega6Q7X443C24.c161
theorem ok159 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨139266, (some 146580), 1, none⟩] c159 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨139266, (some 146580), 1, none⟩] 5 142923 LibAOmega6Q7X443C23.c160 LibAOmega6Q7X443C24.c161 (by decide) LibAOmega6Q7X443C23.ok160 LibAOmega6Q7X443C24.ok161

def c157 : RCert := RCert.splitP 5 139265 LibAOmega6Q7X443C22.c158 c159
theorem ok157 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨139254, (some 146580), 1, none⟩] c157 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨139254, (some 146580), 1, none⟩] 5 139265 LibAOmega6Q7X443C22.c158 c159 (by decide) LibAOmega6Q7X443C22.ok158 ok159

def c151 : RCert := RCert.splitP 5 139253 c152 c157
theorem ok151 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131926, (some 146580), 1, none⟩] c151 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131926, (some 146580), 1, none⟩] 5 139253 c152 c157 (by decide) ok152 ok157

def c149 : RCert := RCert.splitP 5 131925 LibAOmega6Q7X443C20.c150 c151
theorem ok149 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131925, (some 146580), 1, none⟩] c149 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨131925, (some 146580), 1, none⟩] 5 131925 LibAOmega6Q7X443C20.c150 c151 (by decide) LibAOmega6Q7X443C20.ok150 ok151

def c135 : RCert := RCert.splitP 5 131924 c136 c149
theorem ok135 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 146580), 1, none⟩] c135 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 146580), 1, none⟩] 5 131924 c136 c149 (by decide) ok136 ok149

def c134 : RCert := RCert.splitP 5 146580 c135 LibAOmega6Q7X443C24.c162
theorem ok134 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 146582), 1, none⟩] c134 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 146582), 1, none⟩] 5 146580 c135 LibAOmega6Q7X443C24.c162 (by decide) ok135 LibAOmega6Q7X443C24.ok162

def c169 : RCert := RCert.splitP 5 150257 LibAOmega6Q7X443C25.c170 LibAOmega6Q7X443C26.c171
theorem ok169 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 153912), 1, none⟩] c169 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 153912), 1, none⟩] 5 150257 LibAOmega6Q7X443C25.c170 LibAOmega6Q7X443C26.c171 (by decide) LibAOmega6Q7X443C25.ok170 LibAOmega6Q7X443C26.ok171

def c168 : RCert := RCert.splitP 5 153912 c169 LibAOmega6Q7X443C26.c172
theorem ok168 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 153919), 1, none⟩] c168 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 153919), 1, none⟩] 5 153912 c169 LibAOmega6Q7X443C26.c172 (by decide) ok169 LibAOmega6Q7X443C26.ok172

def c175 : RCert := RCert.splitP 5 157582 LibAOmega6Q7X443C27.c176 LibAOmega6Q7X443C28.c177
theorem ok175 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨153928, (some 161236), 1, none⟩] c175 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨153928, (some 161236), 1, none⟩] 5 157582 LibAOmega6Q7X443C27.c176 LibAOmega6Q7X443C28.c177 (by decide) LibAOmega6Q7X443C27.ok176 LibAOmega6Q7X443C28.ok177

def c173 : RCert := RCert.splitP 5 153927 LibAOmega6Q7X443C26.c174 c175
theorem ok173 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨153920, (some 161236), 1, none⟩] c173 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨153920, (some 161236), 1, none⟩] 5 153927 LibAOmega6Q7X443C26.c174 c175 (by decide) LibAOmega6Q7X443C26.ok174 ok175

def c167 : RCert := RCert.splitP 5 153919 c168 c173
theorem ok167 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 161236), 1, none⟩] c167 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 161236), 1, none⟩] 5 153919 c168 c173 (by decide) ok168 ok173

def c166 : RCert := RCert.splitP 5 161236 c167 LibAOmega6Q7X443C28.c178
theorem ok166 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 161249), 1, none⟩] c166 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 161249), 1, none⟩] 5 161236 c167 LibAOmega6Q7X443C28.c178 (by decide) ok167 LibAOmega6Q7X443C28.ok178

def c183 : RCert := RCert.splitP 5 164910 LibAOmega6Q7X443C29.c184 LibAOmega6Q7X443C30.c185
theorem ok183 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161262, (some 168558), 1, none⟩] c183 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161262, (some 168558), 1, none⟩] 5 164910 LibAOmega6Q7X443C29.c184 LibAOmega6Q7X443C30.c185 (by decide) LibAOmega6Q7X443C29.ok184 LibAOmega6Q7X443C30.ok185

def c182 : RCert := RCert.splitP 5 168558 c183 LibAOmega6Q7X443C30.c186
theorem ok182 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161262, (some 168579), 1, none⟩] c182 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161262, (some 168579), 1, none⟩] 5 168558 c183 LibAOmega6Q7X443C30.c186 (by decide) ok183 LibAOmega6Q7X443C30.ok186

def c189 : RCert := RCert.splitP 5 172247 LibAOmega6Q7X443C31.c190 LibAOmega6Q7X443C32.c191
theorem ok189 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨168598, (some 175896), 1, none⟩] c189 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨168598, (some 175896), 1, none⟩] 5 172247 LibAOmega6Q7X443C31.c190 LibAOmega6Q7X443C32.c191 (by decide) LibAOmega6Q7X443C31.ok190 LibAOmega6Q7X443C32.ok191

def c187 : RCert := RCert.splitP 5 168597 LibAOmega6Q7X443C30.c188 c189
theorem ok187 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨168580, (some 175896), 1, none⟩] c187 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨168580, (some 175896), 1, none⟩] 5 168597 LibAOmega6Q7X443C30.c188 c189 (by decide) LibAOmega6Q7X443C30.ok188 ok189

def c181 : RCert := RCert.splitP 5 168579 c182 c187
theorem ok181 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161262, (some 175896), 1, none⟩] c181 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161262, (some 175896), 1, none⟩] 5 168579 c182 c187 (by decide) ok182 ok187

def c179 : RCert := RCert.splitP 5 161261 LibAOmega6Q7X443C28.c180 c181
theorem ok179 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161250, (some 175896), 1, none⟩] c179 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨161250, (some 175896), 1, none⟩] 5 161261 LibAOmega6Q7X443C28.c180 c181 (by decide) LibAOmega6Q7X443C28.ok180 ok181

def c165 : RCert := RCert.splitP 5 161249 c166 c179
theorem ok165 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 175896), 1, none⟩] c165 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146602, (some 175896), 1, none⟩] 5 161249 c166 c179 (by decide) ok166 ok179

def c163 : RCert := RCert.splitP 5 146601 LibAOmega6Q7X443C24.c164 c165
theorem ok163 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146583, (some 175896), 1, none⟩] c163 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨146583, (some 175896), 1, none⟩] 5 146601 LibAOmega6Q7X443C24.c164 c165 (by decide) LibAOmega6Q7X443C24.ok164 ok165

def c133 : RCert := RCert.splitP 5 146582 c134 c163
theorem ok133 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 175896), 1, none⟩] c133 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 175896), 1, none⟩] 5 146582 c134 c163 (by decide) ok134 ok163

def c132 : RCert := RCert.splitP 5 175896 c133 LibAOmega6Q7X443C32.c192
theorem ok132 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 175898), 1, none⟩] c132 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 175898), 1, none⟩] 5 175896 c133 LibAOmega6Q7X443C32.c192 (by decide) ok133 LibAOmega6Q7X443C32.ok192

def c201 : RCert := RCert.splitP 5 179555 LibAOmega6Q7X443C33.c202 LibAOmega6Q7X443C34.c203
theorem ok201 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 183202), 1, none⟩] c201 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 183202), 1, none⟩] 5 179555 LibAOmega6Q7X443C33.c202 LibAOmega6Q7X443C34.c203 (by decide) LibAOmega6Q7X443C33.ok202 LibAOmega6Q7X443C34.ok203

def c200 : RCert := RCert.splitP 5 183202 c201 LibAOmega6Q7X443C34.c204
theorem ok200 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 183225), 1, none⟩] c200 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 183225), 1, none⟩] 5 183202 c201 LibAOmega6Q7X443C34.c204 (by decide) ok201 LibAOmega6Q7X443C34.ok204

def c207 : RCert := RCert.splitP 5 186894 LibAOmega6Q7X443C35.c208 LibAOmega6Q7X443C36.c209
theorem ok207 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨183246, (some 190542), 1, none⟩] c207 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨183246, (some 190542), 1, none⟩] 5 186894 LibAOmega6Q7X443C35.c208 LibAOmega6Q7X443C36.c209 (by decide) LibAOmega6Q7X443C35.ok208 LibAOmega6Q7X443C36.ok209

def c205 : RCert := RCert.splitP 5 183245 LibAOmega6Q7X443C34.c206 c207
theorem ok205 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨183226, (some 190542), 1, none⟩] c205 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨183226, (some 190542), 1, none⟩] 5 183245 LibAOmega6Q7X443C34.c206 c207 (by decide) LibAOmega6Q7X443C34.ok206 ok207

def c199 : RCert := RCert.splitP 5 183225 c200 c205
theorem ok199 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 190542), 1, none⟩] c199 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 190542), 1, none⟩] 5 183225 c200 c205 (by decide) ok200 ok205

def c198 : RCert := RCert.splitP 5 190542 c199 LibAOmega6Q7X443C36.c210
theorem ok198 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 190560), 1, none⟩] c198 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 190560), 1, none⟩] 5 190542 c199 LibAOmega6Q7X443C36.c210 (by decide) ok199 LibAOmega6Q7X443C36.ok210

def c214 : RCert := RCert.splitP 5 194232 LibAOmega6Q7X443C37.c215 LibAOmega6Q7X443C38.c216
theorem ok214 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨190572, (some 197892), 1, none⟩] c214 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨190572, (some 197892), 1, none⟩] 5 194232 LibAOmega6Q7X443C37.c215 LibAOmega6Q7X443C38.c216 (by decide) LibAOmega6Q7X443C37.ok215 LibAOmega6Q7X443C38.ok216

def c213 : RCert := RCert.splitP 5 197892 c214 LibAOmega6Q7X443C38.c217
theorem ok213 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨190572, (some 205212), 1, none⟩] c213 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨190572, (some 205212), 1, none⟩] 5 197892 c214 LibAOmega6Q7X443C38.c217 (by decide) ok214 LibAOmega6Q7X443C38.ok217

def c211 : RCert := RCert.splitP 5 190571 LibAOmega6Q7X443C36.c212 c213
theorem ok211 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨190561, (some 205212), 1, none⟩] c211 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨190561, (some 205212), 1, none⟩] 5 190571 LibAOmega6Q7X443C36.c212 c213 (by decide) LibAOmega6Q7X443C36.ok212 ok213

def c197 : RCert := RCert.splitP 5 190560 c198 c211
theorem ok197 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 205212), 1, none⟩] c197 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 205212), 1, none⟩] 5 190560 c198 c211 (by decide) ok198 ok211

def c196 : RCert := RCert.splitP 5 205212 c197 LibAOmega6Q7X443C38.c218
theorem ok196 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 205218), 1, none⟩] c196 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 205218), 1, none⟩] 5 205212 c197 LibAOmega6Q7X443C38.c218 (by decide) ok197 LibAOmega6Q7X443C38.ok218

def c195 : RCert := RCert.splitP 5 205218 c196 LibAOmega6Q7X443C38.c219
theorem ok195 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 234528), 1, none⟩] c195 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175908, (some 234528), 1, none⟩] 5 205218 c196 LibAOmega6Q7X443C38.c219 (by decide) ok196 LibAOmega6Q7X443C38.ok219

def c193 : RCert := RCert.splitP 5 175907 LibAOmega6Q7X443C32.c194 c195
theorem ok193 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175899, (some 234528), 1, none⟩] c193 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨175899, (some 234528), 1, none⟩] 5 175907 LibAOmega6Q7X443C32.c194 c195 (by decide) LibAOmega6Q7X443C32.ok194 ok195

def c131 : RCert := RCert.splitP 5 175898 c132 c193
theorem ok131 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 234528), 1, none⟩] c131 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 234528), 1, none⟩] 5 175898 c132 c193 (by decide) ok132 ok193

def c130 : RCert := RCert.splitP 5 234528 c131 LibAOmega6Q7X443C38.c220
theorem ok130 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 234537), 1, none⟩] c130 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, (some 234537), 1, none⟩] 5 234528 c131 LibAOmega6Q7X443C38.c220 (by decide) ok131 LibAOmega6Q7X443C38.ok220

def c129 : RCert := RCert.splitP 5 234537 c130 LibAOmega6Q7X443C38.c221
theorem ok129 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, none, 1, none⟩] c129 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117268, none, 1, none⟩] 5 234537 c130 LibAOmega6Q7X443C38.c221 (by decide) ok130 LibAOmega6Q7X443C38.ok221

def c127 : RCert := RCert.splitP 5 117267 LibAOmega6Q7X443C16.c128 c129
theorem ok127 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117262, none, 1, none⟩] c127 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨117262, none, 1, none⟩] 5 117267 LibAOmega6Q7X443C16.c128 c129 (by decide) LibAOmega6Q7X443C16.ok128 ok129

def c85 : RCert := RCert.splitP 5 117261 c86 c127
theorem ok85 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, none, 1, none⟩] c85 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58630, none, 1, none⟩] 5 117261 c86 c127 (by decide) ok86 ok127

def c83 : RCert := RCert.splitP 5 58629 LibAOmega6Q7X443C05.c84 c85
theorem ok83 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58622, none, 1, none⟩] c83 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨58622, none, 1, none⟩] 5 58629 LibAOmega6Q7X443C05.c84 c85 (by decide) LibAOmega6Q7X443C05.ok84 ok85

def c71 : RCert := RCert.splitP 5 58621 c72 c83
theorem ok71 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, none, 1, none⟩] c71 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29310, none, 1, none⟩] 5 58621 c72 c83 (by decide) ok72 ok83

def c69 : RCert := RCert.splitP 5 29309 LibAOmega6Q7X443C01.c70 c71
theorem ok69 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29306, none, 1, none⟩] c69 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨29306, none, 1, none⟩] 5 29309 LibAOmega6Q7X443C01.c70 c71 (by decide) LibAOmega6Q7X443C01.ok70 ok71

def c63 : RCert := RCert.splitP 5 29305 c64 c69
theorem ok63 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14652, none, 1, none⟩] c63 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14652, none, 1, none⟩] 5 29305 c64 c69 (by decide) ok64 ok69

def c61 : RCert := RCert.splitP 5 14651 LibAOmega6Q7X443C00.c62 c63
theorem ok61 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14642, none, 1, none⟩] c61 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨14642, none, 1, none⟩] 5 14651 LibAOmega6Q7X443C00.c62 c63 (by decide) LibAOmega6Q7X443C00.ok62 ok63

def c59 : RCert := RCert.splitP 5 14641 LibAOmega6Q7X443C00.c60 c61
theorem ok59 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨7320, none, 1, none⟩] c59 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨7320, none, 1, none⟩] 5 14641 LibAOmega6Q7X443C00.c60 c61 (by decide) LibAOmega6Q7X443C00.ok60 ok61

def c57 : RCert := RCert.splitP 5 7319 LibAOmega6Q7X443C00.c58 c59
theorem ok57 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨7318, none, 1, none⟩] c57 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨7318, none, 1, none⟩] 5 7319 LibAOmega6Q7X443C00.c58 c59 (by decide) LibAOmega6Q7X443C00.ok58 ok59

def c55 : RCert := RCert.splitP 5 7317 LibAOmega6Q7X443C00.c56 c57
theorem ok55 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨3658, none, 1, none⟩] c55 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨3658, none, 1, none⟩] 5 7317 LibAOmega6Q7X443C00.c56 c57 (by decide) LibAOmega6Q7X443C00.ok56 ok57

def c53 : RCert := RCert.splitP 5 3657 LibAOmega6Q7X443C00.c54 c55
theorem ok53 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨3646, none, 1, none⟩] c53 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨3646, none, 1, none⟩] 5 3657 LibAOmega6Q7X443C00.c54 c55 (by decide) LibAOmega6Q7X443C00.ok54 ok55

def c51 : RCert := RCert.splitP 5 3645 LibAOmega6Q7X443C00.c52 c53
theorem ok51 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨1822, none, 1, none⟩] c51 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨1822, none, 1, none⟩] 5 3645 LibAOmega6Q7X443C00.c52 c53 (by decide) LibAOmega6Q7X443C00.ok52 ok53

def c49 : RCert := RCert.splitP 5 1821 LibAOmega6Q7X443C00.c50 c51
theorem ok49 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨1814, none, 1, none⟩] c49 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨1814, none, 1, none⟩] 5 1821 LibAOmega6Q7X443C00.c50 c51 (by decide) LibAOmega6Q7X443C00.ok50 ok51

def c47 : RCert := RCert.splitP 5 1813 LibAOmega6Q7X443C00.c48 c49
theorem ok47 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨906, none, 1, none⟩] c47 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨906, none, 1, none⟩] 5 1813 LibAOmega6Q7X443C00.c48 c49 (by decide) LibAOmega6Q7X443C00.ok48 ok49

def c45 : RCert := RCert.splitP 5 905 LibAOmega6Q7X443C00.c46 c47
theorem ok45 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨898, none, 1, none⟩] c45 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨898, none, 1, none⟩] 5 905 LibAOmega6Q7X443C00.c46 c47 (by decide) LibAOmega6Q7X443C00.ok46 ok47

def c43 : RCert := RCert.splitP 5 897 LibAOmega6Q7X443C00.c44 c45
theorem ok43 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨448, none, 1, none⟩] c43 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, (some 6)⟩, ⟨448, none, 1, none⟩] 5 897 LibAOmega6Q7X443C00.c44 c45 (by decide) LibAOmega6Q7X443C00.ok44 ok45

def c246 : RCert := RCert.splitP 5 21977 LibAOmega6Q7X443C38.c247 LibAOmega6Q7X443C39.c248
theorem ok246 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14652, (some 29302), 1, none⟩] c246 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14652, (some 29302), 1, none⟩] 5 21977 LibAOmega6Q7X443C38.c247 LibAOmega6Q7X443C39.c248 (by decide) LibAOmega6Q7X443C38.ok247 LibAOmega6Q7X443C39.ok248

def c245 : RCert := RCert.splitP 5 29302 c246 LibAOmega6Q7X443C39.c249
theorem ok245 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14652, (some 29305), 1, none⟩] c245 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14652, (some 29305), 1, none⟩] 5 29302 c246 LibAOmega6Q7X443C39.c249 (by decide) ok246 LibAOmega6Q7X443C39.ok249

def c256 : RCert := RCert.splitP 5 36635 LibAOmega6Q7X443C40.c257 LibAOmega6Q7X443C41.c258
theorem ok256 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 43960), 1, none⟩] c256 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 43960), 1, none⟩] 5 36635 LibAOmega6Q7X443C40.c257 LibAOmega6Q7X443C41.c258 (by decide) LibAOmega6Q7X443C40.ok257 LibAOmega6Q7X443C41.ok258

def c255 : RCert := RCert.splitP 5 43960 c256 LibAOmega6Q7X443C41.c259
theorem ok255 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 43961), 1, none⟩] c255 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 43961), 1, none⟩] 5 43960 c256 LibAOmega6Q7X443C41.c259 (by decide) ok256 LibAOmega6Q7X443C41.ok259

def c260 : RCert := RCert.splitP 5 51287 LibAOmega6Q7X443C42.c261 LibAOmega6Q7X443C43.c262
theorem ok260 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨43962, (some 58612), 1, none⟩] c260 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨43962, (some 58612), 1, none⟩] 5 51287 LibAOmega6Q7X443C42.c261 LibAOmega6Q7X443C43.c262 (by decide) LibAOmega6Q7X443C42.ok261 LibAOmega6Q7X443C43.ok262

def c254 : RCert := RCert.splitP 5 43961 c255 c260
theorem ok254 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 58612), 1, none⟩] c254 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 58612), 1, none⟩] 5 43961 c255 c260 (by decide) ok255 ok260

def c253 : RCert := RCert.splitP 5 58612 c254 LibAOmega6Q7X443C43.c263
theorem ok253 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 58621), 1, none⟩] c253 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, (some 58621), 1, none⟩] 5 58612 c254 LibAOmega6Q7X443C43.c263 (by decide) ok254 LibAOmega6Q7X443C43.ok263

def c272 : RCert := RCert.splitP 5 65953 LibAOmega6Q7X443C44.c273 LibAOmega6Q7X443C45.c274
theorem ok272 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 73276), 1, none⟩] c272 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 73276), 1, none⟩] 5 65953 LibAOmega6Q7X443C44.c273 LibAOmega6Q7X443C45.c274 (by decide) LibAOmega6Q7X443C44.ok273 LibAOmega6Q7X443C45.ok274

def c271 : RCert := RCert.splitP 5 73276 c272 LibAOmega6Q7X443C45.c275
theorem ok271 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 73286), 1, none⟩] c271 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 73286), 1, none⟩] 5 73276 c272 LibAOmega6Q7X443C45.c275 (by decide) ok272 LibAOmega6Q7X443C45.ok275

def c278 : RCert := RCert.splitP 5 80616 LibAOmega6Q7X443C46.c279 LibAOmega6Q7X443C47.c280
theorem ok278 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨73290, (some 87942), 1, none⟩] c278 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨73290, (some 87942), 1, none⟩] 5 80616 LibAOmega6Q7X443C46.c279 LibAOmega6Q7X443C47.c280 (by decide) LibAOmega6Q7X443C46.ok279 LibAOmega6Q7X443C47.ok280

def c276 : RCert := RCert.splitP 5 73289 LibAOmega6Q7X443C45.c277 c278
theorem ok276 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨73287, (some 87942), 1, none⟩] c276 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨73287, (some 87942), 1, none⟩] 5 73289 LibAOmega6Q7X443C45.c277 c278 (by decide) LibAOmega6Q7X443C45.ok277 ok278

def c270 : RCert := RCert.splitP 5 73286 c271 c276
theorem ok270 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 87942), 1, none⟩] c270 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 87942), 1, none⟩] 5 73286 c271 c276 (by decide) ok271 ok276

def c269 : RCert := RCert.splitP 5 87942 c270 LibAOmega6Q7X443C47.c281
theorem ok269 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 87944), 1, none⟩] c269 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 87944), 1, none⟩] 5 87942 c270 LibAOmega6Q7X443C47.c281 (by decide) ok270 LibAOmega6Q7X443C47.ok281

def c290 : RCert := RCert.splitP 5 98946 LibAOmega6Q7X443C49.c291 LibAOmega6Q7X443C50.c292
theorem ok290 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨95286, (some 102606), 1, none⟩] c290 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨95286, (some 102606), 1, none⟩] 5 98946 LibAOmega6Q7X443C49.c291 LibAOmega6Q7X443C50.c292 (by decide) LibAOmega6Q7X443C49.ok291 LibAOmega6Q7X443C50.ok292

def c288 : RCert := RCert.splitP 5 95285 LibAOmega6Q7X443C48.c289 c290
theorem ok288 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨95283, (some 102606), 1, none⟩] c288 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨95283, (some 102606), 1, none⟩] 5 95285 LibAOmega6Q7X443C48.c289 c290 (by decide) LibAOmega6Q7X443C48.ok289 ok290

def c286 : RCert := RCert.splitP 5 95282 LibAOmega6Q7X443C48.c287 c288
theorem ok286 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87958, (some 102606), 1, none⟩] c286 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87958, (some 102606), 1, none⟩] 5 95282 LibAOmega6Q7X443C48.c287 c288 (by decide) LibAOmega6Q7X443C48.ok287 ok288

def c285 : RCert := RCert.splitP 5 102606 c286 LibAOmega6Q7X443C50.c293
theorem ok285 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87958, (some 102608), 1, none⟩] c285 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87958, (some 102608), 1, none⟩] 5 102606 c286 LibAOmega6Q7X443C50.c293 (by decide) ok286 LibAOmega6Q7X443C50.ok293

def c298 : RCert := RCert.splitP 5 106264 LibAOmega6Q7X443C51.c299 LibAOmega6Q7X443C52.c300
theorem ok298 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102610, (some 109918), 1, none⟩] c298 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102610, (some 109918), 1, none⟩] 5 106264 LibAOmega6Q7X443C51.c299 LibAOmega6Q7X443C52.c300 (by decide) LibAOmega6Q7X443C51.ok299 LibAOmega6Q7X443C52.ok300

def c297 : RCert := RCert.splitP 5 109918 c298 LibAOmega6Q7X443C52.c301
theorem ok297 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102610, (some 109934), 1, none⟩] c297 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102610, (some 109934), 1, none⟩] 5 109918 c298 LibAOmega6Q7X443C52.c301 (by decide) ok298 LibAOmega6Q7X443C52.ok301

def c304 : RCert := RCert.splitP 5 113597 LibAOmega6Q7X443C53.c305 LibAOmega6Q7X443C54.c306
theorem ok304 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨109936, (some 117258), 1, none⟩] c304 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨109936, (some 117258), 1, none⟩] 5 113597 LibAOmega6Q7X443C53.c305 LibAOmega6Q7X443C54.c306 (by decide) LibAOmega6Q7X443C53.ok305 LibAOmega6Q7X443C54.ok306

def c302 : RCert := RCert.splitP 5 109935 LibAOmega6Q7X443C52.c303 c304
theorem ok302 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨109935, (some 117258), 1, none⟩] c302 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨109935, (some 117258), 1, none⟩] 5 109935 LibAOmega6Q7X443C52.c303 c304 (by decide) LibAOmega6Q7X443C52.ok303 ok304

def c296 : RCert := RCert.splitP 5 109934 c297 c302
theorem ok296 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102610, (some 117258), 1, none⟩] c296 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102610, (some 117258), 1, none⟩] 5 109934 c297 c302 (by decide) ok297 ok302

def c294 : RCert := RCert.splitP 5 102609 LibAOmega6Q7X443C50.c295 c296
theorem ok294 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102609, (some 117258), 1, none⟩] c294 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨102609, (some 117258), 1, none⟩] 5 102609 LibAOmega6Q7X443C50.c295 c296 (by decide) LibAOmega6Q7X443C50.ok295 ok296

def c284 : RCert := RCert.splitP 5 102608 c285 c294
theorem ok284 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87958, (some 117258), 1, none⟩] c284 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87958, (some 117258), 1, none⟩] 5 102608 c285 c294 (by decide) ok285 ok294

def c282 : RCert := RCert.splitP 5 87957 LibAOmega6Q7X443C47.c283 c284
theorem ok282 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87945, (some 117258), 1, none⟩] c282 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨87945, (some 117258), 1, none⟩] 5 87957 LibAOmega6Q7X443C47.c283 c284 (by decide) LibAOmega6Q7X443C47.ok283 ok284

def c268 : RCert := RCert.splitP 5 87944 c269 c282
theorem ok268 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 117258), 1, none⟩] c268 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 117258), 1, none⟩] 5 87944 c269 c282 (by decide) ok269 ok282

def c267 : RCert := RCert.splitP 5 117258 c268 LibAOmega6Q7X443C54.c307
theorem ok267 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 117261), 1, none⟩] c267 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, (some 117261), 1, none⟩] 5 117258 c268 LibAOmega6Q7X443C54.c307 (by decide) ok268 LibAOmega6Q7X443C54.ok307

def c320 : RCert := RCert.splitP 5 120922 LibAOmega6Q7X443C55.c321 LibAOmega6Q7X443C56.c322
theorem ok320 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 124576), 1, none⟩] c320 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 124576), 1, none⟩] 5 120922 LibAOmega6Q7X443C55.c321 LibAOmega6Q7X443C56.c322 (by decide) LibAOmega6Q7X443C55.ok321 LibAOmega6Q7X443C56.ok322

def c319 : RCert := RCert.splitP 5 124576 c320 LibAOmega6Q7X443C56.c323
theorem ok319 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 124588), 1, none⟩] c319 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 124588), 1, none⟩] 5 124576 c320 LibAOmega6Q7X443C56.c323 (by decide) ok320 LibAOmega6Q7X443C56.ok323

def c326 : RCert := RCert.splitP 5 128254 LibAOmega6Q7X443C57.c327 LibAOmega6Q7X443C58.c328
theorem ok326 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨124600, (some 131908), 1, none⟩] c326 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨124600, (some 131908), 1, none⟩] 5 128254 LibAOmega6Q7X443C57.c327 LibAOmega6Q7X443C58.c328 (by decide) LibAOmega6Q7X443C57.ok327 LibAOmega6Q7X443C58.ok328

def c324 : RCert := RCert.splitP 5 124599 LibAOmega6Q7X443C56.c325 c326
theorem ok324 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨124589, (some 131908), 1, none⟩] c324 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨124589, (some 131908), 1, none⟩] 5 124599 LibAOmega6Q7X443C56.c325 c326 (by decide) LibAOmega6Q7X443C56.ok325 ok326

def c318 : RCert := RCert.splitP 5 124588 c319 c324
theorem ok318 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 131908), 1, none⟩] c318 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 131908), 1, none⟩] 5 124588 c319 c324 (by decide) ok319 ok324

def c317 : RCert := RCert.splitP 5 131908 c318 LibAOmega6Q7X443C58.c329
theorem ok317 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 131924), 1, none⟩] c317 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 131924), 1, none⟩] 5 131908 c318 LibAOmega6Q7X443C58.c329 (by decide) ok318 LibAOmega6Q7X443C58.ok329

def c334 : RCert := RCert.splitP 5 135583 LibAOmega6Q7X443C59.c335 LibAOmega6Q7X443C60.c336
theorem ok334 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131926, (some 139240), 1, none⟩] c334 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131926, (some 139240), 1, none⟩] 5 135583 LibAOmega6Q7X443C59.c335 LibAOmega6Q7X443C60.c336 (by decide) LibAOmega6Q7X443C59.ok335 LibAOmega6Q7X443C60.ok336

def c333 : RCert := RCert.splitP 5 139240 c334 LibAOmega6Q7X443C60.c337
theorem ok333 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131926, (some 139253), 1, none⟩] c333 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131926, (some 139253), 1, none⟩] 5 139240 c334 LibAOmega6Q7X443C60.c337 (by decide) ok334 LibAOmega6Q7X443C60.ok337

def c340 : RCert := RCert.splitP 5 142923 LibAOmega6Q7X443C61.c341 LibAOmega6Q7X443C62.c342
theorem ok340 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨139266, (some 146580), 1, none⟩] c340 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨139266, (some 146580), 1, none⟩] 5 142923 LibAOmega6Q7X443C61.c341 LibAOmega6Q7X443C62.c342 (by decide) LibAOmega6Q7X443C61.ok341 LibAOmega6Q7X443C62.ok342

def c338 : RCert := RCert.splitP 5 139265 LibAOmega6Q7X443C60.c339 c340
theorem ok338 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨139254, (some 146580), 1, none⟩] c338 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨139254, (some 146580), 1, none⟩] 5 139265 LibAOmega6Q7X443C60.c339 c340 (by decide) LibAOmega6Q7X443C60.ok339 ok340

def c332 : RCert := RCert.splitP 5 139253 c333 c338
theorem ok332 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131926, (some 146580), 1, none⟩] c332 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131926, (some 146580), 1, none⟩] 5 139253 c333 c338 (by decide) ok333 ok338

def c330 : RCert := RCert.splitP 5 131925 LibAOmega6Q7X443C58.c331 c332
theorem ok330 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131925, (some 146580), 1, none⟩] c330 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨131925, (some 146580), 1, none⟩] 5 131925 LibAOmega6Q7X443C58.c331 c332 (by decide) LibAOmega6Q7X443C58.ok331 ok332

def c316 : RCert := RCert.splitP 5 131924 c317 c330
theorem ok316 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 146580), 1, none⟩] c316 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 146580), 1, none⟩] 5 131924 c317 c330 (by decide) ok317 ok330

def c315 : RCert := RCert.splitP 5 146580 c316 LibAOmega6Q7X443C62.c343
theorem ok315 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 146582), 1, none⟩] c315 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 146582), 1, none⟩] 5 146580 c316 LibAOmega6Q7X443C62.c343 (by decide) ok316 LibAOmega6Q7X443C62.ok343

def c350 : RCert := RCert.splitP 5 150257 LibAOmega6Q7X443C63.c351 LibAOmega6Q7X443C64.c352
theorem ok350 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 153912), 1, none⟩] c350 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 153912), 1, none⟩] 5 150257 LibAOmega6Q7X443C63.c351 LibAOmega6Q7X443C64.c352 (by decide) LibAOmega6Q7X443C63.ok351 LibAOmega6Q7X443C64.ok352

def c349 : RCert := RCert.splitP 5 153912 c350 LibAOmega6Q7X443C64.c353
theorem ok349 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 153919), 1, none⟩] c349 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 153919), 1, none⟩] 5 153912 c350 LibAOmega6Q7X443C64.c353 (by decide) ok350 LibAOmega6Q7X443C64.ok353

def c356 : RCert := RCert.splitP 5 157582 LibAOmega6Q7X443C65.c357 LibAOmega6Q7X443C66.c358
theorem ok356 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨153928, (some 161236), 1, none⟩] c356 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨153928, (some 161236), 1, none⟩] 5 157582 LibAOmega6Q7X443C65.c357 LibAOmega6Q7X443C66.c358 (by decide) LibAOmega6Q7X443C65.ok357 LibAOmega6Q7X443C66.ok358

def c354 : RCert := RCert.splitP 5 153927 LibAOmega6Q7X443C64.c355 c356
theorem ok354 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨153920, (some 161236), 1, none⟩] c354 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨153920, (some 161236), 1, none⟩] 5 153927 LibAOmega6Q7X443C64.c355 c356 (by decide) LibAOmega6Q7X443C64.ok355 ok356

def c348 : RCert := RCert.splitP 5 153919 c349 c354
theorem ok348 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 161236), 1, none⟩] c348 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 161236), 1, none⟩] 5 153919 c349 c354 (by decide) ok349 ok354

def c347 : RCert := RCert.splitP 5 161236 c348 LibAOmega6Q7X443C66.c359
theorem ok347 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 161249), 1, none⟩] c347 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 161249), 1, none⟩] 5 161236 c348 LibAOmega6Q7X443C66.c359 (by decide) ok348 LibAOmega6Q7X443C66.ok359

def c364 : RCert := RCert.splitP 5 164910 LibAOmega6Q7X443C67.c365 LibAOmega6Q7X443C68.c366
theorem ok364 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161262, (some 168558), 1, none⟩] c364 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161262, (some 168558), 1, none⟩] 5 164910 LibAOmega6Q7X443C67.c365 LibAOmega6Q7X443C68.c366 (by decide) LibAOmega6Q7X443C67.ok365 LibAOmega6Q7X443C68.ok366

def c363 : RCert := RCert.splitP 5 168558 c364 LibAOmega6Q7X443C68.c367
theorem ok363 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161262, (some 168579), 1, none⟩] c363 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161262, (some 168579), 1, none⟩] 5 168558 c364 LibAOmega6Q7X443C68.c367 (by decide) ok364 LibAOmega6Q7X443C68.ok367

def c370 : RCert := RCert.splitP 5 172247 LibAOmega6Q7X443C69.c371 LibAOmega6Q7X443C70.c372
theorem ok370 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨168598, (some 175896), 1, none⟩] c370 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨168598, (some 175896), 1, none⟩] 5 172247 LibAOmega6Q7X443C69.c371 LibAOmega6Q7X443C70.c372 (by decide) LibAOmega6Q7X443C69.ok371 LibAOmega6Q7X443C70.ok372

def c368 : RCert := RCert.splitP 5 168597 LibAOmega6Q7X443C68.c369 c370
theorem ok368 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨168580, (some 175896), 1, none⟩] c368 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨168580, (some 175896), 1, none⟩] 5 168597 LibAOmega6Q7X443C68.c369 c370 (by decide) LibAOmega6Q7X443C68.ok369 ok370

def c362 : RCert := RCert.splitP 5 168579 c363 c368
theorem ok362 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161262, (some 175896), 1, none⟩] c362 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161262, (some 175896), 1, none⟩] 5 168579 c363 c368 (by decide) ok363 ok368

def c360 : RCert := RCert.splitP 5 161261 LibAOmega6Q7X443C66.c361 c362
theorem ok360 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161250, (some 175896), 1, none⟩] c360 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨161250, (some 175896), 1, none⟩] 5 161261 LibAOmega6Q7X443C66.c361 c362 (by decide) LibAOmega6Q7X443C66.ok361 ok362

def c346 : RCert := RCert.splitP 5 161249 c347 c360
theorem ok346 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 175896), 1, none⟩] c346 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146602, (some 175896), 1, none⟩] 5 161249 c347 c360 (by decide) ok347 ok360

def c344 : RCert := RCert.splitP 5 146601 LibAOmega6Q7X443C62.c345 c346
theorem ok344 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146583, (some 175896), 1, none⟩] c344 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨146583, (some 175896), 1, none⟩] 5 146601 LibAOmega6Q7X443C62.c345 c346 (by decide) LibAOmega6Q7X443C62.ok345 ok346

def c314 : RCert := RCert.splitP 5 146582 c315 c344
theorem ok314 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 175896), 1, none⟩] c314 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 175896), 1, none⟩] 5 146582 c315 c344 (by decide) ok315 ok344

def c313 : RCert := RCert.splitP 5 175896 c314 LibAOmega6Q7X443C70.c373
theorem ok313 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 175898), 1, none⟩] c313 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 175898), 1, none⟩] 5 175896 c314 LibAOmega6Q7X443C70.c373 (by decide) ok314 LibAOmega6Q7X443C70.ok373

def c382 : RCert := RCert.splitP 5 179555 LibAOmega6Q7X443C71.c383 LibAOmega6Q7X443C72.c384
theorem ok382 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 183202), 1, none⟩] c382 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 183202), 1, none⟩] 5 179555 LibAOmega6Q7X443C71.c383 LibAOmega6Q7X443C72.c384 (by decide) LibAOmega6Q7X443C71.ok383 LibAOmega6Q7X443C72.ok384

def c381 : RCert := RCert.splitP 5 183202 c382 LibAOmega6Q7X443C72.c385
theorem ok381 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 183225), 1, none⟩] c381 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 183225), 1, none⟩] 5 183202 c382 LibAOmega6Q7X443C72.c385 (by decide) ok382 LibAOmega6Q7X443C72.ok385

def c388 : RCert := RCert.splitP 5 186894 LibAOmega6Q7X443C73.c389 LibAOmega6Q7X443C74.c390
theorem ok388 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨183246, (some 190542), 1, none⟩] c388 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨183246, (some 190542), 1, none⟩] 5 186894 LibAOmega6Q7X443C73.c389 LibAOmega6Q7X443C74.c390 (by decide) LibAOmega6Q7X443C73.ok389 LibAOmega6Q7X443C74.ok390

def c386 : RCert := RCert.splitP 5 183245 LibAOmega6Q7X443C72.c387 c388
theorem ok386 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨183226, (some 190542), 1, none⟩] c386 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨183226, (some 190542), 1, none⟩] 5 183245 LibAOmega6Q7X443C72.c387 c388 (by decide) LibAOmega6Q7X443C72.ok387 ok388

def c380 : RCert := RCert.splitP 5 183225 c381 c386
theorem ok380 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 190542), 1, none⟩] c380 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 190542), 1, none⟩] 5 183225 c381 c386 (by decide) ok381 ok386

def c379 : RCert := RCert.splitP 5 190542 c380 LibAOmega6Q7X443C74.c391
theorem ok379 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 190560), 1, none⟩] c379 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 190560), 1, none⟩] 5 190542 c380 LibAOmega6Q7X443C74.c391 (by decide) ok380 LibAOmega6Q7X443C74.ok391

def c397 : RCert := RCert.splitP 5 192387 LibAOmega6Q7X443C75.c398 LibAOmega6Q7X443C76.c399
theorem ok397 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 194202), 1, none⟩] c397 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 194202), 1, none⟩] 5 192387 LibAOmega6Q7X443C75.c398 LibAOmega6Q7X443C76.c399 (by decide) LibAOmega6Q7X443C75.ok398 LibAOmega6Q7X443C76.ok399

def c396 : RCert := RCert.splitP 5 194202 c397 LibAOmega6Q7X443C76.c400
theorem ok396 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 194232), 1, none⟩] c396 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 194232), 1, none⟩] 5 194202 c397 LibAOmega6Q7X443C76.c400 (by decide) ok397 LibAOmega6Q7X443C76.ok400

def c395 : RCert := RCert.splitP 5 194232 c396 LibAOmega6Q7X443C77.c401
theorem ok395 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 197892), 1, none⟩] c395 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 197892), 1, none⟩] 5 194232 c396 LibAOmega6Q7X443C77.c401 (by decide) ok396 LibAOmega6Q7X443C77.ok401

def c394 : RCert := RCert.splitP 5 197892 c395 LibAOmega6Q7X443C77.c402
theorem ok394 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 205212), 1, none⟩] c394 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190572, (some 205212), 1, none⟩] 5 197892 c395 LibAOmega6Q7X443C77.c402 (by decide) ok395 LibAOmega6Q7X443C77.ok402

def c392 : RCert := RCert.splitP 5 190571 LibAOmega6Q7X443C74.c393 c394
theorem ok392 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190561, (some 205212), 1, none⟩] c392 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨190561, (some 205212), 1, none⟩] 5 190571 LibAOmega6Q7X443C74.c393 c394 (by decide) LibAOmega6Q7X443C74.ok393 ok394

def c378 : RCert := RCert.splitP 5 190560 c379 c392
theorem ok378 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 205212), 1, none⟩] c378 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 205212), 1, none⟩] 5 190560 c379 c392 (by decide) ok379 ok392

def c377 : RCert := RCert.splitP 5 205212 c378 LibAOmega6Q7X443C77.c403
theorem ok377 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 205218), 1, none⟩] c377 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 205218), 1, none⟩] 5 205212 c378 LibAOmega6Q7X443C77.c403 (by decide) ok378 LibAOmega6Q7X443C77.ok403

def c376 : RCert := RCert.splitP 5 205218 c377 LibAOmega6Q7X443C77.c404
theorem ok376 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 234528), 1, none⟩] c376 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175908, (some 234528), 1, none⟩] 5 205218 c377 LibAOmega6Q7X443C77.c404 (by decide) ok377 LibAOmega6Q7X443C77.ok404

def c374 : RCert := RCert.splitP 5 175907 LibAOmega6Q7X443C70.c375 c376
theorem ok374 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175899, (some 234528), 1, none⟩] c374 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨175899, (some 234528), 1, none⟩] 5 175907 LibAOmega6Q7X443C70.c375 c376 (by decide) LibAOmega6Q7X443C70.ok375 ok376

def c312 : RCert := RCert.splitP 5 175898 c313 c374
theorem ok312 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 234528), 1, none⟩] c312 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 234528), 1, none⟩] 5 175898 c313 c374 (by decide) ok313 ok374

def c311 : RCert := RCert.splitP 5 234528 c312 LibAOmega6Q7X443C77.c405
theorem ok311 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 234537), 1, none⟩] c311 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, (some 234537), 1, none⟩] 5 234528 c312 LibAOmega6Q7X443C77.c405 (by decide) ok312 LibAOmega6Q7X443C77.ok405

def c310 : RCert := RCert.splitP 5 234537 c311 LibAOmega6Q7X443C77.c406
theorem ok310 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, none, 1, none⟩] c310 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117268, none, 1, none⟩] 5 234537 c311 LibAOmega6Q7X443C77.c406 (by decide) ok311 LibAOmega6Q7X443C77.ok406

def c308 : RCert := RCert.splitP 5 117267 LibAOmega6Q7X443C54.c309 c310
theorem ok308 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117262, none, 1, none⟩] c308 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨117262, none, 1, none⟩] 5 117267 LibAOmega6Q7X443C54.c309 c310 (by decide) LibAOmega6Q7X443C54.ok309 ok310

def c266 : RCert := RCert.splitP 5 117261 c267 c308
theorem ok266 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, none, 1, none⟩] c266 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58630, none, 1, none⟩] 5 117261 c267 c308 (by decide) ok267 ok308

def c264 : RCert := RCert.splitP 5 58629 LibAOmega6Q7X443C43.c265 c266
theorem ok264 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58622, none, 1, none⟩] c264 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨58622, none, 1, none⟩] 5 58629 LibAOmega6Q7X443C43.c265 c266 (by decide) LibAOmega6Q7X443C43.ok265 ok266

def c252 : RCert := RCert.splitP 5 58621 c253 c264
theorem ok252 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, none, 1, none⟩] c252 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29310, none, 1, none⟩] 5 58621 c253 c264 (by decide) ok253 ok264

def c250 : RCert := RCert.splitP 5 29309 LibAOmega6Q7X443C39.c251 c252
theorem ok250 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29306, none, 1, none⟩] c250 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨29306, none, 1, none⟩] 5 29309 LibAOmega6Q7X443C39.c251 c252 (by decide) LibAOmega6Q7X443C39.ok251 ok252

def c244 : RCert := RCert.splitP 5 29305 c245 c250
theorem ok244 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14652, none, 1, none⟩] c244 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14652, none, 1, none⟩] 5 29305 c245 c250 (by decide) ok245 ok250

def c242 : RCert := RCert.splitP 5 14651 LibAOmega6Q7X443C38.c243 c244
theorem ok242 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14642, none, 1, none⟩] c242 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨14642, none, 1, none⟩] 5 14651 LibAOmega6Q7X443C38.c243 c244 (by decide) LibAOmega6Q7X443C38.ok243 ok244

def c240 : RCert := RCert.splitP 5 14641 LibAOmega6Q7X443C38.c241 c242
theorem ok240 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨7320, none, 1, none⟩] c240 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨7320, none, 1, none⟩] 5 14641 LibAOmega6Q7X443C38.c241 c242 (by decide) LibAOmega6Q7X443C38.ok241 ok242

def c238 : RCert := RCert.splitP 5 7319 LibAOmega6Q7X443C38.c239 c240
theorem ok238 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨7318, none, 1, none⟩] c238 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨7318, none, 1, none⟩] 5 7319 LibAOmega6Q7X443C38.c239 c240 (by decide) LibAOmega6Q7X443C38.ok239 ok240

def c236 : RCert := RCert.splitP 5 7317 LibAOmega6Q7X443C38.c237 c238
theorem ok236 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨3658, none, 1, none⟩] c236 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨3658, none, 1, none⟩] 5 7317 LibAOmega6Q7X443C38.c237 c238 (by decide) LibAOmega6Q7X443C38.ok237 ok238

def c234 : RCert := RCert.splitP 5 3657 LibAOmega6Q7X443C38.c235 c236
theorem ok234 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨3646, none, 1, none⟩] c234 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨3646, none, 1, none⟩] 5 3657 LibAOmega6Q7X443C38.c235 c236 (by decide) LibAOmega6Q7X443C38.ok235 ok236

def c232 : RCert := RCert.splitP 5 3645 LibAOmega6Q7X443C38.c233 c234
theorem ok232 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨1822, none, 1, none⟩] c232 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨1822, none, 1, none⟩] 5 3645 LibAOmega6Q7X443C38.c233 c234 (by decide) LibAOmega6Q7X443C38.ok233 ok234

def c230 : RCert := RCert.splitP 5 1821 LibAOmega6Q7X443C38.c231 c232
theorem ok230 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨1814, none, 1, none⟩] c230 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨1814, none, 1, none⟩] 5 1821 LibAOmega6Q7X443C38.c231 c232 (by decide) LibAOmega6Q7X443C38.ok231 ok232

def c228 : RCert := RCert.splitP 5 1813 LibAOmega6Q7X443C38.c229 c230
theorem ok228 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨906, none, 1, none⟩] c228 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨906, none, 1, none⟩] 5 1813 LibAOmega6Q7X443C38.c229 c230 (by decide) LibAOmega6Q7X443C38.ok229 ok230

def c226 : RCert := RCert.splitP 5 905 LibAOmega6Q7X443C38.c227 c228
theorem ok226 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨898, none, 1, none⟩] c226 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨898, none, 1, none⟩] 5 905 LibAOmega6Q7X443C38.c227 c228 (by decide) LibAOmega6Q7X443C38.ok227 ok228

def c224 : RCert := RCert.splitP 5 897 LibAOmega6Q7X443C38.c225 c226
theorem ok224 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨448, none, 1, none⟩] c224 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 8, none⟩, ⟨448, none, 1, none⟩] 5 897 LibAOmega6Q7X443C38.c225 c226 (by decide) LibAOmega6Q7X443C38.ok225 ok226

def c222 : RCert := RCert.splitE 4 7 LibAOmega6Q7X443C38.c223 c224
theorem ok222 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 7, none⟩, ⟨448, none, 1, none⟩] c222 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 7, none⟩, ⟨448, none, 1, none⟩] 4 7 LibAOmega6Q7X443C38.c223 c224 (by decide) LibAOmega6Q7X443C38.ok223 ok224

def c42 : RCert := RCert.splitE 4 6 c43 c222
theorem ok42 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] c42 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 8, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 4 6 c43 c222 (by decide) ok43 ok222

def c40 : RCert := RCert.splitE 1 7 LibAOmega6Q7X443C00.c41 c42
theorem ok40 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] c40 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 7, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 1 7 LibAOmega6Q7X443C00.c41 c42 (by decide) LibAOmega6Q7X443C00.ok41 ok42

def c38 : RCert := RCert.splitE 1 6 LibAOmega6Q7X443C00.c39 c40
theorem ok38 : checkR [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] c38 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 1 6 LibAOmega6Q7X443C00.c39 c40 (by decide) LibAOmega6Q7X443C00.ok39 ok40

def c36 : RCert := RCert.splitE 0 7 LibAOmega6Q7X443C00.c37 c38
theorem ok36 : checkR [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] c36 = true :=
  @splitE_ok [⟨2, (some 2), 7, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 0 7 LibAOmega6Q7X443C00.c37 c38 (by decide) LibAOmega6Q7X443C00.ok37 ok38

def c34 : RCert := RCert.splitE 0 6 LibAOmega6Q7X443C00.c35 c36
theorem ok34 : checkR [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] c34 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 6, none⟩, ⟨448, none, 1, none⟩] 0 6 LibAOmega6Q7X443C00.c35 c36 (by decide) LibAOmega6Q7X443C00.ok35 ok36

def c32 : RCert := RCert.splitE 4 5 LibAOmega6Q7X443C00.c33 c34
theorem ok32 : checkR [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 5, none⟩, ⟨448, none, 1, none⟩] c32 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 5, none⟩, ⟨448, none, 1, none⟩] 4 5 LibAOmega6Q7X443C00.c33 c34 (by decide) LibAOmega6Q7X443C00.ok33 ok34

def c30 : RCert := RCert.splitE 4 4 LibAOmega6Q7X443C00.c31 c32
theorem ok30 : checkR [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] c30 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 6, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 4 4 LibAOmega6Q7X443C00.c31 c32 (by decide) LibAOmega6Q7X443C00.ok31 ok32

def c28 : RCert := RCert.splitE 1 5 LibAOmega6Q7X443C00.c29 c30
theorem ok28 : checkR [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] c28 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 5, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 1 5 LibAOmega6Q7X443C00.c29 c30 (by decide) LibAOmega6Q7X443C00.ok29 ok30

def c26 : RCert := RCert.splitE 1 4 LibAOmega6Q7X443C00.c27 c28
theorem ok26 : checkR [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] c26 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 1 4 LibAOmega6Q7X443C00.c27 c28 (by decide) LibAOmega6Q7X443C00.ok27 ok28

def c24 : RCert := RCert.splitE 0 5 LibAOmega6Q7X443C00.c25 c26
theorem ok24 : checkR [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] c24 = true :=
  @splitE_ok [⟨2, (some 2), 5, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 0 5 LibAOmega6Q7X443C00.c25 c26 (by decide) LibAOmega6Q7X443C00.ok25 ok26

def c22 : RCert := RCert.splitE 0 4 LibAOmega6Q7X443C00.c23 c24
theorem ok22 : checkR [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] c22 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 4, none⟩, ⟨448, none, 1, none⟩] 0 4 LibAOmega6Q7X443C00.c23 c24 (by decide) LibAOmega6Q7X443C00.ok23 ok24

def c20 : RCert := RCert.splitE 4 3 LibAOmega6Q7X443C00.c21 c22
theorem ok20 : checkR [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 3, none⟩, ⟨448, none, 1, none⟩] c20 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 3, none⟩, ⟨448, none, 1, none⟩] 4 3 LibAOmega6Q7X443C00.c21 c22 (by decide) LibAOmega6Q7X443C00.ok21 ok22

def c18 : RCert := RCert.splitE 4 2 LibAOmega6Q7X443C00.c19 c20
theorem ok18 : checkR [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c18 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 4, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 4 2 LibAOmega6Q7X443C00.c19 c20 (by decide) LibAOmega6Q7X443C00.ok19 ok20

def c16 : RCert := RCert.splitE 1 3 LibAOmega6Q7X443C00.c17 c18
theorem ok16 : checkR [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c16 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 3, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 1 3 LibAOmega6Q7X443C00.c17 c18 (by decide) LibAOmega6Q7X443C00.ok17 ok18

def c14 : RCert := RCert.splitE 1 2 LibAOmega6Q7X443C00.c15 c16
theorem ok14 : checkR [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c14 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 1 2 LibAOmega6Q7X443C00.c15 c16 (by decide) LibAOmega6Q7X443C00.ok15 ok16

def c12 : RCert := RCert.splitE 0 3 LibAOmega6Q7X443C00.c13 c14
theorem ok12 : checkR [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c12 = true :=
  @splitE_ok [⟨2, (some 2), 3, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 0 3 LibAOmega6Q7X443C00.c13 c14 (by decide) LibAOmega6Q7X443C00.ok13 ok14

def c10 : RCert := RCert.splitE 0 2 LibAOmega6Q7X443C00.c11 c12
theorem ok10 : checkR [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c10 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, (some 1)⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 0 2 LibAOmega6Q7X443C00.c11 c12 (by decide) LibAOmega6Q7X443C00.ok11 ok12

def c9 : RCert := RCert.splitE 3 1 c10 LibAOmega6Q7X443C77.c407
theorem ok9 : checkR [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c9 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, (some 1)⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 3 1 c10 LibAOmega6Q7X443C77.c407 (by decide) ok10 LibAOmega6Q7X443C77.ok407

def c8 : RCert := RCert.splitE 2 1 c9 LibAOmega6Q7X443C77.c408
theorem ok8 : checkR [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] c8 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 2, none⟩, ⟨448, none, 1, none⟩] 2 1 c9 LibAOmega6Q7X443C77.c408 (by decide) ok9 LibAOmega6Q7X443C77.ok408

def c6 : RCert := RCert.splitE 4 1 LibAOmega6Q7X443C00.c7 c8
theorem ok6 : checkR [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] c6 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 2, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 4 1 LibAOmega6Q7X443C00.c7 c8 (by decide) LibAOmega6Q7X443C00.ok7 ok8

def c4 : RCert := RCert.splitE 1 1 LibAOmega6Q7X443C00.c5 c6
theorem ok4 : checkR [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] c4 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 1 1 LibAOmega6Q7X443C00.c5 c6 (by decide) LibAOmega6Q7X443C00.ok5 ok6

def c2 : RCert := RCert.splitE 0 1 LibAOmega6Q7X443C00.c3 c4
theorem ok2 : checkR [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] c2 = true :=
  @splitE_ok [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨448, none, 1, none⟩] 0 1 LibAOmega6Q7X443C00.c3 c4 (by decide) LibAOmega6Q7X443C00.ok3 ok4

def c0 : RCert := RCert.splitP 5 447 LibAOmega6Q7X443C00.c1 c2
theorem ok0 : checkR [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩] c0 = true :=
  @splitP_ok [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩] 5 447 LibAOmega6Q7X443C00.c1 c2 (by decide) LibAOmega6Q7X443C00.ok1 ok2

/-- The whole certificate on the open box. -/
theorem cert_ok : checkR [⟨2, (some 2), 1, none⟩, ⟨6, (some 6), 1, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, (some 16), 1, none⟩, ⟨442, (some 442), 1, none⟩, ⟨443, none, 1, none⟩] c0 = true := ok0

end LibAOmega6Q7X443Box

#print axioms LibAOmega6Q7X443Box.cert_ok

#print axioms LibAOmega6Q7X443Box.ok65
#print axioms LibAOmega6Q7X443Box.ok64
#print axioms LibAOmega6Q7X443Box.ok75
#print axioms LibAOmega6Q7X443Box.ok74
#print axioms LibAOmega6Q7X443Box.ok79
#print axioms LibAOmega6Q7X443Box.ok73
#print axioms LibAOmega6Q7X443Box.ok72
#print axioms LibAOmega6Q7X443Box.ok91
#print axioms LibAOmega6Q7X443Box.ok90
#print axioms LibAOmega6Q7X443Box.ok97
#print axioms LibAOmega6Q7X443Box.ok95
#print axioms LibAOmega6Q7X443Box.ok89
#print axioms LibAOmega6Q7X443Box.ok88
#print axioms LibAOmega6Q7X443Box.ok109
#print axioms LibAOmega6Q7X443Box.ok107
#print axioms LibAOmega6Q7X443Box.ok105
#print axioms LibAOmega6Q7X443Box.ok104
#print axioms LibAOmega6Q7X443Box.ok117
#print axioms LibAOmega6Q7X443Box.ok116
#print axioms LibAOmega6Q7X443Box.ok123
#print axioms LibAOmega6Q7X443Box.ok121
#print axioms LibAOmega6Q7X443Box.ok115
#print axioms LibAOmega6Q7X443Box.ok113
#print axioms LibAOmega6Q7X443Box.ok103
#print axioms LibAOmega6Q7X443Box.ok101
#print axioms LibAOmega6Q7X443Box.ok87
#print axioms LibAOmega6Q7X443Box.ok86
#print axioms LibAOmega6Q7X443Box.ok139
#print axioms LibAOmega6Q7X443Box.ok138
#print axioms LibAOmega6Q7X443Box.ok145
#print axioms LibAOmega6Q7X443Box.ok143
#print axioms LibAOmega6Q7X443Box.ok137
#print axioms LibAOmega6Q7X443Box.ok136
#print axioms LibAOmega6Q7X443Box.ok153
#print axioms LibAOmega6Q7X443Box.ok152
#print axioms LibAOmega6Q7X443Box.ok159
#print axioms LibAOmega6Q7X443Box.ok157
#print axioms LibAOmega6Q7X443Box.ok151
#print axioms LibAOmega6Q7X443Box.ok149
#print axioms LibAOmega6Q7X443Box.ok135
#print axioms LibAOmega6Q7X443Box.ok134
#print axioms LibAOmega6Q7X443Box.ok169
#print axioms LibAOmega6Q7X443Box.ok168
#print axioms LibAOmega6Q7X443Box.ok175
#print axioms LibAOmega6Q7X443Box.ok173
#print axioms LibAOmega6Q7X443Box.ok167
#print axioms LibAOmega6Q7X443Box.ok166
#print axioms LibAOmega6Q7X443Box.ok183
#print axioms LibAOmega6Q7X443Box.ok182
#print axioms LibAOmega6Q7X443Box.ok189
#print axioms LibAOmega6Q7X443Box.ok187
#print axioms LibAOmega6Q7X443Box.ok181
#print axioms LibAOmega6Q7X443Box.ok179
#print axioms LibAOmega6Q7X443Box.ok165
#print axioms LibAOmega6Q7X443Box.ok163
#print axioms LibAOmega6Q7X443Box.ok133
#print axioms LibAOmega6Q7X443Box.ok132
#print axioms LibAOmega6Q7X443Box.ok201
#print axioms LibAOmega6Q7X443Box.ok200
#print axioms LibAOmega6Q7X443Box.ok207
#print axioms LibAOmega6Q7X443Box.ok205
#print axioms LibAOmega6Q7X443Box.ok199
#print axioms LibAOmega6Q7X443Box.ok198
#print axioms LibAOmega6Q7X443Box.ok214
#print axioms LibAOmega6Q7X443Box.ok213
#print axioms LibAOmega6Q7X443Box.ok211
#print axioms LibAOmega6Q7X443Box.ok197
#print axioms LibAOmega6Q7X443Box.ok196
#print axioms LibAOmega6Q7X443Box.ok195
#print axioms LibAOmega6Q7X443Box.ok193
#print axioms LibAOmega6Q7X443Box.ok131
#print axioms LibAOmega6Q7X443Box.ok130
#print axioms LibAOmega6Q7X443Box.ok129
#print axioms LibAOmega6Q7X443Box.ok127
#print axioms LibAOmega6Q7X443Box.ok85
#print axioms LibAOmega6Q7X443Box.ok83
#print axioms LibAOmega6Q7X443Box.ok71
#print axioms LibAOmega6Q7X443Box.ok69
#print axioms LibAOmega6Q7X443Box.ok63
#print axioms LibAOmega6Q7X443Box.ok61
#print axioms LibAOmega6Q7X443Box.ok59
#print axioms LibAOmega6Q7X443Box.ok57
#print axioms LibAOmega6Q7X443Box.ok55
#print axioms LibAOmega6Q7X443Box.ok53
#print axioms LibAOmega6Q7X443Box.ok51
#print axioms LibAOmega6Q7X443Box.ok49
#print axioms LibAOmega6Q7X443Box.ok47
#print axioms LibAOmega6Q7X443Box.ok45
#print axioms LibAOmega6Q7X443Box.ok43
#print axioms LibAOmega6Q7X443Box.ok246
#print axioms LibAOmega6Q7X443Box.ok245
#print axioms LibAOmega6Q7X443Box.ok256
#print axioms LibAOmega6Q7X443Box.ok255
#print axioms LibAOmega6Q7X443Box.ok260
#print axioms LibAOmega6Q7X443Box.ok254
#print axioms LibAOmega6Q7X443Box.ok253
#print axioms LibAOmega6Q7X443Box.ok272
#print axioms LibAOmega6Q7X443Box.ok271
#print axioms LibAOmega6Q7X443Box.ok278
#print axioms LibAOmega6Q7X443Box.ok276
#print axioms LibAOmega6Q7X443Box.ok270
#print axioms LibAOmega6Q7X443Box.ok269
#print axioms LibAOmega6Q7X443Box.ok290
#print axioms LibAOmega6Q7X443Box.ok288
#print axioms LibAOmega6Q7X443Box.ok286
#print axioms LibAOmega6Q7X443Box.ok285
#print axioms LibAOmega6Q7X443Box.ok298
#print axioms LibAOmega6Q7X443Box.ok297
#print axioms LibAOmega6Q7X443Box.ok304
#print axioms LibAOmega6Q7X443Box.ok302
#print axioms LibAOmega6Q7X443Box.ok296
#print axioms LibAOmega6Q7X443Box.ok294
#print axioms LibAOmega6Q7X443Box.ok284
#print axioms LibAOmega6Q7X443Box.ok282
#print axioms LibAOmega6Q7X443Box.ok268
#print axioms LibAOmega6Q7X443Box.ok267
#print axioms LibAOmega6Q7X443Box.ok320
#print axioms LibAOmega6Q7X443Box.ok319
#print axioms LibAOmega6Q7X443Box.ok326
#print axioms LibAOmega6Q7X443Box.ok324
#print axioms LibAOmega6Q7X443Box.ok318
#print axioms LibAOmega6Q7X443Box.ok317
#print axioms LibAOmega6Q7X443Box.ok334
#print axioms LibAOmega6Q7X443Box.ok333
#print axioms LibAOmega6Q7X443Box.ok340
#print axioms LibAOmega6Q7X443Box.ok338
#print axioms LibAOmega6Q7X443Box.ok332
#print axioms LibAOmega6Q7X443Box.ok330
#print axioms LibAOmega6Q7X443Box.ok316
#print axioms LibAOmega6Q7X443Box.ok315
#print axioms LibAOmega6Q7X443Box.ok350
#print axioms LibAOmega6Q7X443Box.ok349
#print axioms LibAOmega6Q7X443Box.ok356
#print axioms LibAOmega6Q7X443Box.ok354
#print axioms LibAOmega6Q7X443Box.ok348
#print axioms LibAOmega6Q7X443Box.ok347
#print axioms LibAOmega6Q7X443Box.ok364
#print axioms LibAOmega6Q7X443Box.ok363
#print axioms LibAOmega6Q7X443Box.ok370
#print axioms LibAOmega6Q7X443Box.ok368
#print axioms LibAOmega6Q7X443Box.ok362
#print axioms LibAOmega6Q7X443Box.ok360
#print axioms LibAOmega6Q7X443Box.ok346
#print axioms LibAOmega6Q7X443Box.ok344
#print axioms LibAOmega6Q7X443Box.ok314
#print axioms LibAOmega6Q7X443Box.ok313
#print axioms LibAOmega6Q7X443Box.ok382
#print axioms LibAOmega6Q7X443Box.ok381
#print axioms LibAOmega6Q7X443Box.ok388
#print axioms LibAOmega6Q7X443Box.ok386
#print axioms LibAOmega6Q7X443Box.ok380
#print axioms LibAOmega6Q7X443Box.ok379
#print axioms LibAOmega6Q7X443Box.ok397
#print axioms LibAOmega6Q7X443Box.ok396
#print axioms LibAOmega6Q7X443Box.ok395
#print axioms LibAOmega6Q7X443Box.ok394
#print axioms LibAOmega6Q7X443Box.ok392
#print axioms LibAOmega6Q7X443Box.ok378
#print axioms LibAOmega6Q7X443Box.ok377
#print axioms LibAOmega6Q7X443Box.ok376
#print axioms LibAOmega6Q7X443Box.ok374
#print axioms LibAOmega6Q7X443Box.ok312
#print axioms LibAOmega6Q7X443Box.ok311
#print axioms LibAOmega6Q7X443Box.ok310
#print axioms LibAOmega6Q7X443Box.ok308
#print axioms LibAOmega6Q7X443Box.ok266
#print axioms LibAOmega6Q7X443Box.ok264
#print axioms LibAOmega6Q7X443Box.ok252
#print axioms LibAOmega6Q7X443Box.ok250
#print axioms LibAOmega6Q7X443Box.ok244
#print axioms LibAOmega6Q7X443Box.ok242
#print axioms LibAOmega6Q7X443Box.ok240
#print axioms LibAOmega6Q7X443Box.ok238
#print axioms LibAOmega6Q7X443Box.ok236
#print axioms LibAOmega6Q7X443Box.ok234
#print axioms LibAOmega6Q7X443Box.ok232
#print axioms LibAOmega6Q7X443Box.ok230
#print axioms LibAOmega6Q7X443Box.ok228
#print axioms LibAOmega6Q7X443Box.ok226
#print axioms LibAOmega6Q7X443Box.ok224
#print axioms LibAOmega6Q7X443Box.ok222
#print axioms LibAOmega6Q7X443Box.ok42
#print axioms LibAOmega6Q7X443Box.ok40
#print axioms LibAOmega6Q7X443Box.ok38
#print axioms LibAOmega6Q7X443Box.ok36
#print axioms LibAOmega6Q7X443Box.ok34
#print axioms LibAOmega6Q7X443Box.ok32
#print axioms LibAOmega6Q7X443Box.ok30
#print axioms LibAOmega6Q7X443Box.ok28
#print axioms LibAOmega6Q7X443Box.ok26
#print axioms LibAOmega6Q7X443Box.ok24
#print axioms LibAOmega6Q7X443Box.ok22
#print axioms LibAOmega6Q7X443Box.ok20
#print axioms LibAOmega6Q7X443Box.ok18
#print axioms LibAOmega6Q7X443Box.ok16
#print axioms LibAOmega6Q7X443Box.ok14
#print axioms LibAOmega6Q7X443Box.ok12
#print axioms LibAOmega6Q7X443Box.ok10
#print axioms LibAOmega6Q7X443Box.ok9
#print axioms LibAOmega6Q7X443Box.ok8
#print axioms LibAOmega6Q7X443Box.ok6
#print axioms LibAOmega6Q7X443Box.ok4
#print axioms LibAOmega6Q7X443Box.ok2
#print axioms LibAOmega6Q7X443Box.ok0
