/-
  lib/AOmega6Q11Box.lean — T46 shared library: the certificate tree of AOmega6Q11 above the chunks (32 inner nodes, 27 chunks in 1 modules, 7349 nodes in all).
  Lean 4 core only, proofs by hand (kernel evaluation of the checker), no axioms.
-/
import lib.AOmega6Q11C00

namespace LibAOmega6Q11Box
open LibABoxRange LibABoxSplit

def c50 : RCert := RCert.splitE 2 2 LibAOmega6Q11C00.c51 LibAOmega6Q11C00.c52
theorem ok50 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 12), 2, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c50 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 12), 2, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 2 LibAOmega6Q11C00.c51 LibAOmega6Q11C00.c52 (by decide) LibAOmega6Q11C00.ok51 LibAOmega6Q11C00.ok52

def c48 : RCert := RCert.splitE 2 1 LibAOmega6Q11C00.c49 c50
theorem ok48 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c48 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 12), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 1 LibAOmega6Q11C00.c49 c50 (by decide) LibAOmega6Q11C00.ok49 ok50

def c47 : RCert := RCert.splitP 2 12 c48 LibAOmega6Q11C00.c53
theorem ok47 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 14), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c47 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 14), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 12 c48 LibAOmega6Q11C00.c53 (by decide) ok48 LibAOmega6Q11C00.ok53

def c46 : RCert := RCert.splitP 2 14 c47 LibAOmega6Q11C00.c54
theorem ok46 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 16), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c46 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 16), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 14 c47 LibAOmega6Q11C00.c54 (by decide) ok47 LibAOmega6Q11C00.ok54

def c45 : RCert := RCert.splitP 2 16 c46 LibAOmega6Q11C00.c55
theorem ok45 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 17), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c45 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 17), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 16 c46 LibAOmega6Q11C00.c55 (by decide) ok46 LibAOmega6Q11C00.ok55

def c44 : RCert := RCert.splitP 2 17 c45 LibAOmega6Q11C00.c56
theorem ok44 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 22), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c44 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 22), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 17 c45 LibAOmega6Q11C00.c56 (by decide) ok45 LibAOmega6Q11C00.ok56

def c43 : RCert := RCert.splitP 2 22 c44 LibAOmega6Q11C00.c57
theorem ok43 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 25), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c43 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, (some 25), 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 22 c44 LibAOmega6Q11C00.c57 (by decide) ok44 LibAOmega6Q11C00.ok57

def c42 : RCert := RCert.splitP 2 25 c43 LibAOmega6Q11C00.c58
theorem ok42 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c42 = true :=
  @splitP_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 8, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 2 25 c43 LibAOmega6Q11C00.c58 (by decide) ok43 LibAOmega6Q11C00.ok58

def c40 : RCert := RCert.splitE 1 7 LibAOmega6Q11C00.c41 c42
theorem ok40 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c40 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 7, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 7 LibAOmega6Q11C00.c41 c42 (by decide) LibAOmega6Q11C00.ok41 ok42

def c38 : RCert := RCert.splitE 1 6 LibAOmega6Q11C00.c39 c40
theorem ok38 : checkR [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c38 = true :=
  @splitE_ok [⟨2, (some 2), 8, none⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 6 LibAOmega6Q11C00.c39 c40 (by decide) LibAOmega6Q11C00.ok39 ok40

def c36 : RCert := RCert.splitE 0 7 LibAOmega6Q11C00.c37 c38
theorem ok36 : checkR [⟨2, (some 2), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c36 = true :=
  @splitE_ok [⟨2, (some 2), 7, none⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 7 LibAOmega6Q11C00.c37 c38 (by decide) LibAOmega6Q11C00.ok37 ok38

def c34 : RCert := RCert.splitE 0 6 LibAOmega6Q11C00.c35 c36
theorem ok34 : checkR [⟨2, (some 2), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c34 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨10, (some 10), 6, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 6 LibAOmega6Q11C00.c35 c36 (by decide) LibAOmega6Q11C00.ok35 ok36

def c32 : RCert := RCert.splitE 1 5 LibAOmega6Q11C00.c33 c34
theorem ok32 : checkR [⟨2, (some 2), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c32 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨10, (some 10), 5, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 5 LibAOmega6Q11C00.c33 c34 (by decide) LibAOmega6Q11C00.ok33 ok34

def c30 : RCert := RCert.splitE 1 4 LibAOmega6Q11C00.c31 c32
theorem ok30 : checkR [⟨2, (some 2), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c30 = true :=
  @splitE_ok [⟨2, (some 2), 6, none⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 4 LibAOmega6Q11C00.c31 c32 (by decide) LibAOmega6Q11C00.ok31 ok32

def c28 : RCert := RCert.splitE 0 5 LibAOmega6Q11C00.c29 c30
theorem ok28 : checkR [⟨2, (some 2), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c28 = true :=
  @splitE_ok [⟨2, (some 2), 5, none⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 5 LibAOmega6Q11C00.c29 c30 (by decide) LibAOmega6Q11C00.ok29 ok30

def c26 : RCert := RCert.splitE 0 4 LibAOmega6Q11C00.c27 c28
theorem ok26 : checkR [⟨2, (some 2), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c26 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨10, (some 10), 4, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 4 LibAOmega6Q11C00.c27 c28 (by decide) LibAOmega6Q11C00.ok27 ok28

def c24 : RCert := RCert.splitE 1 3 LibAOmega6Q11C00.c25 c26
theorem ok24 : checkR [⟨2, (some 2), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c24 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨10, (some 10), 3, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 3 LibAOmega6Q11C00.c25 c26 (by decide) LibAOmega6Q11C00.ok25 ok26

def c22 : RCert := RCert.splitE 1 2 LibAOmega6Q11C00.c23 c24
theorem ok22 : checkR [⟨2, (some 2), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c22 = true :=
  @splitE_ok [⟨2, (some 2), 4, none⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 2 LibAOmega6Q11C00.c23 c24 (by decide) LibAOmega6Q11C00.ok23 ok24

def c20 : RCert := RCert.splitE 0 3 LibAOmega6Q11C00.c21 c22
theorem ok20 : checkR [⟨2, (some 2), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c20 = true :=
  @splitE_ok [⟨2, (some 2), 3, none⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 3 LibAOmega6Q11C00.c21 c22 (by decide) LibAOmega6Q11C00.ok21 ok22

def c18 : RCert := RCert.splitE 0 2 LibAOmega6Q11C00.c19 c20
theorem ok18 : checkR [⟨2, (some 2), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c18 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨10, (some 10), 2, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 2 LibAOmega6Q11C00.c19 c20 (by decide) LibAOmega6Q11C00.ok19 ok20

def c16 : RCert := RCert.splitE 1 1 LibAOmega6Q11C00.c17 c18
theorem ok16 : checkR [⟨2, (some 2), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c16 = true :=
  @splitE_ok [⟨2, (some 2), 2, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 1 1 LibAOmega6Q11C00.c17 c18 (by decide) LibAOmega6Q11C00.ok17 ok18

def c14 : RCert := RCert.splitE 0 1 LibAOmega6Q11C00.c15 c16
theorem ok14 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] c14 = true :=
  @splitE_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨22, none, 1, none⟩] 0 1 LibAOmega6Q11C00.c15 c16 (by decide) LibAOmega6Q11C00.ok15 ok16

def c12 : RCert := RCert.splitP 5 21 LibAOmega6Q11C00.c13 c14
theorem ok12 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] c12 = true :=
  @splitP_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨19, none, 1, none⟩] 5 21 LibAOmega6Q11C00.c13 c14 (by decide) LibAOmega6Q11C00.ok13 ok14

def c11 : RCert := RCert.tight 4 c12
theorem ok11 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] c11 = true :=
  @tight_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨18, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 c12 (by decide) ok12

def c9 : RCert := RCert.splitP 4 17 LibAOmega6Q11C00.c10 c11
theorem ok9 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] c9 = true :=
  @splitP_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨18, none, 1, none⟩] 4 17 LibAOmega6Q11C00.c10 c11 (by decide) LibAOmega6Q11C00.ok10 ok11

def c8 : RCert := RCert.tight 4 c9
theorem ok8 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨15, none, 1, none⟩] c8 = true :=
  @tight_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨17, none, 1, none⟩, ⟨15, none, 1, none⟩] 4 c9 (by decide) ok9

def c7 : RCert := RCert.tight 3 c8
theorem ok7 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] c7 = true :=
  @tight_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨16, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 c8 (by decide) ok8

def c5 : RCert := RCert.splitP 3 15 LibAOmega6Q11C00.c6 c7
theorem ok5 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] c5 = true :=
  @splitP_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨15, none, 1, none⟩] 3 15 LibAOmega6Q11C00.c6 c7 (by decide) LibAOmega6Q11C00.ok6 ok7

def c4 : RCert := RCert.tight 4 c5
theorem ok4 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨14, none, 1, none⟩] c4 = true :=
  @tight_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩, ⟨14, none, 1, none⟩] 4 c5 (by decide) ok5

def c3 : RCert := RCert.tight 3 c4
theorem ok3 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] c3 = true :=
  @tight_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] 3 c4 (by decide) ok4

def c2 : RCert := RCert.tight 2 c3
theorem ok2 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] c2 = true :=
  @tight_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨12, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] 2 c3 (by decide) ok3

def c0 : RCert := RCert.splitP 2 11 LibAOmega6Q11C00.c1 c2
theorem ok0 : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] c0 = true :=
  @splitP_ok [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] 2 11 LibAOmega6Q11C00.c1 c2 (by decide) LibAOmega6Q11C00.ok1 ok2

/-- The whole certificate on the open box. -/
theorem cert_ok : checkR [⟨2, (some 2), 1, none⟩, ⟨10, (some 10), 1, none⟩, ⟨11, none, 1, none⟩, ⟨12, none, 1, none⟩, ⟨13, none, 1, none⟩, ⟨14, none, 1, none⟩] c0 = true := ok0

end LibAOmega6Q11Box

#print axioms LibAOmega6Q11Box.cert_ok

#print axioms LibAOmega6Q11Box.ok50
#print axioms LibAOmega6Q11Box.ok48
#print axioms LibAOmega6Q11Box.ok47
#print axioms LibAOmega6Q11Box.ok46
#print axioms LibAOmega6Q11Box.ok45
#print axioms LibAOmega6Q11Box.ok44
#print axioms LibAOmega6Q11Box.ok43
#print axioms LibAOmega6Q11Box.ok42
#print axioms LibAOmega6Q11Box.ok40
#print axioms LibAOmega6Q11Box.ok38
#print axioms LibAOmega6Q11Box.ok36
#print axioms LibAOmega6Q11Box.ok34
#print axioms LibAOmega6Q11Box.ok32
#print axioms LibAOmega6Q11Box.ok30
#print axioms LibAOmega6Q11Box.ok28
#print axioms LibAOmega6Q11Box.ok26
#print axioms LibAOmega6Q11Box.ok24
#print axioms LibAOmega6Q11Box.ok22
#print axioms LibAOmega6Q11Box.ok20
#print axioms LibAOmega6Q11Box.ok18
#print axioms LibAOmega6Q11Box.ok16
#print axioms LibAOmega6Q11Box.ok14
#print axioms LibAOmega6Q11Box.ok12
#print axioms LibAOmega6Q11Box.ok11
#print axioms LibAOmega6Q11Box.ok9
#print axioms LibAOmega6Q11Box.ok8
#print axioms LibAOmega6Q11Box.ok7
#print axioms LibAOmega6Q11Box.ok5
#print axioms LibAOmega6Q11Box.ok4
#print axioms LibAOmega6Q11Box.ok3
#print axioms LibAOmega6Q11Box.ok2
#print axioms LibAOmega6Q11Box.ok0
