/-
  lib/PolWTable.lean — T46 shared library: the exactness test of lib/PolWLen and lib/PolWNeg checked by evaluation
  for small p and n (path (d) of the open step L-WITTPOLY), giving unconditional instances:
    wAdd_p2_n3, wMul_p2_n3      p = 2: the coordinates 0 … 3 of the polynomial sum and product are wadd, wmul
    wAdd_p3_n2                  p = 3: the coordinates 0 … 2 of the polynomial sum are wadd
    wMul_p3_n2, wNeg_p3_n2      p = 3: the coordinates 0 … 2 of the polynomial product and negative
    wAdd_p5_n2                  p = 5: the coordinates 0 … 2 of the polynomial sum
  Each test is a closed Bool equation proved by rfl. Lean 4 core only, no axioms.
-/
import lib.PolWNeg

namespace LibPolWTable
open DetChain LibRing LibZp LibWittAny LibPolWDiv LibPolWRec LibPolWAdd LibPolWProd LibPolWLen LibPolWNeg

set_option maxRecDepth 100000

theorem a2_0 : divOK (Int.ofNat (2 ^ 1)) (numRest 2 (numAdd 2) 0) = true := rfl
theorem a2_1 : divOK (Int.ofNat (2 ^ 2)) (numRest 2 (numAdd 2) 1) = true := rfl
theorem a2_2 : divOK (Int.ofNat (2 ^ 3)) (numRest 2 (numAdd 2) 2) = true := rfl
theorem m2_0 : divOK (Int.ofNat (2 ^ 1)) (numRest 2 (numMul 2) 0) = true := rfl
theorem m2_1 : divOK (Int.ofNat (2 ^ 2)) (numRest 2 (numMul 2) 1) = true := rfl
theorem m2_2 : divOK (Int.ofNat (2 ^ 3)) (numRest 2 (numMul 2) 2) = true := rfl
theorem a3_0 : divOK (Int.ofNat (3 ^ 1)) (numRest 3 (numAdd 3) 0) = true := rfl
theorem a3_1 : divOK (Int.ofNat (3 ^ 2)) (numRest 3 (numAdd 3) 1) = true := rfl
theorem m3_0 : divOK (Int.ofNat (3 ^ 1)) (numRest 3 (numMul 3) 0) = true := rfl
theorem m3_1 : divOK (Int.ofNat (3 ^ 2)) (numRest 3 (numMul 3) 1) = true := rfl
theorem n3_0 : divOK (Int.ofNat (3 ^ 1)) (numRest 3 (numNeg 3) 0) = true := rfl
theorem n3_1 : divOK (Int.ofNat (3 ^ 2)) (numRest 3 (numNeg 3) 1) = true := rfl
theorem a5_0 : divOK (Int.ofNat (5 ^ 1)) (numRest 5 (numAdd 5) 0) = true := rfl
theorem a5_1 : divOK (Int.ofNat (5 ^ 2)) (numRest 5 (numAdd 5) 1) = true := rfl

/-- three cases j = 0, 1, 2 cover j < 3. -/
theorem lt3 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ j, j < 3 → P j
  | 0, _ => h0
  | 1, _ => h1
  | 2, _ => h2
  | j + 3, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h))) (Nat.not_lt_zero j)

theorem lt2 (P : Nat → Prop) (h0 : P 0) (h1 : P 1) : ∀ j, j < 2 → P j
  | 0, _ => h0
  | 1, _ => h1
  | j + 2, h => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)) (Nat.not_lt_zero j)

theorem wAdd_p2_n3 (hp : Prime1 (0 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) : wAddW L 2 a b 3 = wadd hp L a b 3 :=
  wAdd_eq2 hp L a b 3 (lt3 _ a2_0 a2_1 a2_2)

theorem wMul_p2_n3 (hp : Prime1 (0 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) : wMulW L 2 a b 3 = wmul hp L a b 3 :=
  wMul_eq2 hp L a b 3 (lt3 _ m2_0 m2_1 m2_2)

theorem wAdd_p3_n2 (hp : Prime1 (1 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) : wAddW L 3 a b 2 = wadd hp L a b 2 :=
  wAdd_eq2 hp L a b 2 (lt2 _ a3_0 a3_1)

theorem wMul_p3_n2 (hp : Prime1 (1 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) : wMulW L 3 a b 2 = wmul hp L a b 2 :=
  wMul_eq2 hp L a b 2 (lt2 _ m3_0 m3_1)

theorem wNeg_p3_n2 (hp : Prime1 (1 + 1)) {S : Type} (L : CRing S) (a : Nat → S) : wNegW L 3 a 2 = wneg hp L a 2 :=
  wNeg_eq2 hp L a 2 (lt2 _ n3_0 n3_1)

theorem wAdd_p5_n2 (hp : Prime1 (3 + 1)) {S : Type} (L : CRing S) (a b : Nat → S) : wAddW L 5 a b 2 = wadd hp L a b 2 :=
  wAdd_eq2 hp L a b 2 (lt2 _ a5_0 a5_1)

end LibPolWTable

#print axioms LibPolWTable.a2_0
#print axioms LibPolWTable.a2_1
#print axioms LibPolWTable.a2_2
#print axioms LibPolWTable.m2_0
#print axioms LibPolWTable.m2_1
#print axioms LibPolWTable.m2_2
#print axioms LibPolWTable.a3_0
#print axioms LibPolWTable.a3_1
#print axioms LibPolWTable.m3_0
#print axioms LibPolWTable.m3_1
#print axioms LibPolWTable.n3_0
#print axioms LibPolWTable.n3_1
#print axioms LibPolWTable.a5_0
#print axioms LibPolWTable.a5_1
#print axioms LibPolWTable.lt3
#print axioms LibPolWTable.lt2
#print axioms LibPolWTable.wAdd_p2_n3
#print axioms LibPolWTable.wMul_p2_n3
#print axioms LibPolWTable.wAdd_p3_n2
#print axioms LibPolWTable.wMul_p3_n2
#print axioms LibPolWTable.wNeg_p3_n2
#print axioms LibPolWTable.wAdd_p5_n2
