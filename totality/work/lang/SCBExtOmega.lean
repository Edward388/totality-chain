/-
  lang/SCBExtOmega — SC_MAP step S4b/S4g on the exterior model (the Lefschetz class as a cup product). With the Koszul
  product of lang/SCBExtMul, ω_i = x_i ∧ y_i is the basis vector with digit 3 in place i and 0 elsewhere (omI), and for a
  valid basis vector e_s (digits < 4, length g):
      e_0 · e_s = e_s  (zeros_mul, zeros_mulL),
      ω_i · e_s = [s_i = 0] e_(s with s_i := 3)  with sign +1                              (om_mul, om_mulL)
  (ω_i is even, so no Koszul sign appears). Summed over i this is L = ω ∧ − of lang/SCBExtSl2 on basis vectors.
    zeros, omI, Val, zf, nthD, upd3, mul_zero_l, D_zeros, D_omI, par_dbl, zeros_mul, zeros_mulL, om_mul, om_mulL
  Lean 4 core plus lang/SCBExtMul; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtMul

namespace SCBExtOmega

open DetChain LibRing SCBExtMul

def zeros : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- ω_i on g factors. -/
def omI : Nat → Nat → List Nat
  | 0, _ => []
  | g + 1, 0 => 3 :: zeros g
  | g + 1, i + 1 => 0 :: omI g i

/-- a valid basis vector of length g. -/
def Val : Nat → List Nat → Prop
  | 0, [] => True
  | 0, _ :: _ => False
  | _ + 1, [] => False
  | g + 1, d :: s => d < 4 ∧ Val g s

def nthD : List Nat → Nat → Nat
  | [], _ => 0
  | d :: _, 0 => d
  | _ :: s, i + 1 => nthD s i

/-- set digit i to 3. -/
def upd3 : List Nat → Nat → List Nat
  | [], _ => []
  | _ :: s, 0 => 3 :: s
  | d :: s, i + 1 => d :: upd3 s i

theorem mul_zero_l : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => mul_zero_l n

theorem D_zeros : ∀ n, D (zeros n) = 0
  | 0 => rfl
  | n + 1 => by
    show 0 + D (zeros n) = 0
    rw [D_zeros n]

theorem D_omI : ∀ g i, i < g → D (omI g i) = 2
  | 0, i, h => (Nat.not_lt_zero i h).elim
  | g + 1, 0, _ => by
    show 2 + D (zeros g) = 2
    rw [D_zeros g]
  | g + 1, i + 1, h => by
    show 0 + D (omI g i) = 2
    rw [D_omI g i (Nat.lt_of_succ_lt_succ h)]

theorem pr_zero : ∀ b, b < 4 → pr 0 b = b
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | b + 4, h => (Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))).elim

theorem zeros_mulL : ∀ g s, Val g s → bmL (zeros g) s = s
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | g + 1, b :: s, h => by
    show pr 0 b :: bmL (zeros g) s = b :: s
    rw [pr_zero b h.1, zeros_mulL g s h.2]

theorem om_mulL : ∀ g i s, Val g s → i < g → nthD s i = 0 → bmL (omI g i) s = upd3 s i
  | 0, i, _, _, hi, _ => (Nat.not_lt_zero i hi).elim
  | _ + 1, _, [], h, _, _ => h.elim
  | g + 1, 0, b :: s, h, _, hz => by
    show pr 3 b :: bmL (zeros g) s = 3 :: s
    have hb : b = 0 := hz
    rw [hb]
    exact congrArg (List.cons 3) (zeros_mulL g s h.2)
  | g + 1, i + 1, b :: s, h, hi, hz => by
    show pr 0 b :: bmL (omI g i) s = b :: upd3 s i
    rw [pr_zero b h.1, om_mulL g i s h.2 (Nat.lt_of_succ_lt_succ hi) hz]

section
variable {R : Type} (K : CRing R)

/-- [d = 0]. -/
def zf : Nat → R
  | 0 => K.one
  | _ + 1 => K.zero

theorem par_dbl : ∀ n, par K (2 * n) = K.one
  | 0 => rfl
  | n + 1 => by
    show K.neg (K.neg (par K (2 * n))) = K.one
    rw [par_dbl n]
    lib_ring

theorem pm_zero (b : Nat) (hb : b < 4) : pm K 0 b = K.one :=
  match b, hb with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | b + 4, h => (Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))).elim

theorem pm_three (b : Nat) (hb : b < 4) : pm K 3 b = zf K b :=
  match b, hb with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | b + 4, h => (Nat.not_succ_le_zero b (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ
      (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h))))).elim

/-- **e_0 · e_s = e_s.** -/
theorem zeros_mul : ∀ g s, Val g s → bmS K (zeros g) s = K.one
  | 0, [], _ => rfl
  | 0, _ :: _, h => h.elim
  | _ + 1, [], h => h.elim
  | g + 1, b :: s, h => by
    show K.mul (K.mul (pm K 0 b) (par K (D (zeros g) * dgd b))) (bmS K (zeros g) s) = K.one
    rw [pm_zero K b h.1, D_zeros g, mul_zero_l (dgd b), zeros_mul g s h.2]
    show K.mul (K.mul K.one K.one) K.one = K.one
    lib_ring

/-- **ω_i · e_s = [s_i = 0] e_(s with s_i := 3).** -/
theorem om_mul : ∀ g i s, Val g s → i < g → bmS K (omI g i) s = zf K (nthD s i)
  | 0, i, _, _, hi => (Nat.not_lt_zero i hi).elim
  | _ + 1, _, [], h, _ => h.elim
  | g + 1, 0, b :: s, h, _ => by
    show K.mul (K.mul (pm K 3 b) (par K (D (zeros g) * dgd b))) (bmS K (zeros g) s) = zf K b
    rw [pm_three K b h.1, D_zeros g, mul_zero_l (dgd b), zeros_mul K g s h.2]
    show K.mul (K.mul (zf K b) K.one) K.one = zf K b
    lib_ring
  | g + 1, i + 1, b :: s, h, hi => by
    show K.mul (K.mul (pm K 0 b) (par K (D (omI g i) * dgd b))) (bmS K (omI g i) s) = zf K (nthD s i)
    rw [pm_zero K b h.1, D_omI g i (Nat.lt_of_succ_lt_succ hi), par_dbl K (dgd b), om_mul g i s h.2 (Nat.lt_of_succ_lt_succ hi)]
    lib_ring

end

end SCBExtOmega

#print axioms SCBExtOmega.zeros
#print axioms SCBExtOmega.omI
#print axioms SCBExtOmega.Val
#print axioms SCBExtOmega.nthD
#print axioms SCBExtOmega.upd3
#print axioms SCBExtOmega.mul_zero_l
#print axioms SCBExtOmega.D_zeros
#print axioms SCBExtOmega.D_omI
#print axioms SCBExtOmega.pr_zero
#print axioms SCBExtOmega.zeros_mulL
#print axioms SCBExtOmega.om_mulL
#print axioms SCBExtOmega.zf
#print axioms SCBExtOmega.par_dbl
#print axioms SCBExtOmega.pm_zero
#print axioms SCBExtOmega.pm_three
#print axioms SCBExtOmega.zeros_mul
#print axioms SCBExtOmega.om_mul
