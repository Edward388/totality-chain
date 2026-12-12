/-
  lib/LDLInt.lean — T46 shared library: integer-scaled LDLᵀ certificates checked with core Int arithmetic (agent3
  T45C-g1). The rational checker lib/LDLCheck reduces fractions with a fuel gcd and hits the recursion limit beyond
  about 3 × 3 Hilbert-size entries; here the certificate is cleared of denominators: s·M = L D Lᵀ over Int with
  D_k ∈ ℕ, tested by `decide` (kernel GMP arithmetic), and transported to any ordered commutative ring by castZ.
    nsI, castZ_nsI           integer finite sums and their image
    chkI, chkI_sound         chkI n s M L D = true ⇒ 0 ≤ castN s · cᵀ (castZ M) c   in every ORing with 0 ≤ 1
    chkI_sound'              with castN s ≠ 0 (characteristic zero): 0 ≤ cᵀ (castZ M) c
    demo4_chk, demo4         a 4 × 4 Hilbert matrix, scaled to integers, checked by decide
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LDLForm
import lib.CastZ
import lib.LDLCheck

namespace LibLDLInt
open DetChain LibRing YMChain LibLDLForm LibCastZ LibLDLCheck

def nsI (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => nsI f m + f m

variable {R : Type} (K : CRing R)

theorem castZ_nsI (f : Nat → Int) : ∀ m, castZ K (nsI f m) = ns K (fun k => castZ K (f k)) m
  | 0 => rfl
  | m + 1 => by
    show castZ K (nsI f m + f m) = K.add (ns K (fun k => castZ K (f k)) m) (castZ K (f m))
    rw [castZ_add, castZ_nsI f m]

/-- the integer certificate checker: s·M_ij = Σ_k L_ik D_k L_jk for i, j < n. -/
def chkI (n s : Nat) (M L : Nat → Nat → Int) (D : Nat → Nat) : Bool :=
  allN (fun i => allN (fun j =>
    decide (Int.ofNat s * M i j = nsI (fun k => L i k * (Int.ofNat (D k) * L j k)) n)) n) n

variable (O : ORing K)

theorem castN_nn (h01 : O.le K.zero K.one) : ∀ n, O.le K.zero (castN K n)
  | 0 => O.le_refl K.zero
  | n + 1 => by
    have := O.add_le_add _ _ _ _ h01 (castN_nn h01 n)
    have e : K.add K.zero K.zero = K.zero := by lib_ring
    rw [e] at this; exact this

theorem qf_scale (n : Nat) (s : R) (M : Nat → Nat → R) (c : Nat → R) :
    K.mul s (qf K n M c) = qf K n (fun i j => K.mul s (M i j)) c := by
  unfold qf
  rw [← ns_mul_l]
  refine ns_ext K _ _ n (fun i _ => ?_)
  rw [← ns_mul_l]
  exact ns_ext K _ _ n (fun j _ => by
    show K.mul s (K.mul (c i) (K.mul (M i j) (c j))) = K.mul (c i) (K.mul (K.mul s (M i j)) (c j)); lib_ring)

/-- **a checked integer certificate.** -/
theorem chkI_sound (h01 : O.le K.zero K.one) (n s : Nat) (M L : Nat → Nat → Int) (D : Nat → Nat)
    (h : chkI n s M L D = true) (c : Nat → R) :
    O.le K.zero (K.mul (castN K s) (qf K n (fun i j => castZ K (M i j)) c)) := by
  rw [qf_scale]
  refine qf_nonneg K O n _ (fun i j => castZ K (L i j)) (fun k => castN K (D k)) (fun i j hi hj => ?_)
    (fun k _ => castN_nn K O h01 (D k)) c
  have e := of_decide_eq_true (allN_sound _ n (allN_sound _ n h i hi) j hj)
  have e2 : castZ K (Int.ofNat s * M i j) = castZ K (nsI (fun k => L i k * (Int.ofNat (D k) * L j k)) n) := by rw [e]
  rw [castZ_mul, castZ_nsI] at e2
  refine e2.trans (ns_ext K _ _ n (fun k _ => ?_))
  rw [castZ_mul, castZ_mul]; rfl

theorem chkI_sound' (h01 : O.le K.zero K.one) (n s : Nat) (hs : castN K s ≠ K.zero) (M L : Nat → Nat → Int)
    (D : Nat → Nat) (h : chkI n s M L D = true) (c : Nat → R) :
    O.le K.zero (qf K n (fun i j => castZ K (M i j)) c) := by
  have h1 := chkI_sound K O h01 n s M L D h c
  have h2 : O.le (K.mul K.zero (castN K s)) (K.mul (qf K n (fun i j => castZ K (M i j)) c) (castN K s)) := by
    have e1 : K.mul K.zero (castN K s) = K.zero := by lib_ring
    have e2 : K.mul (qf K n (fun i j => castZ K (M i j)) c) (castN K s)
        = K.mul (castN K s) (qf K n (fun i j => castZ K (M i j)) c) := by lib_ring
    rw [e1, e2]; exact h1
  exact O.pos_cancel _ _ _ (castN_nn K O h01 s) hs h2

/-- the 4 × 4 Hilbert matrix times 420: [[420,210,140,105],[210,140,105,84],[140,105,84,70],[105,84,70,60]]. -/
def hM : Nat → Nat → Int
  | 0, 0 => 420 | 0, 1 => 210 | 0, 2 => 140 | 0, 3 => 105
  | 1, 0 => 210 | 1, 1 => 140 | 1, 2 => 105 | 1, 3 => 84
  | 2, 0 => 140 | 2, 1 => 105 | 2, 2 => 84 | 2, 3 => 70
  | 3, 0 => 105 | 3, 1 => 84 | 3, 2 => 70 | 3, 3 => 60
  | _, _ => 0

def hL : Nat → Nat → Int
  | 0, 0 => 12
  | 1, 0 => 6 | 1, 1 => 10
  | 2, 0 => 4 | 2, 1 => 10 | 2, 2 => 2
  | 3, 0 => 3 | 3, 1 => 9 | 3, 2 => 3 | 3, 3 => 1
  | _, _ => 0

def hD : Nat → Nat
  | 0 => 175 | 1 => 21 | 2 => 35 | 3 => 9
  | _ => 0

theorem demo4_chk : chkI 4 60 hM hL hD = true := by decide

/-- the 4 × 4 Hilbert form (times 420) is nonnegative in every ordered commutative ring with 0 ≤ 1. -/
theorem demo4 (h01 : O.le K.zero K.one) (c : Nat → R) :
    O.le K.zero (K.mul (castN K 60) (qf K 4 (fun i j => castZ K (hM i j)) c)) :=
  chkI_sound K O h01 4 60 hM hL hD demo4_chk c

end LibLDLInt

#print axioms LibLDLInt.castZ_nsI
#print axioms LibLDLInt.castN_nn
#print axioms LibLDLInt.qf_scale
#print axioms LibLDLInt.chkI_sound
#print axioms LibLDLInt.chkI_sound'
#print axioms LibLDLInt.demo4_chk
#print axioms LibLDLInt.demo4
