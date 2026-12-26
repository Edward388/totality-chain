/-
  lang/SCBExtAssoc — SC_MAP step S4b on the exterior model (associativity of the cup product of Λ^*(R^(2g))). For the
  Koszul product of lang/SCBExtMul on basis vectors e_s (digit lists of length g, digits < 4):
      bmL (bmL s t) u = bmL s (bmL t u)                                                       (bmL_assoc)
      bmS s t · bmS (bmL s t) u = bmS t u · bmS s (bmL t u)                                   (bmS_assoc)
  i.e. (e_s e_t) e_u = e_s (e_t e_u). The one-factor tables (pr_assoc, pm_assoc) and the degree rule "a product that
  is not zero adds degrees", written multiplicatively so that no case on zero is needed (pm_par, D_bmL_par), give the
  Koszul signs.
    pr_lt, bmL_valid, pr_assoc, bmL_assoc, pm_par, pm_par2, pm_assoc, D_bmL_par, bmS_assoc
  Lean 4 core plus lang/SCBExtMul and lang/SCBExtEnc; proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.SCBExtMul
import lang.SCBExtEnc

namespace SCBExtAssoc

open DetChain LibRing SCBExtMul SCBExtEnc

theorem pr_lt : ∀ a b : Nat, a < 4 → b < 4 → pr a b < 4
  | 0, 0, _, _ => lt_0_4
  | 0, 1, _, _ => lt_1_4
  | 0, 2, _, _ => lt_2_4
  | 0, 3, _, _ => lt_3_4
  | 0, b + 4, _, hb => (lt4_absurd b hb).elim
  | 1, 0, _, _ => lt_1_4
  | 1, 1, _, _ => lt_1_4
  | 1, 2, _, _ => lt_3_4
  | 1, 3, _, _ => lt_3_4
  | 1, b + 4, _, hb => (lt4_absurd b hb).elim
  | 2, 0, _, _ => lt_2_4
  | 2, 1, _, _ => lt_3_4
  | 2, 2, _, _ => lt_2_4
  | 2, 3, _, _ => lt_3_4
  | 2, b + 4, _, hb => (lt4_absurd b hb).elim
  | 3, 0, _, _ => lt_3_4
  | 3, 1, _, _ => lt_3_4
  | 3, 2, _, _ => lt_3_4
  | 3, 3, _, _ => lt_3_4
  | 3, b + 4, _, hb => (lt4_absurd b hb).elim
  | a + 4, 0, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 1, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 2, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 3, ha, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, ha, _ => (lt4_absurd a ha).elim

theorem bmL_valid : ∀ g s t, Valid g s → Valid g t → Valid g (bmL s t)
  | 0, [], [], _, _ => True.intro
  | 0, [], _ :: _, _, ht => False.elim ht
  | 0, _ :: _, _, hs, _ => False.elim hs
  | _ + 1, [], _, hs, _ => False.elim hs
  | _ + 1, _ :: _, [], _, ht => False.elim ht
  | g + 1, a :: s, b :: t, hs, ht => by
    have hs' : a < 4 ∧ Valid g s := hs
    have ht' : b < 4 ∧ Valid g t := ht
    exact And.intro (pr_lt a b hs'.1 ht'.1) (bmL_valid g s t hs'.2 ht'.2)

theorem pr_assoc : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 → pr (pr a b) c = pr a (pr b c)
  | 0, 0, 0, _, _, _ => rfl
  | 0, 0, 1, _, _, _ => rfl
  | 0, 0, 2, _, _, _ => rfl
  | 0, 0, 3, _, _, _ => rfl
  | 0, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, 1, 0, _, _, _ => rfl
  | 0, 1, 1, _, _, _ => rfl
  | 0, 1, 2, _, _, _ => rfl
  | 0, 1, 3, _, _, _ => rfl
  | 0, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, 2, 0, _, _, _ => rfl
  | 0, 2, 1, _, _, _ => rfl
  | 0, 2, 2, _, _, _ => rfl
  | 0, 2, 3, _, _, _ => rfl
  | 0, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, 3, 0, _, _, _ => rfl
  | 0, 3, 1, _, _, _ => rfl
  | 0, 3, 2, _, _, _ => rfl
  | 0, 3, 3, _, _, _ => rfl
  | 0, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 1, 0, 0, _, _, _ => rfl
  | 1, 0, 1, _, _, _ => rfl
  | 1, 0, 2, _, _, _ => rfl
  | 1, 0, 3, _, _, _ => rfl
  | 1, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, 1, 0, _, _, _ => rfl
  | 1, 1, 1, _, _, _ => rfl
  | 1, 1, 2, _, _, _ => rfl
  | 1, 1, 3, _, _, _ => rfl
  | 1, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, 2, 0, _, _, _ => rfl
  | 1, 2, 1, _, _, _ => rfl
  | 1, 2, 2, _, _, _ => rfl
  | 1, 2, 3, _, _, _ => rfl
  | 1, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, 3, 0, _, _, _ => rfl
  | 1, 3, 1, _, _, _ => rfl
  | 1, 3, 2, _, _, _ => rfl
  | 1, 3, 3, _, _, _ => rfl
  | 1, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 2, 0, 0, _, _, _ => rfl
  | 2, 0, 1, _, _, _ => rfl
  | 2, 0, 2, _, _, _ => rfl
  | 2, 0, 3, _, _, _ => rfl
  | 2, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, 1, 0, _, _, _ => rfl
  | 2, 1, 1, _, _, _ => rfl
  | 2, 1, 2, _, _, _ => rfl
  | 2, 1, 3, _, _, _ => rfl
  | 2, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, 2, 0, _, _, _ => rfl
  | 2, 2, 1, _, _, _ => rfl
  | 2, 2, 2, _, _, _ => rfl
  | 2, 2, 3, _, _, _ => rfl
  | 2, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, 3, 0, _, _, _ => rfl
  | 2, 3, 1, _, _, _ => rfl
  | 2, 3, 2, _, _, _ => rfl
  | 2, 3, 3, _, _, _ => rfl
  | 2, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 3, 0, 0, _, _, _ => rfl
  | 3, 0, 1, _, _, _ => rfl
  | 3, 0, 2, _, _, _ => rfl
  | 3, 0, 3, _, _, _ => rfl
  | 3, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, 1, 0, _, _, _ => rfl
  | 3, 1, 1, _, _, _ => rfl
  | 3, 1, 2, _, _, _ => rfl
  | 3, 1, 3, _, _, _ => rfl
  | 3, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, 2, 0, _, _, _ => rfl
  | 3, 2, 1, _, _, _ => rfl
  | 3, 2, 2, _, _, _ => rfl
  | 3, 2, 3, _, _, _ => rfl
  | 3, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, 3, 0, _, _, _ => rfl
  | 3, 3, 1, _, _, _ => rfl
  | 3, 3, 2, _, _, _ => rfl
  | 3, 3, 3, _, _, _ => rfl
  | 3, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | a + 4, 0, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, _ + 4, ha, _, _ => (lt4_absurd a ha).elim

/-- **the digit list of a product is associative.** -/
theorem bmL_assoc : ∀ g s t u, Valid g s → Valid g t → Valid g u → bmL (bmL s t) u = bmL s (bmL t u)
  | 0, [], [], [], _, _, _ => rfl
  | 0, [], [], _ :: _, _, _, hu => False.elim hu
  | 0, [], _ :: _, _, _, ht, _ => False.elim ht
  | 0, _ :: _, _, _, hs, _, _ => False.elim hs
  | _ + 1, [], _, _, hs, _, _ => False.elim hs
  | _ + 1, _ :: _, [], _, _, ht, _ => False.elim ht
  | _ + 1, _ :: _, _ :: _, [], _, _, hu => False.elim hu
  | g + 1, a :: s, b :: t, c :: u, hs, ht, hu => by
    have hs' : a < 4 ∧ Valid g s := hs
    have ht' : b < 4 ∧ Valid g t := ht
    have hu' : c < 4 ∧ Valid g u := hu
    show pr (pr a b) c :: bmL (bmL s t) u = pr a (pr b c) :: bmL s (bmL t u)
    rw [pr_assoc a b c hs'.1 ht'.1 hu'.1, bmL_assoc g s t u hs'.2 ht'.2 hu'.2]

section
variable {R : Type} (K : CRing R)

theorem pm_par : ∀ (a b k : Nat), a < 4 → b < 4 →
    K.mul (pm K a b) (par K (dgd (pr a b) * k)) = K.mul (pm K a b) (par K ((dgd a + dgd b) * k))
  | 0, 0, _, _, _ => rfl
  | 0, 1, _, _, _ => rfl
  | 0, 2, _, _, _ => rfl
  | 0, 3, _, _, _ => rfl
  | 0, b + 4, _, _, hb => (lt4_absurd b hb).elim
  | 1, 0, _, _, _ => rfl
  | 1, 1, k, _, _ => by
    show K.mul K.zero (par K (dgd 1 * k)) = K.mul K.zero (par K ((dgd 1 + dgd 1) * k))
    lib_ring
  | 1, 2, _, _, _ => rfl
  | 1, 3, k, _, _ => by
    show K.mul K.zero (par K (dgd 3 * k)) = K.mul K.zero (par K ((dgd 1 + dgd 3) * k))
    lib_ring
  | 1, b + 4, _, _, hb => (lt4_absurd b hb).elim
  | 2, 0, _, _, _ => rfl
  | 2, 1, _, _, _ => rfl
  | 2, 2, k, _, _ => by
    show K.mul K.zero (par K (dgd 2 * k)) = K.mul K.zero (par K ((dgd 2 + dgd 2) * k))
    lib_ring
  | 2, 3, k, _, _ => by
    show K.mul K.zero (par K (dgd 3 * k)) = K.mul K.zero (par K ((dgd 2 + dgd 3) * k))
    lib_ring
  | 2, b + 4, _, _, hb => (lt4_absurd b hb).elim
  | 3, 0, _, _, _ => rfl
  | 3, 1, k, _, _ => by
    show K.mul K.zero (par K (dgd 3 * k)) = K.mul K.zero (par K ((dgd 3 + dgd 1) * k))
    lib_ring
  | 3, 2, k, _, _ => by
    show K.mul K.zero (par K (dgd 3 * k)) = K.mul K.zero (par K ((dgd 3 + dgd 2) * k))
    lib_ring
  | 3, 3, k, _, _ => by
    show K.mul K.zero (par K (dgd 3 * k)) = K.mul K.zero (par K ((dgd 3 + dgd 3) * k))
    lib_ring
  | 3, b + 4, _, _, hb => (lt4_absurd b hb).elim
  | a + 4, 0, _, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 1, _, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 2, _, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 3, _, ha, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, _, ha, _ => (lt4_absurd a ha).elim

theorem pm_par2 (b c k : Nat) (hb : b < 4) (hc : c < 4) :
    K.mul (pm K b c) (par K (k * dgd (pr b c))) = K.mul (pm K b c) (par K (k * (dgd b + dgd c))) := by
  have n1 : k * dgd (pr b c) = dgd (pr b c) * k := by lib_nat
  have n2 : k * (dgd b + dgd c) = (dgd b + dgd c) * k := by lib_nat
  rw [n1, n2]
  exact pm_par K b c k hb hc

theorem pm_assoc : ∀ a b c : Nat, a < 4 → b < 4 → c < 4 →
    K.mul (pm K a b) (pm K (pr a b) c) = K.mul (pm K b c) (pm K a (pr b c))
  | 0, 0, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 0, 1, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 0, 2, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 0, 3, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, 1, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 1, 1, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 1, 2, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 1, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, 2, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 2, 1, _, _, _ => by
    show K.mul K.one (K.neg K.one) = K.mul (K.neg K.one) K.one
    lib_ring
  | 0, 2, 2, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 2, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, 3, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 0, 3, 1, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 3, 2, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 3, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 0, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 0, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 0, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 1, 0, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 1, 0, 1, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 1, 0, 2, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 1, 0, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 1, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, 1, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 1, 1, 1, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 1, 1, 2, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 1, 1, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 1, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, 2, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 1, 2, 1, _, _, _ => by
    show K.mul K.one K.zero = K.mul (K.neg K.one) K.zero
    lib_ring
  | 1, 2, 2, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.one
    lib_ring
  | 1, 2, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.zero K.zero
    lib_ring
  | 1, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, 3, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 1, 3, 1, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 1, 3, 2, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 1, 3, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 1, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 1, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 1, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 2, 0, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 2, 0, 1, _, _, _ => by
    show K.mul K.one (K.neg K.one) = K.mul K.one (K.neg K.one)
    lib_ring
  | 2, 0, 2, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 2, 0, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 2, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, 1, 0, _, _, _ => by
    show K.mul (K.neg K.one) K.one = K.mul K.one (K.neg K.one)
    lib_ring
  | 2, 1, 1, _, _, _ => by
    show K.mul (K.neg K.one) K.zero = K.mul K.zero (K.neg K.one)
    lib_ring
  | 2, 1, 2, _, _, _ => by
    show K.mul (K.neg K.one) K.zero = K.mul K.one K.zero
    lib_ring
  | 2, 1, 3, _, _, _ => by
    show K.mul (K.neg K.one) K.zero = K.mul K.zero K.zero
    lib_ring
  | 2, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, 2, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 2, 2, 1, _, _, _ => by
    show K.mul K.zero (K.neg K.one) = K.mul (K.neg K.one) K.zero
    lib_ring
  | 2, 2, 2, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 2, 2, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 2, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, 3, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 2, 3, 1, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 2, 3, 2, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 2, 3, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 2, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 2, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 2, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | 3, 0, 0, _, _, _ => by
    show K.mul K.one K.one = K.mul K.one K.one
    lib_ring
  | 3, 0, 1, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 3, 0, 2, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 3, 0, 3, _, _, _ => by
    show K.mul K.one K.zero = K.mul K.one K.zero
    lib_ring
  | 3, 0, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, 1, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 3, 1, 1, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 1, 2, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.one K.zero
    lib_ring
  | 3, 1, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 1, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, 2, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 3, 2, 1, _, _, _ => by
    show K.mul K.zero K.zero = K.mul (K.neg K.one) K.zero
    lib_ring
  | 3, 2, 2, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 2, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 2, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, 3, 0, _, _, _ => by
    show K.mul K.zero K.one = K.mul K.one K.zero
    lib_ring
  | 3, 3, 1, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 3, 2, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 3, 3, _, _, _ => by
    show K.mul K.zero K.zero = K.mul K.zero K.zero
    lib_ring
  | 3, 3, c + 4, _, _, hc => (lt4_absurd c hc).elim
  | 3, b + 4, 0, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, 1, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, 2, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, 3, _, hb, _ => (lt4_absurd b hb).elim
  | 3, b + 4, _ + 4, _, hb, _ => (lt4_absurd b hb).elim
  | a + 4, 0, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 0, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 1, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 2, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, 3, _ + 4, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 0, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 1, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 2, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, 3, ha, _, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, _ + 4, ha, _, _ => (lt4_absurd a ha).elim

/-- a product that is not zero adds degrees (multiplicative form). -/
theorem D_bmL_par : ∀ g s t (k : Nat), Valid g s → Valid g t →
    K.mul (bmS K s t) (par K (D (bmL s t) * k)) = K.mul (bmS K s t) (par K ((D s + D t) * k))
  | 0, [], [], _, _, _ => rfl
  | 0, [], _ :: _, _, _, ht => False.elim ht
  | 0, _ :: _, _, _, hs, _ => False.elim hs
  | _ + 1, [], _, _, hs, _ => False.elim hs
  | _ + 1, _ :: _, [], _, _, ht => False.elim ht
  | g + 1, a :: s, b :: t, k, hs, ht => by
    have hs' : a < 4 ∧ Valid g s := hs
    have ht' : b < 4 ∧ Valid g t := ht
    show K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t)) (par K ((dgd (pr a b) + D (bmL s t)) * k))
      = K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t)) (par K (((dgd a + D s) + (dgd b + D t)) * k))
    have n1 : (dgd (pr a b) + D (bmL s t)) * k = dgd (pr a b) * k + D (bmL s t) * k := by lib_nat
    have n2 : ((dgd a + D s) + (dgd b + D t)) * k = (dgd a + dgd b) * k + (D s + D t) * k := by lib_nat
    rw [n1, n2, par_add K (dgd (pr a b) * k) (D (bmL s t) * k), par_add K ((dgd a + dgd b) * k) ((D s + D t) * k)]
    have e1 : K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
        (K.mul (par K (dgd (pr a b) * k)) (par K (D (bmL s t) * k)))
        = K.mul (K.mul (K.mul (pm K a b) (par K (dgd (pr a b) * k))) (par K (D s * dgd b)))
          (K.mul (bmS K s t) (par K (D (bmL s t) * k))) := by lib_ring
    rw [e1, pm_par K a b k hs'.1 ht'.1, D_bmL_par g s t k hs'.2 ht'.2]
    lib_ring

/-- **associativity of the Koszul signs: (e_s e_t) e_u = e_s (e_t e_u).** -/
theorem bmS_assoc : ∀ g s t u, Valid g s → Valid g t → Valid g u →
    K.mul (bmS K s t) (bmS K (bmL s t) u) = K.mul (bmS K t u) (bmS K s (bmL t u))
  | 0, [], [], [], _, _, _ => rfl
  | 0, [], [], _ :: _, _, _, hu => False.elim hu
  | 0, [], _ :: _, _, _, ht, _ => False.elim ht
  | 0, _ :: _, _, _, hs, _, _ => False.elim hs
  | _ + 1, [], _, _, hs, _, _ => False.elim hs
  | _ + 1, _ :: _, [], _, _, ht, _ => False.elim ht
  | _ + 1, _ :: _, _ :: _, [], _, _, hu => False.elim hu
  | g + 1, a :: s, b :: t, c :: u, hs, ht, hu => by
    have hs' : a < 4 ∧ Valid g s := hs
    have ht' : b < 4 ∧ Valid g t := ht
    have hu' : c < 4 ∧ Valid g u := hu
    show K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
        (K.mul (K.mul (pm K (pr a b) c) (par K (D (bmL s t) * dgd c))) (bmS K (bmL s t) u))
      = K.mul (K.mul (K.mul (pm K b c) (par K (D t * dgd c))) (bmS K t u))
        (K.mul (K.mul (pm K a (pr b c)) (par K (D s * dgd (pr b c)))) (bmS K s (bmL t u)))
    have e1 : K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
        (K.mul (K.mul (pm K (pr a b) c) (par K (D (bmL s t) * dgd c))) (bmS K (bmL s t) u))
        = K.mul (K.mul (K.mul (pm K a b) (pm K (pr a b) c)) (par K (D s * dgd b)))
          (K.mul (K.mul (bmS K s t) (par K (D (bmL s t) * dgd c))) (bmS K (bmL s t) u)) := by lib_ring
    have e2 : K.mul (K.mul (K.mul (pm K b c) (par K (D t * dgd c))) (bmS K t u))
        (K.mul (K.mul (pm K a (pr b c)) (par K (D s * dgd (pr b c)))) (bmS K s (bmL t u)))
        = K.mul (K.mul (pm K a (pr b c)) (K.mul (pm K b c) (par K (D s * dgd (pr b c)))))
          (K.mul (par K (D t * dgd c)) (K.mul (bmS K t u) (bmS K s (bmL t u)))) := by lib_ring
    rw [e1, e2, D_bmL_par K g s t (dgd c) hs'.2 ht'.2, pm_par2 K b c (D s) ht'.1 hu'.1]
    have e3 : K.mul (K.mul (K.mul (pm K a b) (pm K (pr a b) c)) (par K (D s * dgd b)))
        (K.mul (K.mul (bmS K s t) (par K ((D s + D t) * dgd c))) (bmS K (bmL s t) u))
        = K.mul (K.mul (K.mul (pm K a b) (pm K (pr a b) c)) (K.mul (par K (D s * dgd b)) (par K ((D s + D t) * dgd c))))
          (K.mul (bmS K s t) (bmS K (bmL s t) u)) := by lib_ring
    rw [e3, bmS_assoc g s t u hs'.2 ht'.2 hu'.2, pm_assoc K a b c hs'.1 ht'.1 hu'.1]
    have n1 : (D s + D t) * dgd c = D s * dgd c + D t * dgd c := by lib_nat
    have n2 : D s * (dgd b + dgd c) = D s * dgd b + D s * dgd c := by lib_nat
    rw [n1, n2, par_add K (D s * dgd c) (D t * dgd c), par_add K (D s * dgd b) (D s * dgd c)]
    lib_ring

end

end SCBExtAssoc

#print axioms SCBExtAssoc.pr_lt
#print axioms SCBExtAssoc.bmL_valid
#print axioms SCBExtAssoc.pr_assoc
#print axioms SCBExtAssoc.bmL_assoc
#print axioms SCBExtAssoc.pm_par
#print axioms SCBExtAssoc.pm_par2
#print axioms SCBExtAssoc.pm_assoc
#print axioms SCBExtAssoc.D_bmL_par
#print axioms SCBExtAssoc.bmS_assoc
