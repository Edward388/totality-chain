/-
  lang/SCBExtMm — SC_MAP step B6 (abelian varieties), the pullback [m]^* on the exterior model. On Λ^*(R^(2g)) with the
  Koszul product of lang/SCBExtMul, the operator [c] : e_s ↦ c^(deg s) e_s (multiplication by c on H^1, hence by c^i on
  H^i) is a ring endomorphism, and [c][c'] = [c c']:
      bmS s t · c^(deg(s·t)) = bmS s t · (c^(deg s) c^(deg t))                                    (mm_mul)
      c^0 = 1,  c^(m+n) = c^m c^n,  (c c')^n = c^n c'^n                                         (cpw_add, cpw_mul)
  so the coefficient of e_(s·t) in [c](e_s) [c](e_t) equals that in [c](e_s e_t) (mm_hom). With c = m an integer this
  is the action of the isogeny [m] that lang/SCBAbel.proj_of_op turns into algebraic Künneth projectors.
    cpw, cpw_add, cpw_mul, pm_cpw, mm_mul, mm_hom
  Lean 4 core plus lang/SCBExtAssoc; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBExtAssoc

namespace SCBExtMm

open DetChain LibRing SCBExtMul SCBExtEnc

section
variable {R : Type} (K : CRing R)

/-- c^n. -/
def cpw (c : R) : Nat → R
  | 0 => K.one
  | n + 1 => K.mul c (cpw c n)

theorem cpw_add (c : R) (m : Nat) : ∀ n, cpw K c (n + m) = K.mul (cpw K c n) (cpw K c m)
  | 0 => by
    have e : 0 + m = m := Nat.zero_add m
    rw [e]
    show cpw K c m = K.mul K.one (cpw K c m)
    lib_ring
  | n + 1 => by
    have e : n + 1 + m = (n + m) + 1 := Nat.succ_add n m
    rw [e]
    show K.mul c (cpw K c (n + m)) = K.mul (K.mul c (cpw K c n)) (cpw K c m)
    rw [cpw_add c m n]
    lib_ring

theorem cpw_mul (c c' : R) : ∀ n, cpw K (K.mul c c') n = K.mul (cpw K c n) (cpw K c' n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.mul c c') (cpw K (K.mul c c') n) = K.mul (K.mul c (cpw K c n)) (K.mul c' (cpw K c' n))
    rw [cpw_mul c c' n]
    lib_ring

/-- one factor: a product of digits that is not zero adds degrees. -/
theorem pm_cpw (c : R) : ∀ a b : Nat, a < 4 → b < 4 →
    K.mul (pm K a b) (cpw K c (dgd (pr a b))) = K.mul (pm K a b) (K.mul (cpw K c (dgd a)) (cpw K c (dgd b)))
  | 0, 0, _, _ => by
    show K.mul (K.one) (K.one) = K.mul (K.one) (K.mul (K.one) (K.one))
    lib_ring
  | 0, 1, _, _ => by
    show K.mul (K.one) (K.mul c K.one) = K.mul (K.one) (K.mul (K.one) (K.mul c K.one))
    lib_ring
  | 0, 2, _, _ => by
    show K.mul (K.one) (K.mul c K.one) = K.mul (K.one) (K.mul (K.one) (K.mul c K.one))
    lib_ring
  | 0, 3, _, _ => by
    show K.mul (K.one) (K.mul c (K.mul c K.one)) = K.mul (K.one) (K.mul (K.one) (K.mul c (K.mul c K.one)))
    lib_ring
  | 0, b + 4, _, hb => (lt4_absurd b hb).elim
  | 1, 0, _, _ => by
    show K.mul (K.one) (K.mul c K.one) = K.mul (K.one) (K.mul (K.mul c K.one) (K.one))
    lib_ring
  | 1, 1, _, _ => by
    show K.mul (K.zero) (K.mul c K.one) = K.mul (K.zero) (K.mul (K.mul c K.one) (K.mul c K.one))
    lib_ring
  | 1, 2, _, _ => by
    show K.mul (K.one) (K.mul c (K.mul c K.one)) = K.mul (K.one) (K.mul (K.mul c K.one) (K.mul c K.one))
    lib_ring
  | 1, 3, _, _ => by
    show K.mul (K.zero) (K.mul c (K.mul c K.one)) = K.mul (K.zero) (K.mul (K.mul c K.one) (K.mul c (K.mul c K.one)))
    lib_ring
  | 1, b + 4, _, hb => (lt4_absurd b hb).elim
  | 2, 0, _, _ => by
    show K.mul (K.one) (K.mul c K.one) = K.mul (K.one) (K.mul (K.mul c K.one) (K.one))
    lib_ring
  | 2, 1, _, _ => by
    show K.mul (K.neg K.one) (K.mul c (K.mul c K.one)) = K.mul (K.neg K.one) (K.mul (K.mul c K.one) (K.mul c K.one))
    lib_ring
  | 2, 2, _, _ => by
    show K.mul (K.zero) (K.mul c K.one) = K.mul (K.zero) (K.mul (K.mul c K.one) (K.mul c K.one))
    lib_ring
  | 2, 3, _, _ => by
    show K.mul (K.zero) (K.mul c (K.mul c K.one)) = K.mul (K.zero) (K.mul (K.mul c K.one) (K.mul c (K.mul c K.one)))
    lib_ring
  | 2, b + 4, _, hb => (lt4_absurd b hb).elim
  | 3, 0, _, _ => by
    show K.mul (K.one) (K.mul c (K.mul c K.one)) = K.mul (K.one) (K.mul (K.mul c (K.mul c K.one)) (K.one))
    lib_ring
  | 3, 1, _, _ => by
    show K.mul (K.zero) (K.mul c (K.mul c K.one)) = K.mul (K.zero) (K.mul (K.mul c (K.mul c K.one)) (K.mul c K.one))
    lib_ring
  | 3, 2, _, _ => by
    show K.mul (K.zero) (K.mul c (K.mul c K.one)) = K.mul (K.zero) (K.mul (K.mul c (K.mul c K.one)) (K.mul c K.one))
    lib_ring
  | 3, 3, _, _ => by
    show K.mul (K.zero) (K.mul c (K.mul c K.one)) = K.mul (K.zero) (K.mul (K.mul c (K.mul c K.one)) (K.mul c (K.mul c K.one)))
    lib_ring
  | 3, b + 4, _, hb => (lt4_absurd b hb).elim
  | a + 4, 0, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 1, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 2, ha, _ => (lt4_absurd a ha).elim
  | a + 4, 3, ha, _ => (lt4_absurd a ha).elim
  | a + 4, _ + 4, ha, _ => (lt4_absurd a ha).elim

/-- **[c] is multiplicative on basis products.** -/
theorem mm_mul (c : R) : ∀ g s t, Valid g s → Valid g t →
    K.mul (bmS K s t) (cpw K c (D (bmL s t))) = K.mul (bmS K s t) (K.mul (cpw K c (D s)) (cpw K c (D t)))
  | 0, [], [], _, _ => by
    show K.mul K.one K.one = K.mul K.one (K.mul K.one K.one)
    lib_ring
  | 0, [], _ :: _, _, ht => False.elim ht
  | 0, _ :: _, _, hs, _ => False.elim hs
  | _ + 1, [], _, hs, _ => False.elim hs
  | _ + 1, _ :: _, [], _, ht => False.elim ht
  | g + 1, a :: s, b :: t, hs, ht => by
    have hs' : a < 4 ∧ Valid g s := hs
    have ht' : b < 4 ∧ Valid g t := ht
    have p1 := pm_cpw K c a b hs'.1 ht'.1
    have p2 := mm_mul c g s t hs'.2 ht'.2
    show K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t)) (cpw K c (dgd (pr a b) + D (bmL s t)))
      = K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
          (K.mul (cpw K c (dgd a + D s)) (cpw K c (dgd b + D t)))
    rw [cpw_add K c (D (bmL s t)) (dgd (pr a b)), cpw_add K c (D s) (dgd a), cpw_add K c (D t) (dgd b)]
    have e1 : K.mul (K.mul (K.mul (pm K a b) (par K (D s * dgd b))) (bmS K s t))
        (K.mul (cpw K c (dgd (pr a b))) (cpw K c (D (bmL s t))))
        = K.mul (par K (D s * dgd b)) (K.mul (K.mul (pm K a b) (cpw K c (dgd (pr a b))))
            (K.mul (bmS K s t) (cpw K c (D (bmL s t))))) := by
      lib_ring
    rw [e1, p1, p2]
    lib_ring

/-- **[c](e_s) [c](e_t) = [c](e_s e_t)**, coefficientwise: c^(deg s) c^(deg t) bmS s t = c^(deg(s t)) bmS s t. -/
theorem mm_hom (c : R) (g : Nat) (s t : List Nat) (hs : Valid g s) (ht : Valid g t) :
    K.mul (K.mul (cpw K c (D s)) (cpw K c (D t))) (bmS K s t) = K.mul (cpw K c (D (bmL s t))) (bmS K s t) := by
  have e1 : K.mul (K.mul (cpw K c (D s)) (cpw K c (D t))) (bmS K s t)
      = K.mul (bmS K s t) (K.mul (cpw K c (D s)) (cpw K c (D t))) := by lib_ring
  have e2 : K.mul (cpw K c (D (bmL s t))) (bmS K s t) = K.mul (bmS K s t) (cpw K c (D (bmL s t))) := by lib_ring
  rw [e1, e2, mm_mul K c g s t hs ht]

end

end SCBExtMm

#print axioms SCBExtMm.cpw
#print axioms SCBExtMm.cpw_add
#print axioms SCBExtMm.cpw_mul
#print axioms SCBExtMm.pm_cpw
#print axioms SCBExtMm.mm_mul
#print axioms SCBExtMm.mm_hom
