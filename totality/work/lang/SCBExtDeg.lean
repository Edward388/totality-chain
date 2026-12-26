/-
  lang/SCBExtDeg — SC_MAP step S4d on the exterior model (degrees of Poincaré dual classes). The digit involution σ of
  lang/SCBExtStar takes a basis vector of degree i to one of complementary degree:
      deg e_s + deg e_(σ s) = 2g                                                                  (deg_sig)
  so the perfect pairing of lang/SCBExtPD pairs H^i with H^(2g − i). The Nat rearrangements are proved by structural
  recursion (no core arithmetic lemmas).
    zadd, sadd, nadd_assoc, nadd_comm, rearr, two_g, dsd, deg_sig
  Lean 4 core plus lang/SCBExtPD; proofs by hand, no axioms.
-/
import lang.SCBExtPD

namespace SCBExtDeg

open SCBExtMul SCBExtEnc SCBExtStar SCBExtPD

theorem zadd : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (zadd a)

theorem sadd (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (sadd a b)

theorem nadd_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nadd_assoc a b c)

theorem nadd_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (zadd a).symm
  | b + 1 => by
    show (a + b) + 1 = (b + 1) + a
    rw [sadd b a, nadd_comm a b]

theorem rearr (a b c e : Nat) : (a + b) + (c + e) = (a + c) + (b + e) := by
  rw [nadd_assoc a b (c + e), ← nadd_assoc b c e, nadd_comm b c, nadd_assoc c b e, ← nadd_assoc a c (b + e)]

theorem two_g (g : Nat) : (g + 1) + (g + 1) = 2 + (g + g) := by
  show ((g + 1) + g) + 1 = 2 + (g + g)
  rw [sadd g g, nadd_comm 2 (g + g)]

theorem dsd : ∀ d : Nat, d < 4 → dgd d + dgd (sd d) = 2
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | d + 4, h => (lt4_absurd d h).elim

/-- **deg e_s + deg e_(σ s) = 2g.** -/
theorem deg_sig : ∀ g s, Valid g s → D s + D (sig s) = g + g
  | 0, [], _ => rfl
  | 0, _ :: _, h => False.elim h
  | _ + 1, [], h => False.elim h
  | g + 1, d :: s, h => by
    have h' : d < 4 ∧ Valid g s := h
    show (dgd d + D s) + (dgd (sd d) + D (sig s)) = (g + 1) + (g + 1)
    rw [rearr, dsd d h'.1, deg_sig g s h'.2, two_g g]

end SCBExtDeg

#print axioms SCBExtDeg.zadd
#print axioms SCBExtDeg.sadd
#print axioms SCBExtDeg.nadd_assoc
#print axioms SCBExtDeg.nadd_comm
#print axioms SCBExtDeg.rearr
#print axioms SCBExtDeg.two_g
#print axioms SCBExtDeg.dsd
#print axioms SCBExtDeg.deg_sig
