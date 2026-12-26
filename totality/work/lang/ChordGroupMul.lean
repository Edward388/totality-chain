/-
  lang/ChordGroupMul — LGL Shimura step, piece E10 (multiplication by n on the group of points, toward the [n] maps and
  torsion points). With nP = P + (n − 1)P (lang/ChordGroup.padd), on a curve nonsingular at its points of order 2:
      nP is on the curve                                                                             (on_nmul)
      (m + n)P = mP + nP                                                                             (nmul_add)
      −(nP) = n(−P)                                                                                  (nmul_neg)
      nP + n(−P) = O                                                                                 (nmul_inv)
  from associativity lang/ChordGroupAssocAll.assoc_full. Nat rearrangements by structural recursion.
    nmul, zadd, sadd, on_nmul, nmul_add, nmul_neg, nmul_inv
  Lean 4 core plus lang/ChordGroupAssocAll; proofs by recursion and rewriting, no axioms.
-/
import lang.ChordGroupAssocAll

namespace ChordGroupMul

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg

section
variable {R : Type} (K : CRing R)

/-- n P = P + (n − 1) P, 0 P = O. -/
def nmul (F : FD K) (a2 a4 : R) : Nat → Pt R → Pt R
  | 0, _ => Pt.O
  | n + 1, P => padd K F a2 a4 P (nmul F a2 a4 n P)

theorem zadd : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (zadd a)

theorem sadd (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (sadd a b)

theorem on_nmul (F : FD K) (a2 a4 a6 : R) (P : Pt R) (hP : OnC K a2 a4 a6 P) :
    ∀ n : Nat, OnC K a2 a4 a6 (nmul K F a2 a4 n P)
  | 0 => trivial
  | n + 1 => on_add K F a2 a4 a6 P (nmul K F a2 a4 n P) hP (on_nmul F a2 a4 a6 P hP n)

/-- **(m + n)P = mP + nP.** -/
theorem nmul_add (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (P : Pt R) (hP : OnC K a2 a4 a6 P) (n : Nat) :
    ∀ m : Nat, nmul K F a2 a4 (m + n) P = padd K F a2 a4 (nmul K F a2 a4 m P) (nmul K F a2 a4 n P)
  | 0 => by
    rw [zadd n]
    rfl
  | m + 1 => by
    rw [sadd m n]
    show padd K F a2 a4 P (nmul K F a2 a4 (m + n) P)
      = padd K F a2 a4 (padd K F a2 a4 P (nmul K F a2 a4 m P)) (nmul K F a2 a4 n P)
    rw [nmul_add F a2 a4 a6 hns P hP n m]
    exact (ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns P (nmul K F a2 a4 m P) (nmul K F a2 a4 n P) hP
      (on_nmul K F a2 a4 a6 P hP m) (on_nmul K F a2 a4 a6 P hP n)).symm

/-- **−(nP) = n(−P).** -/
theorem nmul_neg (F : FD K) (a2 a4 : R) (P : Pt R) : ∀ n : Nat, pneg K (nmul K F a2 a4 n P) = nmul K F a2 a4 n (pneg K P)
  | 0 => rfl
  | n + 1 => by
    show pneg K (padd K F a2 a4 P (nmul K F a2 a4 n P)) = padd K F a2 a4 (pneg K P) (nmul K F a2 a4 n (pneg K P))
    rw [pneg_add K F a2 a4 P (nmul K F a2 a4 n P), nmul_neg F a2 a4 P n]

/-- **nP + n(−P) = O.** -/
theorem nmul_inv (F : FD K) (a2 a4 : R) (P : Pt R) (n : Nat) :
    padd K F a2 a4 (nmul K F a2 a4 n P) (nmul K F a2 a4 n (pneg K P)) = Pt.O := by
  rw [← nmul_neg K F a2 a4 P n]
  exact add_neg K F a2 a4 (nmul K F a2 a4 n P)

end

end ChordGroupMul

#print axioms ChordGroupMul.nmul
#print axioms ChordGroupMul.zadd
#print axioms ChordGroupMul.sadd
#print axioms ChordGroupMul.on_nmul
#print axioms ChordGroupMul.nmul_add
#print axioms ChordGroupMul.nmul_neg
#print axioms ChordGroupMul.nmul_inv
