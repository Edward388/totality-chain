/-
  lang/ChordGroupTors — LGL Shimura step, piece E10 (the map [n] is a homomorphism; n-torsion points form a subgroup).
  On a curve nonsingular at its points of order 2, with nP of lang/ChordGroupMul:
      (a + b) + (c + d) = (a + c) + (b + d)                                                          (swap4)
      n(P + Q) = nP + nQ                                                                             (nmul_hom)
      nP = O, nQ = O  ⇒  n(P + Q) = O;   nP = O  ⇒  n(−P) = O;   nO = O                             (tors_add, tors_neg, tors_O)
  from associativity (lang/ChordGroupAssocAll.assoc_full) and commutativity (lang/ChordGroup.add_comm).
    swap4, nmul_O, nmul_hom, tors_add, tors_neg, tors_O
  Lean 4 core plus lang/ChordGroupMul; proofs by recursion and rewriting, no axioms.
-/
import lang.ChordGroupMul

namespace ChordGroupTors

open DetChain LibRing ChordThird ChordPoint ChordRat TangentThird TangentPoint ChordGroup ChordGroupNeg ChordGroupMul

section
variable {R : Type} (K : CRing R)

/-- **(a + b) + (c + d) = (a + c) + (b + d).** -/
theorem swap4 (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (a b c d : Pt R) (ha : OnC K a2 a4 a6 a) (hb : OnC K a2 a4 a6 b)
    (hc : OnC K a2 a4 a6 c) (hd : OnC K a2 a4 a6 d) :
    (padd K F a2 a4 (padd K F a2 a4 a b) (padd K F a2 a4 c d)) = (padd K F a2 a4 (padd K F a2 a4 a c) (padd K F a2 a4 b d)) := by
  rw [ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns a b (padd K F a2 a4 c d) ha hb (on_add K F a2 a4 a6 c d hc hd),
    ← ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns b c d hb hc hd, add_comm K F a2 a4 a6 b c hb hc,
    ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns c b d hc hb hd,
    ← ChordGroupAssocAll.assoc_full K F a2 a4 a6 hns a c (padd K F a2 a4 b d) ha hc (on_add K F a2 a4 a6 b d hb hd)]

/-- **nO = O.** -/
theorem nmul_O (F : FD K) (a2 a4 : R) : ∀ n : Nat, nmul K F a2 a4 n Pt.O = Pt.O
  | 0 => rfl
  | n + 1 => by
    show padd K F a2 a4 Pt.O (nmul K F a2 a4 n Pt.O) = Pt.O
    rw [nmul_O F a2 a4 n]
    rfl

/-- **n(P + Q) = nP + nQ.** -/
theorem nmul_hom (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q) :
    ∀ n : Nat, (nmul K F a2 a4 n (padd K F a2 a4 P Q)) = (padd K F a2 a4 (nmul K F a2 a4 n P) (nmul K F a2 a4 n Q))
  | 0 => rfl
  | n + 1 => by
    show padd K F a2 a4 (padd K F a2 a4 P Q) (nmul K F a2 a4 n (padd K F a2 a4 P Q)) = (padd K F a2 a4 (padd K F a2 a4 P (nmul K F a2 a4 n P)) (padd K F a2 a4 Q (nmul K F a2 a4 n Q)))
    rw [nmul_hom F a2 a4 a6 hns P Q hP hQ n]
    exact swap4 K F a2 a4 a6 hns P Q (nmul K F a2 a4 n P) (nmul K F a2 a4 n Q) hP hQ (on_nmul K F a2 a4 a6 P hP n)
      (on_nmul K F a2 a4 a6 Q hQ n)

/-- **E[n] is closed under addition.** -/
theorem tors_add (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (P Q : Pt R) (hP : OnC K a2 a4 a6 P) (hQ : OnC K a2 a4 a6 Q)
    (n : Nat) (h1 : (nmul K F a2 a4 n P) = Pt.O) (h2 : (nmul K F a2 a4 n Q) = Pt.O) : (nmul K F a2 a4 n (padd K F a2 a4 P Q)) = Pt.O := by
  rw [nmul_hom K F a2 a4 a6 hns P Q hP hQ n, h1, h2]
  rfl

/-- **E[n] is closed under negation.** -/
theorem tors_neg (F : FD K) (a2 a4 : R) (P : Pt R) (n : Nat) (h : (nmul K F a2 a4 n P) = Pt.O) :
    (nmul K F a2 a4 n (pneg K P)) = Pt.O := by
  rw [← nmul_neg K F a2 a4 P n, h]
  rfl

/-- **O ∈ E[n].** -/
theorem tors_O (F : FD K) (a2 a4 : R) (n : Nat) : (nmul K F a2 a4 n Pt.O) = Pt.O := nmul_O K F a2 a4 n

end

end ChordGroupTors

#print axioms ChordGroupTors.swap4
#print axioms ChordGroupTors.nmul_O
#print axioms ChordGroupTors.nmul_hom
#print axioms ChordGroupTors.tors_add
#print axioms ChordGroupTors.tors_neg
#print axioms ChordGroupTors.tors_O
