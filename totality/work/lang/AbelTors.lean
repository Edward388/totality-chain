/-
  lang/AbelTors — LGL Shimura step, piece E5 (curve case: n-torsion of Pic^0 is E[n]). For the divisor n(P) (rep: n
  copies of +P) the sum is nP (sum_rep, lang/ChordGroupMul.nmul). Hence, for P on the curve:
      n(P) ∼ (O) + Z with Z at O  ⇒  nP = O                                (tors_of_lin, by lang/AbelWell.abel_point)
      nP = O  ⇒  n(P) ∼ (O) + Z for some Z at O                            (lin_of_tors, by lang/AbelSum.reduce)
  so the class n((P) − (O)) vanishes exactly when P ∈ E[n]: Pic^0(E)[n] ≅ E[n], the input for Tate modules.
    rep, on_rep, sum_rep, tors_of_lin, lin_of_tors
  Lean 4 core plus lang/AbelWell, lang/ChordGroupMul; proofs by hand, no axioms.
-/
import lang.AbelWell
import lang.ChordGroupMul

namespace AbelTors

open DetChain LibRing ChordThird TangentThird ChordGroup AbelSum AbelWell ChordGroupMul

/-- n copies of a term. -/
def rep {R : Type} (x : Bool × Pt R) : Nat → List (Bool × Pt R)
  | 0 => []
  | n + 1 => x :: rep x n

section
variable {R : Type} (K : CRing R)

theorem on_rep (a2 a4 a6 : R) (P : Pt R) (hP : OnC K a2 a4 a6 P) : ∀ n, allOn K a2 a4 a6 (rep (true, P) n)
  | 0 => trivial
  | n + 1 => ⟨hP, on_rep a2 a4 a6 P hP n⟩

/-- **Σ n(P) = nP.** -/
theorem sum_rep (F : FD K) (a2 a4 : R) (P : Pt R) : ∀ n, sumD K F a2 a4 (rep (true, P) n) = nmul K F a2 a4 n P
  | 0 => rfl
  | n + 1 => by
    show padd K F a2 a4 P (sumD K F a2 a4 (rep (true, P) n)) = padd K F a2 a4 P (nmul K F a2 a4 n P)
    rw [sum_rep F a2 a4 P n]

/-- **n(P) ∼ (O) + Z ⇒ nP = O.** -/
theorem tors_of_lin (F : FD K) (a2 a4 a6 : R) (hns : ∀ x y : R, K.mul y y = gc K a2 a4 a6 x → F.isz (K.add y y) = true → F.isz (dg K a2 a4 x) = false) (P : Pt R) (hP : OnC K a2 a4 a6 P) (n : Nat)
    (z : List (Bool × Pt R)) (hz : allO z) (l : Lin K F a2 a4 (rep (true, P) n) ((true, Pt.O) :: z)) :
    nmul K F a2 a4 n P = Pt.O := by
  rw [← sum_rep K F a2 a4 P n]
  exact (abel_point K F a2 a4 a6 hns (rep (true, P) n) z Pt.O (on_rep K a2 a4 a6 P hP n) hz l).symm

/-- **nP = O ⇒ n(P) ∼ (O) + Z.** -/
theorem lin_of_tors (F : FD K) (a2 a4 : R) (P : Pt R) (n : Nat) (h : nmul K F a2 a4 n P = Pt.O) :
    Exists fun z => allO z ∧ Lin K F a2 a4 (rep (true, P) n) ((true, Pt.O) :: z) := by
  obtain ⟨z, hz, l⟩ := reduce K F a2 a4 (rep (true, P) n)
  rw [sum_rep K F a2 a4 P n, h] at l
  exact ⟨z, hz, l⟩

end

end AbelTors

#print axioms AbelTors.rep
#print axioms AbelTors.on_rep
#print axioms AbelTors.sum_rep
#print axioms AbelTors.tors_of_lin
#print axioms AbelTors.lin_of_tors
