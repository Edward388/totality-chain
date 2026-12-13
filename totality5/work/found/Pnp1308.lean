/-
  T330 piece 1308. found/Pnp1308 -- the normalizing translation (route (a)-2, step (viii), PNP_MAP
  note 91 progress 43: a program P on registers below T becomes nP T P, one block of 9 instructions
  per instruction, block a at 9 a, targets t moved to block min(t, L) with L = |P| (so the program
  halts at 9 L exactly when P halts). Beside each register r the translation keeps its normal form
  (Pnp1307) in register Nr T r = r + T: a push of true pushes true on both; a push of false pushes
  false on r and, when the normal form is not empty, pops its top x and pushes x and false; a pop of r
  pops the normal form once more when it is not empty; an indexed read reads through the normal form
  (nBody). placed_ncat shows that block n sits at 9 n).

  Nr, nadr, nBody, nBlk, ncat; len_nBody, len_nBlk, len_ncat, e9, placed_ncat.
    * Nr, nBlk, ncat, nP; len_ncat, placed_ncat.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1307
import found.Pnp1304

namespace Found.Pnp1308

open Found.Pnp774 (IIns inthI)
open Found.Pnp1304 (PlacedAt mnL len_app inth_appL placed_app placed_pre)

/-- The register holding the normal form of r. -/
def Nr (T r : Nat) : Nat := r + T

/-- The address of block t: 9 min(t, L). -/
def nadr (L t : Nat) : Nat := 9 * mnL t L

/-- The 9 instructions of block a. -/
def nBody (T L a : Nat) : IIns -> List IIns
  | .base (.push r true) =>
    [.base (.push r true), .base (.push (Nr T r) true), .base (.jmp (nadr L (a + 1))),
     .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0)]
  | .base (.push r false) =>
    [.base (.push r false), .base (.pop (Nr T r) (9 * a + 2) (9 * a + 3) (9 * a + 6)),
     .base (.jmp (nadr L (a + 1))),
     .base (.push (Nr T r) false), .base (.push (Nr T r) false), .base (.jmp (nadr L (a + 1))),
     .base (.push (Nr T r) true), .base (.push (Nr T r) false), .base (.jmp (nadr L (a + 1)))]
  | .base (.pop r e z o) =>
    [.base (.pop r (nadr L e) (9 * a + 1) (9 * a + 3)),
     .base (.pop (Nr T r) (9 * a + 2) (9 * a + 2) (9 * a + 2)), .base (.jmp (nadr L z)),
     .base (.pop (Nr T r) (9 * a + 4) (9 * a + 4) (9 * a + 4)), .base (.jmp (nadr L o)),
     .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0)]
  | .base (.jmp l) =>
    [.base (.jmp (nadr L l)), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0),
     .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0)]
  | .rdx k i e z o =>
    [.rdx k (Nr T i) (nadr L e) (nadr L z) (nadr L o), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0),
     .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0), .base (.jmp 0)]

def ncat (T L : Nat) : Nat -> List IIns -> List IIns
  | _, [] => []
  | a, ins :: P => nBody T L a ins ++ ncat T L (a + 1) P

/-- The normalizing translation of P. -/
def nP (T : Nat) (P : List IIns) : List IIns := ncat T P.length 0 P

theorem len_nBody (T L a : Nat) : forall ins : IIns, (nBody T L a ins).length = 9
  | .base (.push _ true) => rfl
  | .base (.push _ false) => rfl
  | .base (.pop _ _ _ _) => rfl
  | .base (.jmp _) => rfl
  | .rdx _ _ _ _ _ => rfl

theorem e9 (n : Nat) : 9 + 9 * n = 9 * (n + 1) := by
  rw [Nat.mul_succ, Nat.add_comm]

theorem len_ncat (T L : Nat) : forall (a : Nat) (P : List IIns), (ncat T L a P).length = 9 * P.length
  | _, [] => rfl
  | a, ins :: P => by
    show (nBody T L a ins ++ ncat T L (a + 1) P).length = 9 * (P.length + 1)
    rw [len_app, len_nBody, len_ncat T L (a + 1) P, e9]

/-- Block n of P sits at 9 n. -/
theorem placed_ncat (T L : Nat) : forall (P : List IIns) (a n : Nat) (ins : IIns), inthI P n = some ins ->
    PlacedAt (ncat T L a P) (9 * n) (nBody T L (a + n) ins)
  | [], _, _, _, h => nomatch h
  | i :: P, a, 0, ins, h => by
    cases h
    show PlacedAt (nBody T L a i ++ ncat T L (a + 1) P) (9 * 0) (nBody T L (a + 0) i)
    exact placed_app _ _ _ _ (fun j _ => by rw [Nat.mul_zero, Nat.zero_add]; rfl)
      (Nat.le_of_eq (by rw [Nat.mul_zero, Nat.zero_add]; rfl))
  | i :: P, a, n + 1, ins, h => by
    have ih := placed_ncat T L P (a + 1) n ins h
    have hp := placed_pre (nBody T L a i) (ncat T L (a + 1) P) _ _ ih
    rw [len_nBody, e9, Nat.add_assoc, Nat.add_comm 1 n] at hp
    exact hp

end Found.Pnp1308

#print axioms Found.Pnp1308.len_nBody
#print axioms Found.Pnp1308.e9
#print axioms Found.Pnp1308.len_ncat
#print axioms Found.Pnp1308.placed_ncat
