/-
  lib/acc/AccNWGen.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side, window 5 request (REQUESTS
  2026-12-19 19:51 (2)): the Nisan–Wigderson generator as an explicit function. Points of F_q × F_q are seed positions
  x·q + y (seed length r = q·q); a coefficient list p of length k over 0..q−1 gives the set
  S_p = {x·q + (p(x) mod q) : x < q} of q positions; the output bit for p is f applied to the q seed bits on S_p.
  The outputs run over all q^k coefficient lists (output length m = q^k), f takes ℓ = q input bits, and the design
  bound |S_p ∩ S_p'| < k is AccNWDesign.nw_design over F_q.
    rng, mpN, polys, evq, setP, pick, nwG      the explicit generator
    len_rng, len_mpN, len_polys, len_setP, len_pick, len_nwG
                                                |S_p| = q, |f input| = q, m = q^k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPrgTable

namespace LibAccNWGen
open LibAccPrgLink LibAccEwParam

/-- 0, 1, …, q − 1. -/
def rngA (q : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => (q - (n + 1)) :: rngA q n

def rng (q : Nat) : List Nat := rngA q q

/-- map, own recursion. -/
def mpN {A B : Type} (g : A → B) : List A → List B
  | [] => []
  | a :: l => g a :: mpN g l

/-- concatenation of a map (own recursion). -/
def bindN {A B : Type} (g : A → List B) : List A → List B
  | [] => []
  | a :: l => g a ++ bindN g l

/-- all coefficient lists of length k over 0..q−1. -/
def polys (q : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => bindN (fun c => mpN (fun p => c :: p) (polys q k)) (rng q)

/-- Horner value mod q. -/
def evq (q : Nat) : List Nat → Nat → Nat
  | [], _ => 0
  | c :: p, x => (c + x * evq q p x) % q

def setP (q : Nat) (p : List Nat) : List Nat := mpN (fun x => x * q + evq q p x) (rng q)

def pick (z : List Bool) (S : List Nat) : List Bool := mpN (fun t => bt t z) S

/-- **The Nisan–Wigderson generator.** -/
def nwG (f : List Bool → Bool) (q k : Nat) (z : List Bool) : List Bool :=
  mpN (fun p => f (pick z (setP q p))) (polys q k)

theorem len_rngA (q : Nat) : ∀ n, (rngA q n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_rngA q n)

theorem len_rng (q : Nat) : (rng q).length = q := len_rngA q q

theorem len_mpN {A B : Type} (g : A → B) : ∀ l : List A, (mpN g l).length = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (len_mpN g l)

theorem len_app {B : Type} : ∀ (A C : List B), (A ++ C).length = A.length + C.length
  | [], C => (Nat.zero_add _).symm
  | _ :: A, C => by
    show (A ++ C).length + 1 = A.length + 1 + C.length
    rw [len_app A C, Nat.add_right_comm]

theorem len_bindN {A B : Type} (g : A → List B) (n : Nat) (h : ∀ a, (g a).length = n) :
    ∀ l : List A, (bindN g l).length = l.length * n
  | [] => (Nat.zero_mul n).symm
  | a :: l => by
    show (g a ++ bindN g l).length = (l.length + 1) * n
    rw [len_app, h a, len_bindN g n h l, Nat.succ_mul, Nat.add_comm]

theorem len_polys (q : Nat) : ∀ k, (polys q k).length = q ^ k
  | 0 => rfl
  | k + 1 => by
    show (bindN (fun c => mpN (fun p => c :: p) (polys q k)) (rng q)).length = q ^ k * q
    rw [len_bindN _ (q ^ k) (fun c => by rw [len_mpN, len_polys q k]), len_rng, Nat.mul_comm]

theorem len_setP (q : Nat) (p : List Nat) : (setP q p).length = q := by
  show (mpN _ (rng q)).length = q; rw [len_mpN, len_rng]

theorem len_pick (z : List Bool) (S : List Nat) : (pick z S).length = S.length := len_mpN _ S

/-- **Output length m = q^k.** -/
theorem len_nwG (f : List Bool → Bool) (q k : Nat) (z : List Bool) : (nwG f q k z).length = q ^ k := by
  show (mpN _ (polys q k)).length = q ^ k; rw [len_mpN, len_polys]

/-- **f reads q seed bits.** -/
theorem len_input (q : Nat) (p : List Nat) (z : List Bool) : (pick z (setP q p)).length = q := by
  rw [len_pick, len_setP]

end LibAccNWGen

#print axioms LibAccNWGen.len_rngA
#print axioms LibAccNWGen.len_rng
#print axioms LibAccNWGen.len_mpN
#print axioms LibAccNWGen.len_app
#print axioms LibAccNWGen.len_bindN
#print axioms LibAccNWGen.len_polys
#print axioms LibAccNWGen.len_setP
#print axioms LibAccNWGen.len_pick
#print axioms LibAccNWGen.len_nwG
#print axioms LibAccNWGen.len_input
