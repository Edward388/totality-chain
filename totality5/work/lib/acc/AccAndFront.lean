import lib.acc.AccKillJunta
/-
  lib/acc/AccAndFront.lean — T46 shared library, P vs NP cell 5' (round 348, wall W53: join to window 5's
  Pnp2548.tb_kill). Front-recursive AND andR n x = x 0 && andR n (shift x) (the same recursion as window 5's
  Pnp2468.andB) equals the back-recursive LibAccDagAnd.andB x n (andR_eq; and_front). The super-block AND identity
  in that form: andR n' (XK u) = andR G (¬u) (kj_andR).
    andR, and_front, andR_eq, kj_andR
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccAndFront
open LibAccDagAnd (andB)
open LibAccKillT (BG Lk)
open LibAccKillJunta (XK kj_and)
open LibAccLucasT (pw3)

/-- AND of x 0, …, x (n−1), recursing at the front (same recursion as window 5's Pnp2468.andB). -/
def andR : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, x => x 0 && andR n (fun i => x (i + 1))

theorem and_front : ∀ (n : Nat) (x : Nat → Bool), andB x (n + 1) = (x 0 && andB (fun i => x (i + 1)) n)
  | 0, x => by
    show (true && x 0) = (x 0 && true)
    cases x 0 <;> rfl
  | n + 1, x => by
    show (andB x (n + 1) && x (n + 1)) = (x 0 && (andB (fun i => x (i + 1)) n && x (n + 1)))
    rw [and_front n x]
    cases x 0 <;> cases andB (fun i => x (i + 1)) n <;> cases x (n + 1) <;> rfl

theorem andR_eq : ∀ (n : Nat) (x : Nat → Bool), andR n x = andB x n
  | 0, _ => rfl
  | n + 1, x => by
    show (x 0 && andR n (fun i => x (i + 1))) = andB x (n + 1)
    rw [andR_eq n (fun i => x (i + 1)), and_front n x]

/-- **The super-block AND identity in front-recursive form.** -/
theorem kj_andR (Gs : List BG) (k G : Nat) (hs : Gs.length < 2 * pw3 k) (u : Nat → Bool) :
    andR (Lk Gs k * ((Gs.length + 1) * G)) (XK Gs k u) = andR G (fun g => !u g) := by
  rw [andR_eq, andR_eq, kj_and Gs k G hs u]

end LibAccAndFront

#print axioms LibAccAndFront.and_front
#print axioms LibAccAndFront.andR_eq
#print axioms LibAccAndFront.kj_andR
