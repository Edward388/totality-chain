/-
  T330 piece 2218. found/Pnp2218 -- the clause checker as a local verifier (gap reduction, window 5
  side: a random string names one clause, the verifier reads only that clause's variables).

  litOk b v: the literal of sign b is true at the bit v. satC c pi: some literal (b, i) of the clause c
  has litOk b (nthB pi i). clQ cl z r pi := satC (cl z r) pi checks the clause named by the random
  string r. It is local: it reads the positions (cl z r).map snd and decides by satB on those bits
  (sat_split, clQ_local: QLocal of Pnp2217). If pi satisfies every named clause, the yes side of the gap
  form holds with that proof (clQ_yes).
    * litOk, satC, satB, sndL, sat_split, clQ, clQ_local, clQ_yes.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2217

namespace Found.Pnp2218

set_option autoImplicit false

open Found.Pnp9 (pow2)
open Found.Pnp2217 (nthB QLocal)

/-- The literal of sign b is true at the bit v. -/
def litOk : Bool -> Bool -> Bool
  | true, true => true
  | true, false => false
  | false, true => false
  | false, false => true

/-- The clause c is satisfied by pi. -/
def satC : List (Bool × Nat) -> List Bool -> Bool
  | [], _ => false
  | l :: c, pi => litOk l.1 (nthB pi l.2) || satC c pi

/-- The clause c is satisfied by the bits read at its positions, in order. -/
def satB : List (Bool × Nat) -> List Bool -> Bool
  | [], _ => false
  | _ :: _, [] => false
  | l :: c, v :: vs => litOk l.1 v || satB c vs

/-- The positions of the clause. -/
def sndL : List (Bool × Nat) -> List Nat
  | [] => []
  | l :: c => l.2 :: sndL c

theorem sat_split (pi : List Bool) : forall c : List (Bool × Nat),
    satC c pi = satB c ((sndL c).map (fun i => nthB pi i))
  | [] => rfl
  | l :: c => by
    show (litOk l.1 (nthB pi l.2) || satC c pi) = (litOk l.1 (nthB pi l.2) || satB c ((sndL c).map (fun i => nthB pi i)))
    rw [sat_split pi c]

/-- The clause checker: the random string names the clause. -/
def clQ (cl : List Bool -> List Bool -> List (Bool × Nat)) (z r pi : List Bool) : Bool := satC (cl z r) pi

theorem clQ_local (cl : List Bool -> List Bool -> List (Bool × Nat)) :
    QLocal (clQ cl) (fun z r => sndL (cl z r)) (fun z r bits => satB (cl z r) bits) :=
  fun z r pi => sat_split pi (cl z r)

/-- A proof satisfying every named clause gives the yes side of the gap form. -/
theorem clQ_yes (cl : List Bool -> List Bool -> List (Bool × Nat)) (m M : Nat -> Nat) (z pi : List Bool)
    (hl : pi.length = pow2 (m z.length))
    (hs : forall r : List Bool, r.length = M z.length -> satC (cl z r) pi = true) :
    Exists fun p : List Bool => p.length = pow2 (m z.length) /\
      forall r : List Bool, r.length = M z.length -> clQ cl z r p = true :=
  Exists.intro pi (And.intro hl hs)

end Found.Pnp2218

#print axioms Found.Pnp2218.litOk
#print axioms Found.Pnp2218.satC
#print axioms Found.Pnp2218.satB
#print axioms Found.Pnp2218.sndL
#print axioms Found.Pnp2218.sat_split
#print axioms Found.Pnp2218.clQ
#print axioms Found.Pnp2218.clQ_local
#print axioms Found.Pnp2218.clQ_yes
