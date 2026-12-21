/-
  T330 piece 2337. found/Pnp2337 -- the target of step (S0'): the Cook-form nondeterministic time hierarchy on the
  plain register machine (cell 3; PNP_MAP note 91 progress 994).

  pw a c k n = a n^k + c. NT k L: L is in nondeterministic time and certificate length pw a c k for some a, c
  (InNPrmT of Pnp2290). CookHier k: some language is in NT (k + 1) and in no NT k; it is the hierarchy step that
  (S0') proves from the per-register replay verifier (time linear in the record length) and a lazy diagonal.
  Proved here: for a fixed certificate bound the class grows with the time bound (ntT_mono).
    * pw, NT, CookHier, ntT_mono.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2290

namespace Found.Pnp2337

set_option autoImplicit false

open Found.Pnp2290 (DecRMT decT_mono InPrmT InNPrmT)

def pw (a c k n : Nat) : Nat := a * n ^ k + c

def NT (k : Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun a : Nat => Exists fun c : Nat => InNPrmT (pw a c k) (pw a c k) L

/-- The Cook-form hierarchy step at exponent k. -/
def CookHier (k : Nat) : Prop :=
  Exists fun L : List Bool -> Bool => NT (k + 1) L /\ Not (NT k L)

theorem ntT_mono (T T' b : Nat -> Nat) (hT : forall n, T n <= T' n) (L : List Bool -> Bool) (h : InNPrmT T b L) :
    InNPrmT T' b L :=
  match h with
  | Exists.intro V (And.intro (Exists.intro D hD) hL) =>
    Exists.intro V (And.intro (Exists.intro D (decT_mono D T T' V hT hD)) hL)

end Found.Pnp2337
#print axioms Found.Pnp2337.pw
#print axioms Found.Pnp2337.NT
#print axioms Found.Pnp2337.CookHier
#print axioms Found.Pnp2337.ntT_mono
