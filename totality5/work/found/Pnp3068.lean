/-
  T330 piece 3068. found/Pnp3068 -- chain 3, step C3-7 s4 (TLA9f-8, route R2): the Frobenius test as a TL term.
  frobS k = x^(p^k) mod (p, g), computed as k successive p-th powers (frobS (k+1) = (frobS k)^p, so the cost is k*p
  multiplications, not p^k); frobPT runs powPT (Pnp3064) inside a natrec over k (den_frobPT). frobT compares the
  result with x by eqLT (Pnp3066): it is true exactly when x^(p^k) = x mod (p, g) (frobT_iff).
    * frobS, SF, stepF, frobPT, frob_run, den_frobPT, frobT, frobT_iff.
  CIC dependence: none.
-/
import found.Pnp3064
import found.Pnp3066
namespace Found.Pnp3068
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3064 (powS powPT den_powPT)
open Found.Pnp3066 (eqLT eqLT_iff)

/-- x^(p^k) mod (p, g) by k p-th powers. -/
def frobS (p : Nat) (ng z one x : List Nat) : Nat -> List Nat
  | 0 => x
  | k + 1 => powS p ng (frobS p ng z one x k) z one p

section
variable {G : List Ty}

/-- the state: (acc, (ng, (p, (z, one)))). -/
abbrev SF : Ty := .prod (.list .nat) (.prod (.list .nat) (.prod .nat (.prod (.list .nat) (.list .nat))))
abbrev GF (G : List Ty) : List Ty := SF :: .nat :: G

def stepF : Tm (GF G) SF :=
  .pair (powPT (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.snd (.var .z))))) (.fst (.var .z))
      (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))))
    (.snd (.var .z))

/-- x^(p^k) mod (p, g) by a TL term. -/
def frobPT (k : Tm G .nat) (x ng : Tm G (.list .nat)) (p : Tm G .nat) (z one : Tm G (.list .nat)) : Tm G (.list .nat) :=
  .fst (.natrec k (.pair x (.pair ng (.pair p (.pair z one)))) stepF)

theorem frob_run (r : Env G) (p : Nat) (hp : Nat.lt 0 p) (ng z one x : List Nat) : forall k : Nat,
    nrec ((x, (ng, (p, (z, one)))) : Ty.D SF) (fun i s => den (G := GF G) stepF
      (.cons (t := SF) s (.cons (t := .nat) i r))) k = (frobS p ng z one x k, (ng, (p, (z, one))))
  | 0 => rfl
  | k + 1 => by
    refine (congrArg (fun s : Ty.D SF => den (G := GF G) stepF (.cons (t := SF) s (.cons (t := .nat) k r)))
      (frob_run r p hp ng z one x k)).trans ?_
    have h1 := den_powPT (G := GF G) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.snd (.var .z))))) (.fst (.var .z))
      (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := SF) ((frobS p ng z one x k, (ng, (p, (z, one)))) : Ty.D SF) (Env.cons (t := .nat) k r)) hp
    show (den (G := GF G) (powPT (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.snd (.var .z))))) (.fst (.var .z))
      (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z)))) (.fst (.snd (.snd (.snd (.var .z))))))
      (Env.cons (t := SF) ((frobS p ng z one x k, (ng, (p, (z, one)))) : Ty.D SF) (Env.cons (t := .nat) k r)), (ng, (p, (z, one)))) = _
    rw [h1]
    rfl

/-- **x^(p^k) mod (p, g) by a TL term.** -/
theorem den_frobPT (k : Tm G .nat) (x ng : Tm G (.list .nat)) (p : Tm G .nat) (z one : Tm G (.list .nat)) (r : Env G)
    (hp : Nat.lt 0 (den p r)) :
    den (frobPT k x ng p z one) r = frobS (den p r) (den ng r) (den z r) (den one r) (den x r) (den k r) :=
  congrArg Prod.fst (frob_run r (den p r) hp (den ng r) (den z r) (den one r) (den x r) (den k r))

/-- the Frobenius test x^(p^k) = x mod (p, g). -/
def frobT (k : Tm G .nat) (x ng : Tm G (.list .nat)) (p : Tm G .nat) (z one : Tm G (.list .nat)) : Tm G .bool :=
  eqLT (frobPT k x ng p z one) x

/-- **the TL Frobenius test is true exactly when x^(p^k) = x mod (p, g).** -/
theorem frobT_iff (k : Tm G .nat) (x ng : Tm G (.list .nat)) (p : Tm G .nat) (z one : Tm G (.list .nat)) (r : Env G)
    (hp : Nat.lt 0 (den p r)) :
    den (frobT k x ng p z one) r = true <->
      frobS (den p r) (den ng r) (den z r) (den one r) (den x r) (den k r) = den x r :=
  (eqLT_iff (frobPT k x ng p z one) x r).trans
    (Iff.intro (fun h => (den_frobPT k x ng p z one r hp).symm.trans h)
      (fun h => (den_frobPT k x ng p z one r hp).trans h))

end

end Found.Pnp3068

#print axioms Found.Pnp3068.frob_run
#print axioms Found.Pnp3068.den_frobPT
#print axioms Found.Pnp3068.frobT_iff
