/-
  T330 piece 3064. found/Pnp3064 -- chain 3, step C3-7 s4 (TLA9f-6, route R2): powers in F_p[x]/(g) as a TL term.
  powS gives a^k mod (p, g) by k Horner multiplications starting from one (powS (k+1) = hornS ... (powS k)); powPT
  runs mulPT (Pnp3062) inside a natrec over k, carrying a, ng, p and the zero vector z in its state (den_powPT).
  These powers feed the Frobenius test x^(p^k) mod g of the irreducibility check.
    * powS, SP5, stepP, powPT, pow_run, den_powPT.
  CIC dependence: none.
-/
import found.Pnp3062
namespace Found.Pnp3064
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3062 (hornS mulPT den_mulPT)

/-- a^k mod (p, g), from one. -/
def powS (p : Nat) (ng a z one : List Nat) : Nat -> List Nat
  | 0 => one
  | k + 1 => hornS p ng a z (powS p ng a z one k)

section
variable {G : List Ty}

/-- the state: (acc, (a, (ng, (p, z)))). -/
abbrev SP5 : Ty := .prod (.list .nat) (.prod (.list .nat) (.prod (.list .nat) (.prod .nat (.list .nat))))
abbrev GP (G : List Ty) : List Ty := SP5 :: .nat :: G

def stepP : Tm (GP G) SP5 :=
  .pair (mulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
    (.snd (.var .z))

/-- a^k mod (p, g) by a TL term. -/
def powPT (k : Tm G .nat) (one a ng : Tm G (.list .nat)) (p : Tm G .nat) (z : Tm G (.list .nat)) : Tm G (.list .nat) :=
  .fst (.natrec k (.pair one (.pair a (.pair ng (.pair p z)))) stepP)

theorem pow_run (r : Env G) (p : Nat) (hp : Nat.lt 0 p) (ng a z one : List Nat) : forall k : Nat,
    nrec ((one, (a, (ng, (p, z)))) : Ty.D SP5) (fun i s => den (G := GP G) stepP
      (.cons (t := SP5) s (.cons (t := .nat) i r))) k = (powS p ng a z one k, (a, (ng, (p, z))))
  | 0 => rfl
  | k + 1 => by
    refine (congrArg (fun s : Ty.D SP5 => den (G := GP G) stepP (.cons (t := SP5) s (.cons (t := .nat) k r)))
      (pow_run r p hp ng a z one k)).trans ?_
    have h1 := den_mulPT (G := GP G) (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z)))))
      (Env.cons (t := SP5) ((powS p ng a z one k, (a, (ng, (p, z)))) : Ty.D SP5) (Env.cons (t := .nat) k r)) hp
    show (den (G := GP G) (mulPT (.fst (.var .z)) (.fst (.snd (.var .z))) (.fst (.snd (.snd (.var .z))))
      (.fst (.snd (.snd (.snd (.var .z))))) (.snd (.snd (.snd (.snd (.var .z))))))
      (Env.cons (t := SP5) ((powS p ng a z one k, (a, (ng, (p, z)))) : Ty.D SP5) (Env.cons (t := .nat) k r)), (a, (ng, (p, z)))) = _
    rw [h1]
    rfl

/-- **powers mod (p, g) by a TL term.** -/
theorem den_powPT (k : Tm G .nat) (one a ng : Tm G (.list .nat)) (p : Tm G .nat) (z : Tm G (.list .nat)) (r : Env G)
    (hp : Nat.lt 0 (den p r)) :
    den (powPT k one a ng p z) r = powS (den p r) (den ng r) (den a r) (den z r) (den one r) (den k r) :=
  congrArg Prod.fst (pow_run r (den p r) hp (den ng r) (den a r) (den z r) (den one r) (den k r))

end

end Found.Pnp3064

#print axioms Found.Pnp3064.pow_run
#print axioms Found.Pnp3064.den_powPT
