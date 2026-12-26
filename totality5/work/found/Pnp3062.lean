/-
  T330 piece 3062. found/Pnp3062 -- chain 3, step C3-7 s4 (TLA9f-5, route R2): multiplication in F_p[x]/(g) as a TL
  term, by Horner's rule. With a = [a_0, ..., a_{d-1}] (low degree first) the recursion on a handles a_{d-1} first:
  acc starts at the zero vector z and each coefficient c gives acc <- x acc + c b mod (p, g) (hornS). mulPT carries
  b, ng and p in its state next to acc (den_mulPT, by induction on a with the state shape fixed).
    * hornS, SA, stepH, mulPT, horn_run, den_mulPT.
  CIC dependence: none.
-/
import found.Pnp3059
namespace Found.Pnp3062
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (zipS)
open Found.Pnp3055 (addPT den_addPT mapMd)
open Found.Pnp3057 (mulL scalT den_scalT)
open Found.Pnp3059 (xmulS xmulPT den_xmulPT)

/-- Horner's rule for a b mod (p, g), starting from z. -/
def hornS (p : Nat) (ng b z : List Nat) : List Nat -> List Nat
  | [] => z
  | c :: a => mapMd p (zipS (xmulS p ng (hornS p ng b z a)) (mulL c b))

section
variable {G : List Ty}

/-- the state: (acc, (b, (ng, p))). -/
abbrev SA : Ty := .prod (.list .nat) (.prod (.list .nat) (.prod (.list .nat) .nat))
abbrev GH (G : List Ty) : List Ty := SA :: .nat :: .list .nat :: G

def stepH : Tm (GH G) SA :=
  .pair (addPT (xmulPT (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
      (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.snd (.var .z)))))
    (.snd (.var .z))

/-- a b mod (p, g) by Horner's rule. -/
def mulPT (a b ng : Tm G (.list .nat)) (p : Tm G .nat) (z : Tm G (.list .nat)) : Tm G (.list .nat) :=
  .fst (.listrec a (.pair z (.pair b (.pair ng p))) stepH)

theorem horn_run (r : Env G) (p : Nat) (hp : Nat.lt 0 p) (ng b z : List Nat) : forall a : List Nat,
    lrec ((z, (b, (ng, p))) : Ty.D SA) (fun c tl s => den (G := GH G) stepH
      (.cons (t := SA) s (.cons (t := .nat) c (.cons (t := .list .nat) tl r)))) a = (hornS p ng b z a, (b, (ng, p)))
  | [] => rfl
  | c :: a => by
    refine (congrArg (fun s : Ty.D SA => den (G := GH G) stepH (.cons (t := SA) s (.cons (t := .nat) c (.cons (t := .list .nat) a r))))
      (horn_run r p hp ng b z a)).trans ?_
    show (den (G := GH G) (addPT (xmulPT (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
      (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.snd (.var .z)))))
      (.cons (t := SA) (hornS p ng b z a, (b, (ng, p))) (.cons (t := .nat) c (.cons (t := .list .nat) a r))), (b, (ng, p))) = _
    have h1 := den_addPT (G := GH G) (xmulPT (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z)))))
      (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.snd (.var .z))))
      (Env.cons (t := SA) ((hornS p ng b z a, (b, (ng, p))) : Ty.D SA) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) a r))) hp
    have h2 := den_xmulPT (G := GH G) (.fst (.var .z)) (.fst (.snd (.snd (.var .z)))) (.snd (.snd (.snd (.var .z))))
      (Env.cons (t := SA) ((hornS p ng b z a, (b, (ng, p))) : Ty.D SA) (Env.cons (t := .nat) c (Env.cons (t := .list .nat) a r))) hp
    rw [h1, h2, den_scalT]
    rfl

/-- **multiplication mod (p, g) by a TL term.** -/
theorem den_mulPT (a b ng : Tm G (.list .nat)) (p : Tm G .nat) (z : Tm G (.list .nat)) (r : Env G)
    (hp : Nat.lt 0 (den p r)) :
    den (mulPT a b ng p z) r = hornS (den p r) (den ng r) (den b r) (den z r) (den a r) :=
  congrArg Prod.fst (horn_run r (den p r) hp (den ng r) (den b r) (den z r) (den a r))

end

end Found.Pnp3062

#print axioms Found.Pnp3062.horn_run
#print axioms Found.Pnp3062.den_mulPT
