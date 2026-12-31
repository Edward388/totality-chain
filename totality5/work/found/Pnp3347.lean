/-
  T330 piece 3347. found/Pnp3347 -- chain 3, step C3-7 s4 (18t-11h-18a): the seed list of a computed prime as a TL term.
  The front program frontT (Pnp3240) is a closed term over the six-variable context GI, and FsQ e B t q is its value
  at envQ q e B t (Pnp3286). With the range term rngT (den_rngT), the prefix weakening appR C A : Rn A (A ++ C) and
  the environment append eApp (agree_app), the term frontAt k e B t binds the tuple of the six values once and reads
  them back by projections, so its value is FsQ (den e) (den B) (den t) (den k) for any terms k e B t (den_frontAt).
    * rngT, rng_aux, den_rngT, appR, eApp, agree_app, qTy, tupT, frontAt, envR, den_frontAt.
  CIC dependence: none.
-/
import found.Pnp3286
import found.Pnp2989
import found.Pnp2987
namespace Found.Pnp3347
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn lift Agree agree_lift ren den_ren)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3240 (GI frontT)
open Found.Pnp3276 (envQ)

/-- the range 0, 1, ..., n - 1. -/
def rngT {G : List Ty} (n : Tm G .nat) : Tm G (.list .nat) := .natrec n .nil (appT (.var .z) (.cons (.var (.s .z)) .nil))

theorem rng_aux {G : List Ty} (r : Env G) : forall k : Nat,
    nrec ([] : List Nat) (fun i acc => den (appT (G := Ty.list Ty.nat :: Ty.nat :: G) (.var .z) (.cons (.var (.s .z)) .nil))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) i r))) k = LibSum.rng k
  | 0 => rfl
  | k + 1 => by
    show den (appT (G := Ty.list Ty.nat :: Ty.nat :: G) (.var .z) (.cons (.var (.s .z)) .nil))
      (Env.cons (t := Ty.list Ty.nat) (nrec ([] : List Nat) (fun i acc => den (appT (G := Ty.list Ty.nat :: Ty.nat :: G) (.var .z) (.cons (.var (.s .z)) .nil))
      (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.nat) i r))) k) (Env.cons (t := Ty.nat) k r)) = LibSum.rng k ++ [k]
    rw [den_app]
    exact congrArg (fun l : List Nat => List.append l [k]) (rng_aux r k)

theorem den_rngT {G : List Ty} (n : Tm G .nat) (r : Env G) : den (rngT n) r = LibSum.rng (den n r) := rng_aux r (den n r)

/-- the prefix weakening. -/
def appR (C : List Ty) : (A : List Ty) -> Rn A (A ++ C)
  | [] => fun v => nomatch v
  | a :: A => lift a (appR C A)

/-- the environment append. -/
def eApp {C : List Ty} : {A : List Ty} -> Env A -> Env C -> Env (A ++ C)
  | [], .nil, r => r
  | _ :: _, .cons x e, r => .cons x (eApp e r)

theorem agree_app {C : List Ty} (r : Env C) : forall {A : List Ty} (e : Env A), Agree (appR C A) e (eApp e r)
  | [], .nil => fun _ v => nomatch v
  | a :: _, .cons x e => agree_lift a (appR C _) e (eApp e r) (agree_app r e) x

abbrev qTy : Ty := .prod (.list .nat) (.prod .nat (.prod .nat (.prod .nat (.prod .nat .nat))))

/-- the tuple of the six values of envQ. -/
def tupT {C : List Ty} (k e B t : Tm C .nat) : Tm C qTy :=
  .pair (rngT (.succ k)) (.pair (.succ k) (.pair (.succ e) (.pair (.succ e) (.pair B t))))

/-- **the seed list of the prime k + 1, for computed k e B t.** -/
def frontAt {C : List Ty} (k e B t : Tm C .nat) : Tm C (.list (.list (.list .nat))) :=
  .lett (tupT k e B t)
    (.lett (.snd (.snd (.snd (.snd (.snd (.var .z))))))
      (.lett (.fst (.snd (.snd (.snd (.snd (.var (.s .z)))))))
        (.lett (.fst (.snd (.snd (.snd (.var (.s (.s .z)))))))
          (.lett (.fst (.snd (.snd (.var (.s (.s (.s .z)))))))
            (.lett (.fst (.snd (.var (.s (.s (.s (.s .z)))))))
              (.lett (.fst (.var (.s (.s (.s (.s (.s .z)))))))
                (ren frontT (appR (qTy :: C) GI))))))))

/-- the environment of frontAt before the range is evaluated. -/
def envR {C : List Ty} (k e B t : Tm C .nat) (r : Env C) : Env GI :=
  .cons (den (rngT (.succ k)) r) (.cons (Nat.succ (den k r)) (.cons (Nat.succ (den e r)) (.cons (Nat.succ (den e r)) (.cons (den B r) (.cons (den t r) .nil)))))

theorem den_frontAt {C : List Ty} (k e B t : Tm C .nat) (r : Env C) :
    den (frontAt k e B t) r = Found.Pnp3286.FsQ (den e r) (den B r) (den t r) (den k r) :=
  (den_ren frontT (appR (qTy :: C) GI) (envR k e B t r) _
    (agree_app (Env.cons (t := qTy) (den (tupT k e B t) r) r) (envR k e B t r))).trans
    (congrArg (fun l : List Nat => den frontT (Env.cons (G := [.nat, .nat, .nat, .nat, .nat]) (t := .list .nat) l
      (.cons (Nat.succ (den k r)) (.cons (Nat.succ (den e r)) (.cons (Nat.succ (den e r)) (.cons (den B r) (.cons (den t r) .nil)))))))
      (den_rngT (.succ k) r))

end Found.Pnp3347

#print axioms Found.Pnp3347.rng_aux
#print axioms Found.Pnp3347.den_rngT
#print axioms Found.Pnp3347.agree_app
#print axioms Found.Pnp3347.den_frontAt
