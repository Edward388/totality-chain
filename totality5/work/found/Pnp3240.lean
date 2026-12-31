/-
  T330 piece 3240. found/Pnp3240 -- chain 3, step C3-7 s4 (TLA9f-18r-1): the seed-table front term. From the inputs
  (E', p, n', e+1, B, t) one TL term frontT finds the irreducible candidate h by the search seedI (Pnp3130) over all
  length-n' value vectors, builds the seed-table environment (ng = mapMd p (mulL (p-1) h), d = n') by let-bindings,
  and runs seedE (Pnp3225) there (den_frontT). The environment is reached by a prefix weakening wkV with an appended
  environment envA (get_wkA).
    * wkV, envA, get_wkA, GI, hvF, env7, envF, G8, env8, ngE, frontG, den_frontG, frontT, den_frontT.
  CIC dependence: none.
-/
import found.Pnp3237
import found.Pnp3130
namespace Found.Pnp3240
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn ren den_ren Agree)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp3070 (SFd)
open Found.Pnp3126 (ngT den_ngT)
open Found.Pnp3128 (vecsT)
open Found.Pnp3130 (seedI)
open Found.Pnp3225 (GE seedE)

/-- prefix weakening of a variable. -/
def wkV (H : List Ty) : {G : List Ty} -> {t : Ty} -> Var G t -> Var (G ++ H) t
  | _, _, .z => .z
  | _, _, .s v => .s (wkV H v)

/-- appending environments. -/
def envA {H : List Ty} (r' : Env H) : {G : List Ty} -> Env G -> Env (G ++ H)
  | _, .nil => r'
  | _, .cons a r => .cons a (envA r' r)

theorem get_wkA {H : List Ty} (r' : Env H) : {G : List Ty} -> {t : Ty} -> (v : Var G t) -> (r : Env G) ->
    (envA r' r).get (wkV H v) = r.get v
  | _, _, .z, .cons _ _ => rfl
  | _, _, .s v, .cons _ r => get_wkA r' v r

/-- the inputs: element values E', p, n', e + 1, B, t. -/
abbrev GI : List Ty := [.list .nat, .nat, .nat, .nat, .nat, .nat]

/-- the search result (found flag, h). -/
def hvF (r : Env GI) : Bool × List Nat :=
  den (seedI (G := GI) (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil) r

/-- the seed-table environment without ng. -/
def env7 (r : Env GI) : Env [.list .nat, .nat, .nat, .nat, .nat, .nat, .nat] :=
  .cons (r.get .z) (.cons (r.get (.s .z)) (.cons (r.get (.s (.s .z))) (.cons (r.get (.s (.s .z)))
    (.cons (r.get (.s (.s (.s .z)))) (.cons (r.get (.s (.s (.s (.s .z))))) (.cons (r.get (.s (.s (.s (.s (.s .z)))))) .nil))))))

/-- the seed-table environment. -/
def envF (q : Nat) (r : Env GI) : Env GE := .cons (mapMd (q + 1) (mulL q (hvF r).2)) (env7 r)

/-- the context just before the table term runs (before ng). -/
abbrev G8 : List Ty := [.list .nat, .nat, .nat, .nat, .nat, .nat, .nat, SFd, .list .nat, .nat, .nat, .nat, .nat, .nat]

def env8 (r : Env GI) : Env G8 := envA (Env.cons (t := SFd) (hvF r) r) (env7 r)

/-- the ng term in the context G8. -/
def ngE : Tm G8 (.list .nat) := ngT (.snd (.var (.s (.s (.s (.s (.s (.s (.s .z))))))))) (.var (.s .z))

/-- the front term for any table term tm on the seed-table environment. -/
def frontG {X : Ty} (tm : Tm GE X) : Tm GI X :=
  .lett (seedI (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil)
  (.lett (.var (.s (.s (.s (.s (.s (.s .z)))))))
  (.lett (.var (.s (.s (.s (.s (.s (.s .z)))))))
  (.lett (.var (.s (.s (.s (.s (.s (.s .z)))))))
  (.lett (.var (.s (.s (.s (.s (.s (.s .z)))))))
  (.lett (.var .z)
  (.lett (.var (.s (.s (.s (.s (.s (.s (.s .z))))))))
  (.lett (.var (.s (.s (.s (.s (.s (.s (.s .z))))))))
  (.lett ngE (ren tm (fun v => wkV (SFd :: GI) v))))))))))

theorem den_frontG {X : Ty} (tm : Tm GE X) (q : Nat) (r : Env GI) (hp : r.get (.s .z) = q + 1) :
    den (frontG tm) r = den tm (envF q r) := by
  have e1 : den (frontG tm) r = den (ren tm (fun v => wkV (SFd :: GI) v))
      (envA (Env.cons (t := SFd) (hvF r) r) (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r))) := rfl
  have e2 := den_ren tm (fun v => wkV (SFd :: GI) v) (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r)) _
    (fun _ v => get_wkA (Env.cons (t := SFd) (hvF r) r) v (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r)))
  have e3 : den ngE (env8 r) = mapMd (q + 1) (mulL q (hvF r).2) := den_ngT _ _ (env8 r) q hp
  exact e1.trans (e2.trans (congrArg (fun x => den tm (Env.cons (t := .list .nat) x (env7 r))) e3))

/-- **the front term.** -/
def frontT : Tm GI (.list (.list (.list .nat))) := frontG seedE

theorem den_frontT (q : Nat) (r : Env GI) (hp : r.get (.s .z) = q + 1) : den frontT r = den seedE (envF q r) :=
  den_frontG seedE q r hp

end Found.Pnp3240

#print axioms Found.Pnp3240.get_wkA
#print axioms Found.Pnp3240.den_frontG
#print axioms Found.Pnp3240.den_frontT
