/-
  T330 piece 3306. found/Pnp3306 -- chain 3, step C3-7 s4 (18t-11c): window 4's layer list glOf S R ps kd n t L
  (AccToLCGL) as a TL term on codes. glOf lists, for L, L-1, ..., 1, the layer layerOf S l with its modulus kAt R ps kd l
  and the numbers n, t. glOfT runs natrec over L and puts layerT (Pnp3304) and kAtT (Pnp3302) of the next layer in
  front, so its meaning is the coded glOf (den_glOfT; an entry is coded by encGL).
    * glTy, encGL, wk2, agree_wk2, glOfT, kAt_congr, cons_congr, step_eq, gl_nrec, den_glOfT.
  CIC dependence: none.
-/
import found.Pnp3304
import found.Pnp3302
namespace Found.Pnp3306
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn ren den_ren Agree)
open Found.Pnp3304 (lgTy slTy encLG encSl layerT den_layerT)
open Found.Pnp3302 (kAtT den_kAtT)
open LibAccLayerC (LG)
open LibAccTimedSlots (Slot layerOf)
open LibAccToLCGL (glOf kAt)

def glTy : Ty := .prod (.list lgTy) (.prod .nat (.prod .nat .nat))

def encGL (e : List LG × Nat × Nat × Nat) : Ty.D glTy := (e.1.map encLG, (e.2.1, (e.2.2.1, e.2.2.2)))

variable {G : List Ty}

def wk2 {a b : Ty} : Rn G (a :: b :: G) := fun v => .s (.s v)

theorem agree_wk2 {a b : Ty} (r : Env G) (x : Ty.D a) (y : Ty.D b) :
    Agree (wk2 (a := a) (b := b)) r (Env.cons x (Env.cons y r)) := fun _ _ => rfl

/-- **window 4's layer list as a TL term.** -/
def glOfT (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t L : Tm G .nat) : Tm G (.list glTy) :=
  .natrec L .nil
    (.cons (.pair (layerT (ren S wk2) (.succ (.var (.s .z))))
      (.pair (kAtT (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z)))) (.pair (ren n wk2) (ren t wk2))))
      (.var .z))

theorem kAt_congr {a a' : Nat} {b b' : List Nat} {c c' : Nat} {l : Nat} (h1 : a = a') (h2 : b = b') (h3 : c = c') :
    kAt a b c l = kAt a' b' c' l := by
  subst h1; subst h2; subst h3; rfl

theorem cons_congr {x x' : Ty.D (.list lgTy)} {k k' n n' t t' : Nat} (h1 : x = x') (h2 : k = k') (h3 : n = n') (h4 : t = t')
    (acc : Ty.D (.list glTy)) :
    ((x, (k, (n, t))) : Ty.D glTy) :: acc = ((x', (k', (n', t'))) : Ty.D glTy) :: acc := by
  subst h1; subst h2; subst h3; subst h4; rfl

theorem step_eq (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t : Tm G .nat) (r : Env G)
    (S0 : List Slot) (hS : den S r = S0.map encSl) (L : Nat) (acc : Ty.D (.list glTy)) :
    den (.cons (.pair (layerT (ren S wk2) (.succ (.var (.s .z))))
      (.pair (kAtT (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z)))) (.pair (ren n wk2) (ren t wk2))))
      (.var .z)) (Env.cons (t := .list glTy) acc (Env.cons (t := .nat) L r)) =
    encGL (layerOf S0 (L + 1), kAt (den R r) (den ps r) (den kd r) (L + 1), den n r, den t r) :: acc := by
  have ag := agree_wk2 (a := .list glTy) (b := .nat) r acc L
  have hS' : den (ren S wk2) (Env.cons (t := .list glTy) acc (Env.cons (t := .nat) L r)) = S0.map encSl :=
    (den_ren S wk2 r _ ag).trans hS
  have e1 := den_layerT (ren S wk2) (.succ (.var (.s .z))) _ S0 hS'
  have e2 := den_kAtT (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z))) (Env.cons (t := .list glTy) acc (Env.cons (t := .nat) L r))
  have eR := den_ren R wk2 r _ ag
  have eP := den_ren ps wk2 r _ ag
  have eK := den_ren kd wk2 r _ ag
  have eN := den_ren n wk2 r _ ag
  have eT := den_ren t wk2 r _ ag
  have hk : den (kAtT (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z)))) (Env.cons (t := .list glTy) acc (Env.cons (t := .nat) L r)) =
      kAt (den R r) (den ps r) (den kd r) (L + 1) :=
    e2.trans (kAt_congr eR eP eK)
  exact cons_congr e1 hk eN eT acc

theorem gl_nrec (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t : Tm G .nat) (r : Env G)
    (S0 : List Slot) (hS : den S r = S0.map encSl) : forall L : Nat,
    nrec ([] : List (Ty.D glTy)) (fun i acc => den (.cons (.pair (layerT (ren S wk2) (.succ (.var (.s .z))))
      (.pair (kAtT (ren R wk2) (ren ps wk2) (ren kd wk2) (.succ (.var (.s .z)))) (.pair (ren n wk2) (ren t wk2))))
      (.var .z)) (Env.cons (t := .list glTy) acc (Env.cons (t := .nat) i r))) L =
    (glOf S0 (den R r) (den ps r) (den kd r) (den n r) (den t r) L).map encGL
  | 0 => rfl
  | L + 1 => (step_eq S R ps kd n t r S0 hS L _).trans
      (congrArg (fun tl => encGL (layerOf S0 (L + 1), kAt (den R r) (den ps r) (den kd r) (L + 1), den n r, den t r) :: tl)
        (gl_nrec S R ps kd n t r S0 hS L))

theorem den_glOfT (S : Tm G (.list slTy)) (R : Tm G .nat) (ps : Tm G (.list .nat)) (kd n t L : Tm G .nat) (r : Env G)
    (S0 : List Slot) (hS : den S r = S0.map encSl) :
    den (glOfT S R ps kd n t L) r = (glOf S0 (den R r) (den ps r) (den kd r) (den n r) (den t r) (den L r)).map encGL :=
  gl_nrec S R ps kd n t r S0 hS (den L r)

end Found.Pnp3306

#print axioms Found.Pnp3306.agree_wk2
#print axioms Found.Pnp3306.kAt_congr
#print axioms Found.Pnp3306.cons_congr
#print axioms Found.Pnp3306.step_eq
#print axioms Found.Pnp3306.gl_nrec
#print axioms Found.Pnp3306.den_glOfT
