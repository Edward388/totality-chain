/-
  T330 piece 3357. found/Pnp3357 -- chain 3, step 18t-11h-20d: the table register of window 4's decider as TL terms.
  The register x9 of dec_satDecQ (Pnp3295) holds tblM [mks 0 n' L] [] (Pnp2897, Pnp2899): each list ms of L becomes the
  n'-bit word varsFrom (memB . ms) 0 n', and the words are written with encW between a start bit and the end marker.
  The word of one list is window 4's mask, already a TL term (Pnp2996.maskT, den_mask; vfT, den_vfT); mksT maps it over L (den_mksT), catRT writes the words (den_catRT)
  and tbl1T gives the register (den_tbl1T). The moduli are read reversed (revN, register x50); revN l [] is revS l
  (revN_nil, den_revNT).
    * vfT, den_vfT (window 4's mask, Pnp2996), mksT, lrec_mks, den_mksT, catRT, lrec_catR, den_catRT, tbl1T, den_tbl1T,
      revN_app, revN_nil, den_revNT.
  CIC dependence: none.
-/
import found.Pnp3356
import found.Pnp2899
import found.Pnp2996
namespace Found.Pnp3357
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (beqT den_beq)
open Found.Pnp2989 (appT den_app revT den_rev revS)
open Found.Pnp3152 (w1 den_w1)
open Found.Pnp3356 (encWT den_encWT)
open Found.Pnp2876 (encW)
open Found.Pnp2885 (catR)
open LibAccPrimeList (memB)
open LibAccLayerC (varsFrom)

variable {G : List Ty}

/-- the word of one list is window 4's mask (Pnp2996.maskT); here it is named mk 0 k ms. -/
def vfT (ms : Tm G (.list .nat)) (k : Tm G .nat) : Tm G (.list .bool) := Found.Pnp2996.maskT ms k

theorem den_vfT (ms : Tm G (.list .nat)) (k : Tm G .nat) (r : Env G) :
    den (vfT ms k) r = Found.Pnp2897.mk 0 (den k r) (den ms r) := Found.Pnp2996.den_mask ms k r

/-- the words of all lists. -/
def mksT (n : Tm G .nat) (L : Tm G (.list (.list .nat))) : Tm G (.list (.list .bool)) :=
  .listrec L .nil (.cons (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (.var .z))

theorem lrec_mks (n : Tm G .nat) (r : Env G) : forall L : List (List Nat),
    lrec ([] : List (List Bool)) (fun a tl acc => den (G := .list (.list .bool) :: .list .nat :: .list (.list .nat) :: G) (.cons (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (.var .z))
      (Env.cons (t := .list (.list .bool)) acc (Env.cons (t := .list .nat) a (Env.cons (t := .list (.list .nat)) tl r)))) L = Found.Pnp2897.mks 0 (den n r) L
  | [] => rfl
  | ms :: L =>
    have h1 : den (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (Env.cons (t := .list (.list .bool)) (lrec ([] : List (List Bool)) (fun a tl acc => den (G := .list (.list .bool) :: .list .nat :: .list (.list .nat) :: G) (.cons (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (.var .z)) (Env.cons (t := .list (.list .bool)) acc (Env.cons (t := .list .nat) a (Env.cons (t := .list (.list .nat)) tl r)))) L) (Env.cons (t := .list .nat) ms (Env.cons (t := .list (.list .nat)) L r)))
        = Found.Pnp2897.mk 0 (den n r) ms :=
      (den_vfT _ _ _).trans (congrArg (fun k => Found.Pnp2897.mk 0 k ms) ((den_w1 _ _ _).trans ((den_w1 _ _ _).trans (den_w1 _ _ _))))
    have h2 : (den (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (Env.cons (t := .list (.list .bool)) (lrec ([] : List (List Bool)) (fun a tl acc => den (G := .list (.list .bool) :: .list .nat :: .list (.list .nat) :: G) (.cons (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (.var .z)) (Env.cons (t := .list (.list .bool)) acc (Env.cons (t := .list .nat) a (Env.cons (t := .list (.list .nat)) tl r)))) L) (Env.cons (t := .list .nat) ms (Env.cons (t := .list (.list .nat)) L r)))
        :: (lrec ([] : List (List Bool)) (fun a tl acc => den (G := .list (.list .bool) :: .list .nat :: .list (.list .nat) :: G) (.cons (vfT (.var (.s .z)) (w1 (w1 (w1 n)))) (.var .z)) (Env.cons (t := .list (.list .bool)) acc (Env.cons (t := .list .nat) a (Env.cons (t := .list (.list .nat)) tl r)))) L)) = Found.Pnp2897.mk 0 (den n r) ms :: Found.Pnp2897.mks 0 (den n r) L := congr (congrArg List.cons h1) (lrec_mks n r L)
    h2

theorem den_mksT (n : Tm G .nat) (L : Tm G (.list (.list .nat))) (r : Env G) :
    den (mksT n L) r = Found.Pnp2897.mks 0 (den n r) (den L r) := lrec_mks n r (den L r)

/-- the words written one after the other. -/
def catRT (ws : Tm G (.list (.list .bool))) (t : Tm G (.list .bool)) : Tm G (.list .bool) :=
  .listrec ws t (appT (encWT (.var (.s .z))) (.var .z))

theorem lrec_catR (r : Env G) (t : List Bool) : forall ws : List (List Bool),
    lrec t (fun a tl acc => den (G := .list .bool :: .list .bool :: .list (.list .bool) :: G) (appT (encWT (.var (.s .z))) (.var .z))
      (Env.cons (t := .list .bool) acc (Env.cons (t := .list .bool) a (Env.cons (t := .list (.list .bool)) tl r)))) ws = catR ws t
  | [] => rfl
  | w :: ws =>
    have h1 : den (G := .list .bool :: .list .bool :: .list (.list .bool) :: G) (appT (encWT (.var (.s .z))) (.var .z))
        (Env.cons (t := .list .bool) (lrec t (fun a tl acc => den (G := .list .bool :: .list .bool :: .list (.list .bool) :: G) (appT (encWT (.var (.s .z))) (.var .z)) (Env.cons (t := .list .bool) acc (Env.cons (t := .list .bool) a (Env.cons (t := .list (.list .bool)) tl r)))) ws) (Env.cons (t := .list .bool) w (Env.cons (t := .list (.list .bool)) ws r))) = List.append (encW w) (catR ws t) :=
      (den_app _ _ _).trans (congr (congrArg List.append (den_encWT _ _)) (lrec_catR r t ws))
    h1

theorem den_catRT (ws : Tm G (.list (.list .bool))) (t : Tm G (.list .bool)) (r : Env G) :
    den (catRT ws t) r = catR (den ws r) (den t r) := lrec_catR r (den t r) (den ws r)

/-- the table register for one block. -/
def tbl1T (B : Tm G (.list (.list .bool))) : Tm G (.list .bool) :=
  .cons .tt (catRT B (.cons .ff (.cons .tt (.cons .ff .nil))))

theorem den_tbl1T (B : Tm G (.list (.list .bool))) (r : Env G) : den (tbl1T B) r = Found.Pnp2899.tblM [den B r] [] :=
  congrArg (List.cons true) (den_catRT _ _ r)

theorem revN_app : forall (l a : List Nat), Found.Pnp2928.revN l a = revS l ++ a
  | [], _ => rfl
  | m :: l, a => (revN_app l (m :: a)).trans (Found.Pnp2996.appG_assoc (revS l) [m] a).symm

theorem revN_nil (l : List Nat) : Found.Pnp2928.revN l [] = revS l := (revN_app l []).trans (Found.Pnp2996.appG_nil (revS l))

theorem den_revNT (l : Tm G (.list .nat)) (r : Env G) : den (revT l) r = Found.Pnp2928.revN (den l r) [] :=
  (den_rev l r).trans (revN_nil (den l r)).symm

end Found.Pnp3357

#print axioms Found.Pnp3357.den_vfT
#print axioms Found.Pnp3357.lrec_mks
#print axioms Found.Pnp3357.den_mksT
#print axioms Found.Pnp3357.lrec_catR
#print axioms Found.Pnp3357.den_catRT
#print axioms Found.Pnp3357.den_tbl1T
#print axioms Found.Pnp3357.revN_app
#print axioms Found.Pnp3357.revN_nil
#print axioms Found.Pnp3357.den_revNT
