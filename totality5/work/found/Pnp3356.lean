/-
  T330 piece 3356. found/Pnp3356 -- chain 3, step 18t-11h-20c: the level list of window 4's decider and its bit code as
  TL terms.
  The register x50 of dec_satDecQ (Pnp3295) holds encL W (levsOf W p Ms) r (Pnp2928, Pnp2934): for each modulus M of
  the list, after p, the three words wd W M, wd W (p (M - 1)), wd W (dv 2 M + 1), written with encW and negations.
  encWT and repT are list and natural recursions (den_encWT, den_repT). levsOf carries the previous modulus; it is
  computed by a list recursion whose value on M :: Ms is levsOf W M Ms (tlv, den_tlvT), and levsOfT puts the first
  level in front (den_levsOfT). encLT is a list recursion over the levels with the tail r at the end (den_encLT).
    * encWT, den_encWT, repT, den_repT, levV, levT, den_levT, tlv, tlvS, step_tlv, tlvT, lrec_tlv, den_tlvT, levsOfT, den_levsOfT, app5, encLS, step_encL, encLT, lrec_encL, den_encLT, bitT, den_bitT.
  CIC dependence: none.
-/
import found.Pnp3355
import found.Pnp2928
import found.Pnp3152
namespace Found.Pnp3356
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (subT den_sub)
open Found.Pnp2989 (appT den_app)
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3355 (mdvT den_mdvT wdT den_wdT notLT den_notLT)
open Found.Pnp2928 (Lev encL)
open Found.Pnp2934 (wd levsOf)
open Found.Pnp2876 (encW)
open Found.Pnp2869 (rep)
open Found.Pnp3152 (w1 den_w1)

variable {G : List Ty}

abbrev lvTy : Ty := .prod (.list .bool) (.prod (.list .bool) (.list .bool))

/-- encW as a list recursion. -/
def encWT (l : Tm G (.list .bool)) : Tm G (.list .bool) :=
  .listrec l (.cons .ff (.cons .ff .nil)) (.cons .tt (.cons (.var (.s .z)) (.var .z)))

theorem lrec_encW (r : Env G) : forall l : List Bool,
    lrec [false, false] (fun a tl acc => den (G := .list .bool :: .bool :: .list .bool :: G) (.cons .tt (.cons (.var (.s .z)) (.var .z)))
      (Env.cons (t := .list .bool) acc (Env.cons (t := .bool) a (Env.cons (t := .list .bool) tl r)))) l = encW l
  | [] => rfl
  | b :: l => congrArg (fun t => true :: b :: t) (lrec_encW r l)

theorem den_encWT (l : Tm G (.list .bool)) (r : Env G) : den (encWT l) r = encW (den l r) := lrec_encW r (den l r)

/-- a constant bit. -/
def bitT (b : Bool) : Tm G .bool := cond b .tt .ff

theorem den_bitT (b : Bool) (r : Env G) : den (bitT b) r = b := by cases b <;> rfl

/-- k copies of a bit. -/
def repT (k : Tm G .nat) (b : Bool) : Tm G (.list .bool) := .natrec k .nil (.cons (bitT b) (.var .z))

theorem nrec_rep (r : Env G) (b : Bool) : forall k : Nat,
    nrec ([] : List Bool) (fun i acc => den (G := .list .bool :: .nat :: G) (.cons (bitT b) (.var .z))
      (Env.cons (t := .list .bool) acc (Env.cons (t := .nat) i r))) k = Found.Pnp2869.rep k b
  | 0 => rfl
  | k + 1 => congr (congrArg List.cons (den_bitT b _)) (nrec_rep r b k)

theorem den_repT (k : Tm G .nat) (b : Bool) (r : Env G) : den (repT k b) r = Found.Pnp2869.rep (den k r) b := nrec_rep r b (den k r)

/-- one level for the previous modulus p and the modulus M. -/
def levT (W p M : Tm G .nat) : Tm G lvTy :=
  .pair (wdT W M) (.pair (wdT W (mulT p (subT M (.succ .zero)))) (wdT W (.succ (.snd (mdvT M)))))

/-- the value of one level. -/
def levV (W p M : Nat) : Lev := (wd W M, wd W (Nat.mul p (Nat.sub M 1)), wd W (LibMod.dv 2 M + 1))

theorem den_levT (W p M : Tm G .nat) (r : Env G) :
    den (levT W p M) r = levV (den W r) (den p r) (den M r) := by
  show (den (wdT W M) r, den (wdT W (mulT p (subT M (.succ .zero)))) r, den (wdT W (.succ (.snd (mdvT M)))) r) = _
  rw [den_wdT, den_wdT, den_wdT, den_mulT, den_sub]
  show (_, wd _ (Nat.mul (den p r) (Nat.sub (den M r) 1)), wd _ (Nat.succ (den (mdvT M) r).2)) = _
  rw [den_mdvT]
  rfl

/-- the value on M :: Ms is levsOf W M Ms. -/
def tlv (W : Nat) : List Nat -> List Lev
  | [] => []
  | M :: Ms => levsOf W M Ms

/-- the step of the level recursion. -/
def tlvS (W : Tm G .nat) : Tm (.list lvTy :: .nat :: .list .nat :: G) (.list lvTy) :=
  .listcase (.var (.s (.s .z))) .nil
    (.cons (levT (w1 (w1 (w1 (w1 (w1 W))))) (.var (.s (.s (.s .z)))) (.var .z)) (.var (.s (.s .z))))

def tlvT (W : Tm G .nat) (Ms : Tm G (.list .nat)) : Tm G (.list lvTy) := .listrec Ms .nil (tlvS W)

theorem step_tlv (W : Tm G .nat) (r : Env G) (acc : List Lev) (M M2 : Nat) (Ms : List Nat) :
    den (tlvS W) (Env.cons (t := .list lvTy) acc (Env.cons (t := .nat) M (Env.cons (t := .list .nat) (M2 :: Ms) r))) = levV (den W r) M M2 :: acc := by
  have hW : den (w1 (w1 (w1 (w1 (w1 W))))) (Env.cons (t := .nat) M2 (Env.cons (t := .list .nat) Ms (Env.cons (t := .list lvTy) acc
      (Env.cons (t := .nat) M (Env.cons (t := .list .nat) (M2 :: Ms) r))))) = den W r :=
    (den_w1 _ _ _).trans ((den_w1 _ _ _).trans ((den_w1 _ _ _).trans ((den_w1 _ _ _).trans (den_w1 _ _ _))))
  have h1 : den (levT (w1 (w1 (w1 (w1 (w1 W))))) (.var (.s (.s (.s .z)))) (.var .z)) (Env.cons (t := .nat) M2 (Env.cons (t := .list .nat) Ms
      (Env.cons (t := .list lvTy) acc (Env.cons (t := .nat) M (Env.cons (t := .list .nat) (M2 :: Ms) r))))) = levV (den W r) M M2 :=
    (den_levT _ _ _ _).trans (congrArg (fun w => levV w M M2) hW)
  exact congrArg (fun x => x :: acc) h1

theorem lrec_tlv (W : Tm G .nat) (r : Env G) : forall Ms : List Nat,
    lrec ([] : List Lev) (fun a tl acc => den (tlvS W) (Env.cons (t := .list lvTy) acc (Env.cons (t := .nat) a (Env.cons (t := .list .nat) tl r)))) Ms
      = tlv (den W r) Ms
  | [] => rfl
  | _ :: [] => rfl
  | M :: M2 :: Ms =>
    (step_tlv W r (lrec ([] : List Lev) (fun a tl acc => den (tlvS W) (Env.cons (t := .list lvTy) acc (Env.cons (t := .nat) a (Env.cons (t := .list .nat) tl r)))) (M2 :: Ms)) M M2 Ms).trans (congrArg (List.cons (levV (den W r) M M2)) (lrec_tlv W r (M2 :: Ms)))

theorem den_tlvT (W : Tm G .nat) (Ms : Tm G (.list .nat)) (r : Env G) : den (tlvT W Ms) r = tlv (den W r) (den Ms r) :=
  lrec_tlv W r (den Ms r)

/-- the levels levsOf W p Ms. -/
def levsOfT (W p : Tm G .nat) (Ms : Tm G (.list .nat)) : Tm G (.list lvTy) :=
  .listcase Ms .nil (.cons (levT (w1 (w1 W)) (w1 (w1 p)) (.var .z)) (tlvT (w1 (w1 W)) (.cons (.var .z) (.var (.s .z)))))

theorem den_levsOfT (W p : Tm G .nat) (Ms : Tm G (.list .nat)) (r : Env G) :
    den (levsOfT W p Ms) r = levsOf (den W r) (den p r) (den Ms r) := by
  show lcase [] (fun a tl => den (G := .nat :: .list .nat :: G) (.cons (levT (w1 (w1 W)) (w1 (w1 p)) (.var .z)) (tlvT (w1 (w1 W)) (.cons (.var .z) (.var (.s .z)))))
    (Env.cons (t := .nat) a (Env.cons (t := .list .nat) tl r))) (den Ms r) = _
  cases den Ms r with
  | nil => rfl
  | cons M Ms' =>
    have hW : den (w1 (w1 W)) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r)) = den W r := (den_w1 _ _ _).trans (den_w1 _ _ _)
    have hp : den (w1 (w1 p)) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r)) = den p r := (den_w1 _ _ _).trans (den_w1 _ _ _)
    have h1 : den (levT (w1 (w1 W)) (w1 (w1 p)) (.var .z)) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r)) = levV (den W r) (den p r) M :=
      (den_levT _ _ _ _).trans ((congrArg (fun w => levV w (den (w1 (w1 p)) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r))) M) hW).trans (congrArg (fun q => levV (den W r) q M) hp))
    have h2 : den (tlvT (w1 (w1 W)) (.cons (.var .z) (.var (.s .z)))) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r)) = tlv (den W r) (M :: Ms') :=
      (den_tlvT _ _ _).trans (congrArg (fun w => tlv w (M :: Ms')) hW)
    have h3 : (den (levT (w1 (w1 W)) (w1 (w1 p)) (.var .z)) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r)) ::
        den (tlvT (w1 (w1 W)) (.cons (.var .z) (.var (.s .z)))) (Env.cons (t := .nat) M (Env.cons (t := .list .nat) Ms' r))) =
        levV (den W r) (den p r) M :: tlv (den W r) (M :: Ms') := congr (congrArg List.cons h1) h2
    exact h3

theorem app5 {H : List Ty} (A1 A2 A3 A4 A5 A6 : Tm H (.list .bool)) (e : Env H) :
    den (appT A1 (appT A2 (appT A3 (appT A4 (appT A5 A6))))) e =
      List.append (den A1 e) (List.append (den A2 e) (List.append (den A3 e) (List.append (den A4 e) (List.append (den A5 e) (den A6 e))))) :=
  (den_app _ _ _).trans (congrArg (List.append (den A1 e)) ((den_app _ _ _).trans (congrArg (List.append (den A2 e))
    ((den_app _ _ _).trans (congrArg (List.append (den A3 e)) ((den_app _ _ _).trans (congrArg (List.append (den A4 e)) (den_app _ _ _))))))))

/-- the step of the level code. -/
def encLS (W : Tm G .nat) : Tm (.list .bool :: lvTy :: .list lvTy :: G) (.list .bool) :=
  appT (encWT (notLT (.fst (.var (.s .z)))))
    (appT (encWT (.fst (.snd (.var (.s .z)))))
      (appT (encWT (repT (.succ (w1 (w1 (w1 W)))) false))
        (appT (encWT (notLT (.snd (.snd (.var (.s .z))))))
          (appT (encWT (.fst (.var (.s .z)))) (.var .z)))))

def encLT (W : Tm G .nat) (Ls : Tm G (.list lvTy)) (t : Tm G (.list .bool)) : Tm G (.list .bool) := .listrec Ls t (encLS W)

theorem step_encL (W : Tm G .nat) (r : Env G) (acc : List Bool) (L : Lev) (Ls : List Lev) :
    den (encLS W) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r))) =
      List.append (encW (Found.Pnp2917.notL L.1)) (List.append (encW L.2.1)
        (List.append (encW (rep (Nat.succ (den W r)) false)) (List.append (encW (Found.Pnp2917.notL L.2.2)) (List.append (encW L.1) acc)))) := by
  have hW : den (w1 (w1 (w1 W))) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r))) = den W r :=
    (den_w1 _ _ _).trans ((den_w1 _ _ _).trans (den_w1 _ _ _))
  have hr : den (encWT (repT (.succ (w1 (w1 (w1 W)))) false)) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r)))
      = encW (rep (Nat.succ (den W r)) false) :=
    (den_encWT _ _).trans (congrArg encW ((den_repT _ _ _).trans (congrArg (fun k => rep (Nat.succ k) false) hW)))
  have h1 : den (encWT (notLT (.fst (.var (.s .z))))) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r)))
      = encW (Found.Pnp2917.notL L.1) := (den_encWT _ _).trans (congrArg encW (den_notLT _ _))
  have h4 : den (encWT (notLT (.snd (.snd (.var (.s .z)))))) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r)))
      = encW (Found.Pnp2917.notL L.2.2) := (den_encWT _ _).trans (congrArg encW (den_notLT _ _))
  have h2 : den (encWT (.fst (.snd (.var (.s .z))))) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r)))
      = encW L.2.1 := den_encWT _ _
  have h5 : den (encWT (.fst (.var (.s .z)))) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) L (Env.cons (t := .list lvTy) Ls r)))
      = encW L.1 := den_encWT _ _
  exact (app5 _ _ _ _ _ _ _).trans (congr (congrArg List.append h1) (congr (congrArg List.append h2) (congr (congrArg List.append hr)
    (congr (congrArg List.append h4) (congrArg (fun y => List.append y acc) h5)))))

theorem lrec_encL (W : Tm G .nat) (r : Env G) (t : List Bool) : forall Ls : List Lev,
    lrec t (fun a tl acc => den (encLS W) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) a (Env.cons (t := .list lvTy) tl r)))) Ls
      = encL (den W r) Ls t
  | [] => rfl
  | L :: Ls =>
    (step_encL W r (lrec t (fun a tl acc => den (encLS W) (Env.cons (t := .list .bool) acc (Env.cons (t := lvTy) a (Env.cons (t := .list lvTy) tl r)))) Ls) L Ls).trans (congrArg (fun x => List.append (encW (Found.Pnp2917.notL L.1)) (List.append (encW L.2.1)
      (List.append (encW (rep (Nat.succ (den W r)) false)) (List.append (encW (Found.Pnp2917.notL L.2.2)) (List.append (encW L.1) x))))) (lrec_encL W r t Ls))

theorem den_encLT (W : Tm G .nat) (Ls : Tm G (.list lvTy)) (t : Tm G (.list .bool)) (r : Env G) :
    den (encLT W Ls t) r = encL (den W r) (den Ls r) (den t r) := lrec_encL W r (den t r) (den Ls r)

end Found.Pnp3356

#print axioms Found.Pnp3356.lrec_encW
#print axioms Found.Pnp3356.den_encWT
#print axioms Found.Pnp3356.den_bitT
#print axioms Found.Pnp3356.nrec_rep
#print axioms Found.Pnp3356.den_repT
#print axioms Found.Pnp3356.den_levT
#print axioms Found.Pnp3356.step_tlv
#print axioms Found.Pnp3356.lrec_tlv
#print axioms Found.Pnp3356.den_tlvT
#print axioms Found.Pnp3356.den_levsOfT
#print axioms Found.Pnp3356.app5
#print axioms Found.Pnp3356.step_encL
#print axioms Found.Pnp3356.lrec_encL
#print axioms Found.Pnp3356.den_encLT
