/-
  T330 piece 2996. found/Pnp2996 -- cell 3, step C3-7 (s3, TL5k): the insertion step of window 4 as TL terms.
  memT is membership (window 4's memB, den_mem); maskT builds the mask [memB 0 ms, ..., memB (k-1) ms] of window 4's
  maskOf by a natrec that collects it backwards and a reverse (den_mask); zerosT, zlT and indT have the meanings
  zerosOf, zl and indL; insT L k folds the indicator lists of all masks onto zl k, so its meaning is the leaf list of
  window 4's insL L k (den_ins).
    * w2, revG, revG_app, revG_revG, vf_snoc, memT, maskT, zerosT, zlT, indT, insT, den_mem, lrec_mem, nrec_mask, den_mask,
      lrec_zeros, den_zeros, den_zl, lrec_ind, den_ind, lrec_ins, den_ins, agree_w2, appG_assoc, appG_nil.
  CIC dependence: none.
-/
import found.Pnp2995
namespace Found.Pnp2996
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986
open Found.Pnp2987
open Found.Pnp2988
open Found.Pnp2989
open Found.Pnp2992
open Found.Pnp2995
open LibAccZetaTree (BT Full zeta zeroT incAt insL maskOf)

/-- the shift under the two new variables of a natrec step. -/
def w2 {G : List Ty} (a b : Ty) : Rn G (a :: b :: G) := fun v => .s (.s v)

theorem agree_w2 {G : List Ty} (a b : Ty) (r : Env G) (x : Ty.D a) (y : Ty.D b) :
    Agree (w2 a b) r (Env.cons x (Env.cons y r)) := fun _ _ => rfl

theorem appG_assoc {A : Type} : forall (a b c : List A), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | x :: a, b, c => congrArg (List.cons x) (appG_assoc a b c)

theorem appG_nil {A : Type} : forall a : List A, a ++ [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (appG_nil a)

theorem revG_app {A : Type} : forall (a b : List A), revS (a ++ b) = revS b ++ revS a
  | [], b => (appG_nil (revS b)).symm
  | x :: a, b => by
    show revS (a ++ b) ++ [x] = revS b ++ (revS a ++ [x])
    rw [revG_app a b, appG_assoc]

theorem revG_revG {A : Type} : forall a : List A, revS (revS a) = a
  | [] => rfl
  | x :: a => by
    show revS (revS a ++ [x]) = x :: a
    rw [revG_app, revG_revG a]
    rfl

theorem vf_snoc (y : Nat -> Bool) : forall (k i : Nat), LibAccLayerC.varsFrom y i (k + 1) = LibAccLayerC.varsFrom y i k ++ [y (i + k)]
  | 0, _ => rfl
  | k + 1, i => by
    show y i :: LibAccLayerC.varsFrom y (i + 1) (k + 1) = y i :: (LibAccLayerC.varsFrom y (i + 1) k ++ [y (i + (k + 1))])
    rw [vf_snoc y k (i + 1), Found.Pnp2991.succ_add']

section
variable {G : List Ty}

def memT (j : Tm G .nat) (ms : Tm G (.list .nat)) : Tm G .bool :=
  .listrec ms .ff (orT (beqT (ren j (w3 .bool .nat (.list .nat))) (.var (.s .z))) (.var .z))

def maskT (ms : Tm G (.list .nat)) (k : Tm G .nat) : Tm G (.list .bool) :=
  revT (.natrec k .nil (.cons (memT (.var (.s .z)) (ren ms (w2 (.list .bool) .nat))) (.var .z)))

def zerosT (l : Tm G (.list .nat)) : Tm G (.list .nat) := .listrec l .nil (.cons .zero (.var .z))

def zlT (k : Tm G .nat) : Tm G (.list .nat) := .natrec k (.cons .zero .nil) (appT (.var .z) (.var .z))

def indT (q : Tm G (.list .bool)) : Tm G (.list .nat) :=
  .listrec q (.cons (.succ .zero) .nil) (.ite (.var (.s .z)) (appT (zerosT (.var .z)) (.var .z)) (appT (.var .z) (zerosT (.var .z))))

def insT (L : Tm G (.list (.list .nat))) (k : Tm G .nat) : Tm G (.list .nat) :=
  .listrec L (zlT k) (zipT (.var .z) (indT (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))))))

theorem lrec_mem (j : Nat) : forall ms : List Nat,
    lrec false (fun x _ acc => (Nat.beq j x || acc)) ms = LibAccPrimeList.memB j ms
  | [] => rfl
  | x :: ms => by
    show (Nat.beq j x || lrec false (fun x _ acc => (Nat.beq j x || acc)) ms) = (Nat.beq j x || LibAccPrimeList.memB j ms)
    rw [lrec_mem j ms]

theorem den_mem (j : Tm G .nat) (ms : Tm G (.list .nat)) (r : Env G) :
    den (memT j ms) r = LibAccPrimeList.memB (den j r) (den ms r) := by
  have hs : forall (x : Nat) (tl : List Nat) (acc : Bool),
      den (orT (beqT (ren j (w3 .bool .nat (.list .nat))) (.var (.s .z))) (.var .z))
        (Env.cons (t := Ty.bool) acc (Env.cons (t := Ty.nat) x (Env.cons (t := Ty.list Ty.nat) tl r)))
      = (Nat.beq (den j r) x || acc) := by
    intro x tl acc
    rw [den_or, den_beq, den_ren j _ r _ (agree_w3 Ty.bool Ty.nat (Ty.list Ty.nat) r acc x tl)]
    rfl
  exact (lrec_congr _ _ _ hs _).trans (lrec_mem (den j r) (den ms r))

theorem nrec_mask (ms : List Nat) : forall k : Nat,
    nrec ([] : List Bool) (fun i acc => LibAccPrimeList.memB i ms :: acc) k = revS (maskOf ms k)
  | 0 => rfl
  | k + 1 => by
    show LibAccPrimeList.memB k ms :: nrec [] (fun i acc => LibAccPrimeList.memB i ms :: acc) k
      = revS (LibAccLayerC.varsFrom (fun j => LibAccPrimeList.memB j ms) 0 (k + 1))
    rw [vf_snoc, revG_app, nrec_mask ms k, Nat.zero_add]
    rfl

theorem den_mask (ms : Tm G (.list .nat)) (k : Tm G .nat) (r : Env G) : den (maskT ms k) r = maskOf (den ms r) (den k r) := by
  have hs : forall (i : Nat) (acc : List Bool),
      den (.cons (memT (.var (.s .z)) (ren ms (w2 (.list .bool) .nat))) (.var .z))
        (Env.cons (t := Ty.list Ty.bool) acc (Env.cons (t := Ty.nat) i r))
      = LibAccPrimeList.memB i (den ms r) :: acc := by
    intro i acc
    show den (memT (.var (.s .z)) (ren ms (w2 (.list .bool) .nat))) _ :: acc = _
    rw [den_mem, den_ren ms _ r _ (agree_w2 (Ty.list Ty.bool) Ty.nat r acc i)]
    rfl
  show den (revT _) r = _
  rw [den_rev]
  have e := nrec_congr ([] : List Bool) _ _ hs (den k r)
  exact (congrArg revS (e.trans (nrec_mask (den ms r) (den k r)))).trans (revG_revG _)

theorem lrec_zeros : forall u : List Nat, lrec [] (fun _ _ acc => 0 :: acc) u = zerosOf u
  | [] => rfl
  | _ :: u => congrArg (List.cons 0) (lrec_zeros u)

theorem den_zeros (l : Tm G (.list .nat)) (r : Env G) : den (zerosT l) r = zerosOf (den l r) := lrec_zeros (den l r)

theorem den_zl (k : Tm G .nat) (r : Env G) : den (zlT k) r = zl (den k r) := by
  have hs : forall (i : Nat) (acc : List Nat),
      den (appT (G := Ty.list Ty.nat :: Ty.nat :: G) (.var .z) (.var .z)) (Env.cons acc (Env.cons i r)) = acc ++ acc :=
    fun _ _ => den_app _ _ _
  have e := nrec_congr ([0] : List Nat) _ _ hs (den k r)
  refine e.trans ?_
  generalize den k r = K
  induction K with
  | zero => rfl
  | succ K ih =>
    show nrec [0] (fun _ acc => acc ++ acc) K ++ nrec [0] (fun _ acc => acc ++ acc) K = zl K ++ zl K
    rw [ih]

theorem lrec_ind : forall u : List Bool,
    lrec [1] (fun b _ acc => bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b) u = indL u
  | [] => rfl
  | b :: u => by
    show bite (zerosOf (lrec [1] (fun b _ acc => bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b) u)
        ++ lrec [1] (fun b _ acc => bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b) u)
      (lrec [1] (fun b _ acc => bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b) u
        ++ zerosOf (lrec [1] (fun b _ acc => bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b) u)) b = indL (b :: u)
    rw [lrec_ind u]
    cases b <;> rfl

theorem den_ind (q : Tm G (.list .bool)) (r : Env G) : den (indT q) r = indL (den q r) := by
  have hs : forall (b : Bool) (tl : List Bool) (acc : List Nat),
      den (G := Ty.list Ty.nat :: Ty.bool :: Ty.list Ty.bool :: G)
        (.ite (.var (.s .z)) (appT (zerosT (.var .z)) (.var .z)) (appT (.var .z) (zerosT (.var .z))))
        (Env.cons acc (Env.cons b (Env.cons tl r)))
      = bite (zerosOf acc ++ acc) (acc ++ zerosOf acc) b := by
    intro b tl acc
    show bite (den (appT (zerosT (.var .z)) (.var .z)) _) (den (appT (.var .z) (zerosT (.var .z))) _) b = _
    rw [den_app, den_app, den_zeros]
    rfl
  exact (lrec_congr ([1] : List Nat) _ _ hs (den q r)).trans (lrec_ind (den q r))

theorem lrec_ins (K : Nat) : forall u : List (List Nat),
    lrec (zl K) (fun ms _ acc => zipS acc (indL (maskOf ms K))) u = insLL u K
  | [] => rfl
  | ms :: u => congrArg (fun z => zipS z (indL (maskOf ms K))) (lrec_ins K u)

/-- **the meaning of the insertion step.** -/
theorem den_ins (L : Tm G (.list (.list .nat))) (k : Tm G .nat) (r : Env G) :
    den (insT L k) r = insLL (den L r) (den k r) := by
  have hs : forall (ms : List Nat) (tl : List (List Nat)) (acc : List Nat),
      den (zipT (.var .z) (indT (maskT (.var (.s .z)) (ren k (w3 (.list .nat) (.list .nat) (.list (.list .nat)))))))
        (Env.cons (t := Ty.list Ty.nat) acc (Env.cons (t := Ty.list Ty.nat) ms (Env.cons (t := Ty.list (Ty.list Ty.nat)) tl r)))
      = zipS acc (indL (maskOf ms (den k r))) := by
    intro ms tl acc
    rw [den_zip, den_ind, den_mask, den_ren k _ r _ (agree_w3 (Ty.list Ty.nat) (Ty.list Ty.nat) (Ty.list (Ty.list Ty.nat)) r acc ms tl)]
    rfl
  refine (lrec_congr _ _ _ hs (den L r)).trans ?_
  show lrec (den (zlT k) r) _ (den L r) = _
  rw [den_zl]
  exact lrec_ins (den k r) (den L r)

end

end Found.Pnp2996

#print axioms Found.Pnp2996.agree_w2
#print axioms Found.Pnp2996.appG_assoc
#print axioms Found.Pnp2996.appG_nil
#print axioms Found.Pnp2996.revG_app
#print axioms Found.Pnp2996.revG_revG
#print axioms Found.Pnp2996.vf_snoc
#print axioms Found.Pnp2996.lrec_mem
#print axioms Found.Pnp2996.den_mem
#print axioms Found.Pnp2996.nrec_mask
#print axioms Found.Pnp2996.den_mask
#print axioms Found.Pnp2996.lrec_zeros
#print axioms Found.Pnp2996.den_zeros
#print axioms Found.Pnp2996.den_zl
#print axioms Found.Pnp2996.lrec_ind
#print axioms Found.Pnp2996.den_ind
#print axioms Found.Pnp2996.lrec_ins
#print axioms Found.Pnp2996.den_ins
