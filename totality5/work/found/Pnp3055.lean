/-
  T330 piece 3055. found/Pnp3055 -- chain 3, step C3-7 s4 (TLA9f-2, route R2): coefficient-wise reduction and addition
  of polynomials mod p as TL terms. mapMT l p reduces every entry of l mod p, carrying p in its state (den_mapMT);
  addPT a b p adds two coefficient vectors entrywise (zipT of Pnp2992) and reduces mod p (den_addPT). Field elements of
  F_p[x]/(g) are vectors of one fixed length, so the truncation of zipS does not matter.
    * mapMod, mstepL, lrec_mapMod, mapMT, den_mapMT, addPT, den_addPT, len_mapMod.
  CIC dependence: none.
-/
import found.Pnp3053
import found.Pnp2992
namespace Found.Pnp3055
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2989 (zipS)
open Found.Pnp2992 (zipT den_zip)
open Found.Pnp3053 (modT cnt mstep step_eq nrec_cnt cnt_md)
open LibMod (md)

def mapMod (p : Nat) : List Nat -> List Nat
  | [] => []
  | x :: l => cnt p x :: mapMod p l

/-- for p > 0 the entries are the remainders md p x. -/
def mapMd (p : Nat) : List Nat -> List Nat
  | [] => []
  | x :: l => md p x :: mapMd p l

theorem mapMod_md (p : Nat) (hp : Nat.lt 0 p) : forall l : List Nat, mapMod p l = mapMd p l
  | [] => rfl
  | x :: l => by
    show cnt p x :: mapMod p l = md p x :: mapMd p l
    rw [cnt_md p hp x, mapMod_md p hp l]

theorem len_mapMod (p : Nat) : forall l : List Nat, (mapMod p l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mapMod p l)

theorem lrec_mapMod (p : Nat) : forall l : List Nat,
    lrec (([] : List Nat), p) (fun a _ s => (cnt s.2 a :: s.1, s.2)) l = (mapMod p l, p)
  | [] => rfl
  | a :: l => by
    show (cnt (lrec (([] : List Nat), p) (fun a _ s => (cnt s.2 a :: s.1, s.2)) l).2 a ::
        (lrec (([] : List Nat), p) (fun a _ s => (cnt s.2 a :: s.1, s.2)) l).1,
        (lrec (([] : List Nat), p) (fun a _ s => (cnt s.2 a :: s.1, s.2)) l).2) = _
    rw [lrec_mapMod p l]
    rfl

section
variable {G : List Ty}

abbrev GL (G : List Ty) : List Ty := Ty.prod (.list .nat) .nat :: .nat :: .list .nat :: G

/-- reduce every entry mod p. -/
def mapMT (l : Tm G (.list .nat)) (p : Tm G .nat) : Tm G (.list .nat) :=
  .fst (.listrec l (.pair .nil p)
    (.pair (.cons (modT (G := GL G) (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))))

theorem lrec_congr {A B : Type} (z : A) (f g : B -> List B -> A -> A) (h : forall a tl acc, f a tl acc = g a tl acc) :
    forall l, lrec z f l = lrec z g l
  | [] => rfl
  | a :: l => by
    show f a l (lrec z f l) = g a l (lrec z g l)
    rw [lrec_congr z f g h l]
    exact h a l _

theorem den_modC (a p : Tm G .nat) (r : Env G) : den (modT a p) r = cnt (den p r) (den a r) :=
  congrArg Prod.fst ((Found.Pnp2987.nrec_congr (A := Nat × Nat) ((0 : Nat), den p r) _
    (fun _ s => (mstep s.2 s.1, s.2)) (fun i s => step_eq i s r) (den a r)).trans (nrec_cnt (den p r) (den a r)))

theorem den_mapMT (l : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) :
    den (mapMT l p) r = mapMod (den p r) (den l r) :=
  congrArg Prod.fst ((lrec_congr (A := List Nat × Nat) (B := Nat) ((([] : List Nat), den p r)) _
    (fun a _ s => (cnt s.2 a :: s.1, s.2))
    (fun a tl s => congrArg (fun x : Nat => (x :: s.1, s.2))
      (den_modC (G := GL G) (.var (.s .z)) (.snd (.var .z))
        (.cons (t := .prod (.list .nat) .nat) s (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))))
    (den l r)).trans (lrec_mapMod (den p r) (den l r)))

/-- coefficient-wise sum mod p. -/
def addPT (a b : Tm G (.list .nat)) (p : Tm G .nat) : Tm G (.list .nat) := mapMT (zipT a b) p

theorem den_addPT (a b : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (hp : Nat.lt 0 (den p r)) :
    den (addPT a b p) r = mapMd (den p r) (zipS (den a r) (den b r)) :=
  ((den_mapMT (zipT a b) p r).trans (congrArg (mapMod (den p r)) (den_zip a b r))).trans (mapMod_md (den p r) hp _)

end

end Found.Pnp3055

#print axioms Found.Pnp3055.mapMod_md
#print axioms Found.Pnp3055.len_mapMod
#print axioms Found.Pnp3055.lrec_mapMod
#print axioms Found.Pnp3055.lrec_congr
#print axioms Found.Pnp3055.den_modC
#print axioms Found.Pnp3055.den_mapMT
#print axioms Found.Pnp3055.den_addPT
