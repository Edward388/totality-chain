/-
  T330 piece 3057. found/Pnp3057 -- chain 3, step C3-7 s4 (TLA9f-3, route R2): scalar multiples of coefficient
  vectors mod p as TL terms. scalT l c multiplies every entry of l by c, carrying c in its state like mapMT of Pnp3055
  (den_scalT); smulPT l c p then reduces mod p (den_smulPT). This is the inner step of polynomial multiplication in
  F_p[x]/(g) (Horner: acc x + c b).
    * mulL, len_mulL, lrec_mulL, scalT, den_scalT, smulPT, den_smulPT.
  CIC dependence: none.
-/
import found.Pnp3055
namespace Found.Pnp3057
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3048 (mulT den_mulT)
open Found.Pnp3055 (mapMT den_mapMT mapMod mapMd mapMod_md lrec_congr)

def mulL (c : Nat) : List Nat -> List Nat
  | [] => []
  | x :: l => Nat.mul x c :: mulL c l

theorem len_mulL (c : Nat) : forall l : List Nat, (mulL c l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_mulL c l)

theorem lrec_mulL (c : Nat) : forall l : List Nat,
    lrec (([] : List Nat), c) (fun a _ s => (Nat.mul a s.2 :: s.1, s.2)) l = (mulL c l, c)
  | [] => rfl
  | a :: l => by
    show (Nat.mul a (lrec (([] : List Nat), c) (fun a _ s => (Nat.mul a s.2 :: s.1, s.2)) l).2 ::
        (lrec (([] : List Nat), c) (fun a _ s => (Nat.mul a s.2 :: s.1, s.2)) l).1,
        (lrec (([] : List Nat), c) (fun a _ s => (Nat.mul a s.2 :: s.1, s.2)) l).2) = _
    rw [lrec_mulL c l]
    rfl

section
variable {G : List Ty}

/-- multiply every entry by c. -/
def scalT (l : Tm G (.list .nat)) (c : Tm G .nat) : Tm G (.list .nat) :=
  .fst (.listrec l (.pair .nil c)
    (.pair (.cons (mulT (G := Found.Pnp3055.GL G) (.var (.s .z)) (.snd (.var .z))) (.fst (.var .z))) (.snd (.var .z))))

theorem den_scalT (l : Tm G (.list .nat)) (c : Tm G .nat) (r : Env G) :
    den (scalT l c) r = mulL (den c r) (den l r) :=
  congrArg Prod.fst ((lrec_congr (A := List Nat × Nat) (B := Nat) ((([] : List Nat), den c r)) _
    (fun a _ s => (Nat.mul a s.2 :: s.1, s.2))
    (fun a tl s => congrArg (fun x : Nat => (x :: s.1, s.2))
      (den_mulT (G := Found.Pnp3055.GL G) (.var (.s .z)) (.snd (.var .z))
        (.cons (t := .prod (.list .nat) .nat) s (.cons (t := .nat) a (.cons (t := .list .nat) tl r)))))
    (den l r)).trans (lrec_mulL (den c r) (den l r)))

/-- the scalar multiple mod p. -/
def smulPT (l : Tm G (.list .nat)) (c p : Tm G .nat) : Tm G (.list .nat) := mapMT (scalT l c) p

theorem den_smulPT (l : Tm G (.list .nat)) (c p : Tm G .nat) (r : Env G) (hp : Nat.lt 0 (den p r)) :
    den (smulPT l c p) r = mapMd (den p r) (mulL (den c r) (den l r)) :=
  ((den_mapMT (scalT l c) p r).trans (congrArg (mapMod (den p r)) (den_scalT l c r))).trans (mapMod_md (den p r) hp _)

end

end Found.Pnp3057

#print axioms Found.Pnp3057.len_mulL
#print axioms Found.Pnp3057.lrec_mulL
#print axioms Found.Pnp3057.den_scalT
#print axioms Found.Pnp3057.den_smulPT
