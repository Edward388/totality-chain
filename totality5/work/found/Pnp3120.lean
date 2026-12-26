/-
  T330 piece 3120. found/Pnp3120 -- chain 3, step C3-7 s4 (TLA9f-13b, route R2): the remainder of monic division as a
  fold of multiplication by x. The remainder of divN (Pnp3116) by g ++ [1] is built from the top coefficient down:
  each step takes c :: R and subtracts (last of R) (g ++ [1]). This is x R mod g plus c in the lowest place, and
  x R mod g is xmulS of Pnp3059 with the negated coefficients ng = (q g_i mod q + 1), the reference value of the TL
  term xmulPT. remF folds this step (addC0 adds c at place 0); rem_divN: for nonempty g the remainder of divN is
  remF on the same list. Entrywise the two sides agree mod q + 1 (ent, by the md laws of lib/ModN).
    * ent, ent0, lastN_snoc, lastS_snoc, initS_snoc, redN_snoc, len_zerosN, len_redN, red_zip, addC0, step_eq, snoc_of, remF,
      rem_divN.
  CIC dependence: none.
-/
import found.Pnp3116
import found.Pnp3059
namespace Found.Pnp3120
set_option autoImplicit false
open LibMod (md md_add_r md_mul_r md_mul_l pos)
open Found.Pnp3116 (addN mulN negN lastN redN zerosN divN)
open Found.Pnp3055 (mapMd)
open Found.Pnp3057 (mulL)
open Found.Pnp2989 (zipS revS)
open Found.Pnp2992 (revS_app revS_revS)
open Found.Pnp3059 (xmulS lastS initS)

theorem ent (q s t g : Nat) :
    md (q + 1) (s + md (q + 1) (q * md (q + 1) (t * g))) = md (q + 1) (s + md (q + 1) (g * q) * t) := by
  rw [md_mul_r (pos q) q (t * g), md_add_r (pos q) s (q * (t * g))]
  rw [← md_add_r (pos q) s (md (q + 1) (g * q) * t), md_mul_l (pos q) (g * q) t, md_add_r (pos q) s (g * q * t)]
  rw [show q * (t * g) = g * q * t by lib_nat]

theorem ent0 (q c t g : Nat) :
    md (q + 1) (c + md (q + 1) (q * md (q + 1) (t * g))) = md (q + 1) (c + md (q + 1) (0 + md (q + 1) (g * q) * t)) := by
  rw [ent q c t g, md_add_r (pos q) c (0 + md (q + 1) (g * q) * t), Nat.zero_add]

theorem lastN_snoc : forall (w : Nat) (a : List Nat) (x : Nat), lastN w (a ++ [x]) = x
  | _, [], _ => rfl
  | _, y :: a, x => lastN_snoc y a x

theorem lastS_snoc (a : List Nat) (x : Nat) : lastS (a ++ [x]) = x := by
  unfold lastS
  rw [revS_app]
  rfl

theorem initS_snoc (a : List Nat) (x : Nat) : initS (a ++ [x]) = a := by
  unfold initS
  rw [revS_app]
  exact revS_revS a

theorem redN_snoc (q t x : Nat) : forall (a g : List Nat), a.length = g.length -> redN q t (a ++ [x]) g = redN q t a g
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: a, _ :: g, h => congrArg (List.cons _) (redN_snoc q t x a g (Nat.succ.inj h))

theorem len_zerosN (q : Nat) : forall n : Nat, (zerosN q n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_zerosN q n)

theorem len_redN (q t : Nat) : forall (s g : List Nat), (redN q t s g).length = g.length
  | _ :: s, _ :: g => congrArg Nat.succ (len_redN q t s g)
  | [], _ :: g => congrArg Nat.succ (len_redN q t [] g)
  | [], [] => rfl
  | _ :: _, [] => rfl

theorem red_zip (q t : Nat) : forall (a g : List Nat), a.length = g.length ->
    redN q t a g = mapMd (q + 1) (zipS a (mulL t (mapMd (q + 1) (mulL q g))))
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | s :: a, g0 :: g, h => by
    show addN q s (negN q (mulN q t g0)) :: redN q t a g =
      md (q + 1) (s + md (q + 1) (g0 * q) * t) :: mapMd (q + 1) (zipS a (mulL t (mapMd (q + 1) (mulL q g))))
    rw [red_zip q t a g (Nat.succ.inj h)]
    exact congrArg (fun v => v :: mapMd (q + 1) (zipS a (mulL t (mapMd (q + 1) (mulL q g))))) (ent q s t g0)

/-- add c in the lowest place, mod p. -/
def addC0 (p c : Nat) : List Nat -> List Nat
  | [] => []
  | x :: l => md p (c + x) :: l

/-- **one division step** = x R mod g plus c in place 0. -/
theorem step_eq (q z c x g0 : Nat) (a g : List Nat) (h : a.length = g.length) :
    redN q (lastN z (c :: (a ++ [x]))) (c :: (a ++ [x])) (g0 :: g) =
      addC0 (q + 1) c (xmulS (q + 1) (mapMd (q + 1) (mulL q (g0 :: g))) (a ++ [x])) := by
  rw [show lastN z (c :: (a ++ [x])) = x from lastN_snoc z (c :: a) x]
  unfold xmulS
  rw [lastS_snoc, initS_snoc]
  show addN q c (negN q (mulN q x g0)) :: redN q x (a ++ [x]) g =
    md (q + 1) (c + md (q + 1) (0 + md (q + 1) (g0 * q) * x)) ::
      mapMd (q + 1) (zipS a (mulL x (mapMd (q + 1) (mulL q g))))
  rw [redN_snoc q x x a g h, red_zip q x a g h]
  exact congrArg (fun v => v :: mapMd (q + 1) (zipS a (mulL x (mapMd (q + 1) (mulL q g))))) (ent0 q c x g0)

theorem snoc_of : forall (y : Nat) (l : List Nat),
    Exists fun a : List Nat => Exists fun x : Nat => y :: l = a ++ [x] /\ a.length = l.length
  | y, [] => ⟨[], y, rfl, rfl⟩
  | y, z :: l =>
    match snoc_of z l with
    | ⟨a, x, e, ha⟩ => ⟨y :: a, x, congrArg (List.cons y) e, congrArg Nat.succ ha⟩

/-- the remainder by folding x R mod g + c from the top. -/
def remF (q : Nat) (ng : List Nat) (d : Nat) : List Nat -> List Nat
  | [] => zerosN q d
  | c :: l => addC0 (q + 1) c (xmulS (q + 1) ng (remF q ng d l))

/-- **the remainder of divN is the fold remF** (g nonempty). -/
theorem rem_divN (q g0 : Nat) (g : List Nat) : forall l : List Nat,
    (divN q (g0 :: g) l).2 = remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1) l
  | [] => rfl
  | c :: l => by
    have ih := rem_divN q g0 g l
    have hlen : (divN q (g0 :: g) l).2.length = g.length + 1 := by
      cases l with
      | nil => exact len_zerosN q (g.length + 1)
      | cons c' l' => exact len_redN q _ _ (g0 :: g)
    show redN q (lastN (md (q + 1) 0) (c :: (divN q (g0 :: g) l).2)) (c :: (divN q (g0 :: g) l).2) (g0 :: g) =
      addC0 (q + 1) c (xmulS (q + 1) (mapMd (q + 1) (mulL q (g0 :: g))) (remF q (mapMd (q + 1) (mulL q (g0 :: g))) (g.length + 1) l))
    rw [← ih]
    cases hR : (divN q (g0 :: g) l).2 with
    | nil =>
      rw [hR] at hlen
      exact Nat.noConfusion hlen
    | cons y l' =>
      rw [hR] at hlen
      match snoc_of y l' with
      | ⟨a, x, e, ha⟩ =>
        rw [e]
        exact step_eq q (md (q + 1) 0) c x g0 a g (ha.trans (Nat.succ.inj hlen))

end Found.Pnp3120

#print axioms Found.Pnp3120.ent
#print axioms Found.Pnp3120.ent0
#print axioms Found.Pnp3120.lastN_snoc
#print axioms Found.Pnp3120.lastS_snoc
#print axioms Found.Pnp3120.initS_snoc
#print axioms Found.Pnp3120.redN_snoc
#print axioms Found.Pnp3120.len_zerosN
#print axioms Found.Pnp3120.len_redN
#print axioms Found.Pnp3120.red_zip
#print axioms Found.Pnp3120.step_eq
#print axioms Found.Pnp3120.snoc_of
#print axioms Found.Pnp3120.rem_divN
