/-
  T330 piece 3134. found/Pnp3134 -- chain 3, step C3-7 s4 (TLA9f-16b, route R2): the polynomial product on values as
  a TL term. addRT a b is the ragged sum (entries of the longer list kept) by the reversal fold of Pnp2992 with the
  rest of b carried and appended at the end (den_addRT = addRS). On reduced lists (entries below p = q + 1) mapMd p
  of the ragged sum is addLN (red_addLN), so mulLT, a right fold over a carrying (r, p) whose step is
  mapMd p (addRS (mapMd p (r * x)) (md p 0 :: acc)), has the meaning mulLN q a r of Pnp3132 (den_mulLT).
    * addRS, addPre, restB, rstep, addRT, rfold, add_split, den_addRT, Red, red_mapMd, mapMd_red, red_addLN,
      mapMd_addRS, red_mulLN, scal_eq, mulLT, mul_run, den_mulLT.
  CIC dependence: none.
-/
import found.Pnp3132
import found.Pnp2992
import found.Pnp3057
namespace Found.Pnp3134
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2986 (addT den_add)
open Found.Pnp2989 (revT den_rev revS appT den_app)
open Found.Pnp2992 (lrec_snoc app_assoc' app_nil' revS_revS)
open Found.Pnp3053 (modT cnt cnt_md)
open Found.Pnp3055 (mapMT den_mapMT mapMod_md mapMd den_modC lrec_congr)
open Found.Pnp3057 (scalT den_scalT mulL)
open Found.Pnp3116 (addN mulN)
open Found.Pnp3132 (addLN scalN mulLN)
open LibMod (md)

/-- the ragged sum: entries of the longer list are kept. -/
def addRS : List Nat -> List Nat -> List Nat
  | [], r => r
  | a :: p, [] => a :: p
  | a :: p, b :: r => (a + b) :: addRS p r

def addPre : List Nat -> List Nat -> List Nat
  | [], _ => []
  | a :: p, [] => a :: addPre p []
  | a :: p, b :: r => (a + b) :: addPre p r

def restB : List Nat -> List Nat -> List Nat
  | [], r => r
  | _ :: _, [] => []
  | _ :: p, _ :: r => restB p r

theorem pre_nil : forall a : List Nat, addPre a [] = a
  | [] => rfl
  | x :: a => congrArg (List.cons x) (pre_nil a)

theorem rest_nil : forall a : List Nat, restB a [] = []
  | [] => rfl
  | _ :: _ => rfl

theorem add_split : forall a b : List Nat, addRS a b = addPre a b ++ restB a b
  | [], _ => rfl
  | x :: a, [] => by
    show x :: a = (x :: addPre a []) ++ []
    rw [pre_nil, app_nil']
  | x :: a, y :: b => by
    show (x + y) :: addRS a b = (x + y) :: (addPre a b ++ restB a b)
    rw [add_split a b]

/-- one fold step. -/
def rstep (x : Nat) (s : List Nat × List Nat) : List Nat × List Nat :=
  lcase ([], x :: s.2) (fun y ys => (ys, (x + y) :: s.2)) s.1

theorem rfold : forall (a b o : List Nat),
    lrec (b, o) (fun x _ acc => rstep x acc) (revS a) = (restB a b, revS (addPre a b) ++ o)
  | [], _, _ => rfl
  | x :: a, [], o => by
    show lrec (B := Nat) ([], o) (fun x _ acc => rstep x acc) (revS a ++ [x]) = ([], revS (x :: addPre a []) ++ o)
    rw [lrec_snoc]
    show lrec ([], x :: o) (fun x _ acc => rstep x acc) (revS a) = _
    rw [rfold a [] (x :: o), rest_nil]
    show ([], revS (addPre a []) ++ x :: o) = ([], (revS (addPre a []) ++ [x]) ++ o)
    rw [app_assoc']
    rfl
  | x :: a, y :: b, o => by
    show lrec (B := Nat) (y :: b, o) (fun x _ acc => rstep x acc) (revS a ++ [x]) = (restB a b, revS ((x + y) :: addPre a b) ++ o)
    rw [lrec_snoc]
    show lrec (b, (x + y) :: o) (fun x _ acc => rstep x acc) (revS a) = _
    rw [rfold a b ((x + y) :: o)]
    show (restB a b, revS (addPre a b) ++ (x + y) :: o) = (restB a b, (revS (addPre a b) ++ [x + y]) ++ o)
    rw [app_assoc']
    rfl

theorem add_fin (A B : List Nat) : List.append (revS (revS (addPre A B))) (restB A B) = addRS A B := by
  rw [revS_revS, add_split]
  rfl

section
variable {G : List Ty}

abbrev LN : Ty := .list .nat
abbrev SR : Ty := .prod LN LN

def stepRT : Tm (SR :: .nat :: LN :: G) SR :=
  .listcase (.fst (.var .z)) (.pair .nil (.cons (.var (.s .z)) (.snd (.var .z))))
    (.pair (.var (.s .z)) (.cons (addT (.var (.s (.s (.s .z)))) (.var .z)) (.snd (.var (.s (.s .z))))))

/-- the ragged sum as a TL term. -/
def addRT (a b : Tm G LN) : Tm G LN :=
  appT (revT (.snd (.listrec (revT a) (.pair b .nil) stepRT))) (.fst (.listrec (revT a) (.pair b .nil) stepRT))

theorem stepRT_val (r : Env G) (x : Nat) (tl : List Nat) (acc : List Nat × List Nat) :
    den (G := SR :: .nat :: LN :: G) stepRT (Env.cons acc (Env.cons x (Env.cons tl r))) = rstep x acc := by
  cases acc with
  | mk bs o =>
    cases bs with
    | nil => rfl
    | cons y ys =>
      show (ys, den (addT (G := Ty.nat :: LN :: SR :: .nat :: LN :: G) (.var (.s (.s (.s .z)))) (.var .z)) _ :: o) =
        (ys, (x + y) :: o)
      rw [den_add]
      rfl

theorem fold_val (a b : Tm G LN) (r : Env G) :
    den (.listrec (revT a) (.pair b .nil) stepRT) r = (restB (den a r) (den b r), revS (addPre (den a r) (den b r))) := by
  have e1 := lrec_congr (A := List Nat × List Nat) (B := Nat) (den b r, ([] : List Nat))
    (fun x tl acc => den (G := SR :: .nat :: LN :: G) stepRT (Env.cons acc (Env.cons x (Env.cons tl r))))
    (fun x _ acc => rstep x acc) (stepRT_val r) (den (revT a) r)
  have e2 := rfold (den a r) (den b r) []
  rw [app_nil'] at e2
  refine e1.trans ?_
  rw [den_rev]
  exact e2

/-- **the meaning of addRT.** -/
theorem den_addRT (a b : Tm G LN) (r : Env G) : den (addRT a b) r = addRS (den a r) (den b r) := by
  unfold addRT
  rw [den_app, den_rev]
  show List.append (revS (den (.listrec (revT a) (.pair b .nil) stepRT) r).2)
    (den (.listrec (revT a) (.pair b .nil) stepRT) r).1 = _
  rw [fold_val]
  exact add_fin (den a r) (den b r)

end

/-- every entry is below p. -/
def Red (p : Nat) : List Nat -> Prop
  | [] => True
  | x :: l => x < p /\ Red p l

theorem red_mapMd (p : Nat) (hp : 0 < p) : forall l : List Nat, Red p (mapMd p l)
  | [] => True.intro
  | x :: l => ⟨LibMod.md_lt hp x, red_mapMd p hp l⟩

theorem mapMd_red (p : Nat) (hp : 0 < p) : forall l : List Nat, Red p l -> mapMd p l = l
  | [], _ => rfl
  | x :: l, h => by
    show md p x :: mapMd p l = x :: l
    rw [LibMod.md_of_lt hp h.1, mapMd_red p hp l h.2]

theorem red_addLN (q : Nat) : forall a b : List Nat, Red (q + 1) a -> Red (q + 1) b -> Red (q + 1) (addLN q a b)
  | [], _, _, hb => hb
  | _ :: _, [], ha, _ => ha
  | x :: a, y :: b, ha, hb => ⟨LibMod.md_lt (Nat.zero_lt_succ q) (x + y), red_addLN q a b ha.2 hb.2⟩

theorem mapMd_addRS (q : Nat) : forall a b : List Nat, Red (q + 1) a -> Red (q + 1) b ->
    mapMd (q + 1) (addRS a b) = addLN q a b
  | [], b, _, hb => mapMd_red (q + 1) (Nat.zero_lt_succ q) b hb
  | x :: a, [], ha, _ => mapMd_red (q + 1) (Nat.zero_lt_succ q) (x :: a) ha
  | x :: a, y :: b, ha, hb => congrArg (List.cons (md (q + 1) (x + y))) (mapMd_addRS q a b ha.2 hb.2)

theorem scal_eq (q c : Nat) : forall l : List Nat, mapMd (q + 1) (mulL c l) = scalN q c l
  | [] => rfl
  | x :: l => by
    show md (q + 1) (Nat.mul x c) :: mapMd (q + 1) (mulL c l) = md (q + 1) (c * x) :: scalN q c l
    rw [scal_eq q c l]
    exact congrArg (fun z => md (q + 1) z :: scalN q c l) (Nat.mul_comm x c)

theorem red_scal (q c : Nat) (l : List Nat) : Red (q + 1) (scalN q c l) := by
  rw [<- scal_eq]
  exact red_mapMd (q + 1) (Nat.zero_lt_succ q) _

theorem red_mulLN (q : Nat) (r : List Nat) : forall a : List Nat, Red (q + 1) (mulLN q a r)
  | [] => True.intro
  | x :: a => red_addLN q _ _ (red_scal q x r) ⟨LibMod.md_lt (Nat.zero_lt_succ q) 0, red_mulLN q r a⟩

section
variable {G : List Ty}

abbrev SM : Ty := .prod LN (.prod LN .nat)

def stepM : Tm (SM :: .nat :: LN :: G) SM :=
  .pair (mapMT (addRT (mapMT (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.var .z))))
      (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z)))) (.snd (.snd (.var .z))))
    (.snd (.var .z))

/-- the polynomial product on values as a TL term. -/
def mulLT (a b : Tm G LN) (p : Tm G .nat) : Tm G LN := .fst (.listrec a (.pair .nil (.pair b p)) stepM)

theorem stepM_val (r : Env G) (q x : Nat) (tl acc b : List Nat) :
    den (G := SM :: .nat :: LN :: G) stepM (Env.cons (t := SM) (acc, (b, q + 1)) (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) =
      (mapMd (q + 1) (addRS (mapMd (q + 1) (mulL x b)) (md (q + 1) 0 :: acc)), (b, q + 1)) := by
  have hp : Nat.lt 0 (q + 1) := Nat.zero_lt_succ q
  have hm : den (G := SM :: .nat :: LN :: G) (modT .zero (.snd (.snd (.var .z))))
      (Env.cons (t := SM) (acc, (b, q + 1)) (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) = md (q + 1) 0 :=
    (den_modC _ _ _).trans (cnt_md (q + 1) hp 0)
  have hs : den (G := SM :: .nat :: LN :: G) (mapMT (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.var .z))))
      (Env.cons (t := SM) (acc, (b, q + 1)) (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) = mapMd (q + 1) (mulL x b) := by
    rw [den_mapMT, den_scalT]
    exact mapMod_md (q + 1) hp _
  have hc : den (G := SM :: .nat :: LN :: G) (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z)))
      (Env.cons (t := SM) (acc, (b, q + 1)) (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) = md (q + 1) 0 :: acc :=
    congrArg (fun z => z :: acc) hm
  have ha : den (G := SM :: .nat :: LN :: G) (addRT (mapMT (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.var .z))))
      (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z))))
      (Env.cons (t := SM) (acc, (b, q + 1)) (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) =
      addRS (mapMd (q + 1) (mulL x b)) (md (q + 1) 0 :: acc) := by
    rw [den_addRT, hs, hc]
  have h1 : den (G := SM :: .nat :: LN :: G) (mapMT (addRT (mapMT (scalT (.fst (.snd (.var .z))) (.var (.s .z))) (.snd (.snd (.var .z))))
      (.cons (modT .zero (.snd (.snd (.var .z)))) (.fst (.var .z)))) (.snd (.snd (.var .z))))
      (Env.cons (t := SM) (acc, (b, q + 1)) (Env.cons (t := .nat) x (Env.cons (t := LN) tl r))) =
      mapMd (q + 1) (addRS (mapMd (q + 1) (mulL x b)) (md (q + 1) 0 :: acc)) := by
    rw [den_mapMT, ha]
    exact mapMod_md (q + 1) hp _
  exact congrArg (fun z => (z, (b, q + 1))) h1

theorem mul_run (r : Env G) (q : Nat) (b : List Nat) : forall a : List Nat,
    lrec ((([] : List Nat), (b, q + 1)) : Ty.D SM) (fun x tl s => den (G := SM :: .nat :: LN :: G) stepM
      (Env.cons s (Env.cons x (Env.cons tl r)))) a = (mulLN q a b, (b, q + 1))
  | [] => rfl
  | x :: a => by
    refine (congrArg (fun s : Ty.D SM => den (G := SM :: .nat :: LN :: G) stepM (Env.cons s (Env.cons x (Env.cons a r))))
      (mul_run r q b a)).trans ((stepM_val r q x a (mulLN q a b) b).trans ?_)
    have hR : Red (q + 1) (md (q + 1) 0 :: mulLN q a b) := And.intro (LibMod.md_lt (Nat.zero_lt_succ q) 0) (red_mulLN q b a)
    rw [scal_eq, mapMd_addRS q _ _ (red_scal q x b) hR]
    rfl

/-- **the meaning of mulLT.** -/
theorem den_mulLT (q : Nat) (a b : Tm G LN) (p : Tm G .nat) (r : Env G) (hp : den p r = q + 1) :
    den (mulLT a b p) r = mulLN q (den a r) (den b r) := by
  show (lrec (([] : List Nat), (den b r, den p r)) _ (den a r)).1 = _
  rw [hp]
  exact congrArg Prod.fst (mul_run r q (den b r) (den a r))

end

end Found.Pnp3134

#print axioms Found.Pnp3134.pre_nil
#print axioms Found.Pnp3134.rest_nil
#print axioms Found.Pnp3134.add_split
#print axioms Found.Pnp3134.rfold
#print axioms Found.Pnp3134.add_fin
#print axioms Found.Pnp3134.stepRT_val
#print axioms Found.Pnp3134.fold_val
#print axioms Found.Pnp3134.den_addRT
#print axioms Found.Pnp3134.red_mapMd
#print axioms Found.Pnp3134.mapMd_red
#print axioms Found.Pnp3134.red_addLN
#print axioms Found.Pnp3134.mapMd_addRS
#print axioms Found.Pnp3134.scal_eq
#print axioms Found.Pnp3134.red_scal
#print axioms Found.Pnp3134.red_mulLN
#print axioms Found.Pnp3134.stepM_val
#print axioms Found.Pnp3134.mul_run
#print axioms Found.Pnp3134.den_mulLT
