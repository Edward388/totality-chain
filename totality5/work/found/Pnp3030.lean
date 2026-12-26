/-
  T330 piece 3030. found/Pnp3030 -- H67 route (i), MagU piece MU1b: the approximate count of a candidate as a TL term.
  The counter of Pnp2646 reads the threshold answers ans 0, ..., ans (M-1) and counts the true ones (cntB ans M);
  2^cntB is a constant-factor approximation of the count. Given the answers as a list (ansL ans M), cntT counts the
  true entries by one list recursion (den_cntT = cntB). candT turns a list of candidates (answers, point) into the
  list of pairs (count, point) on which aminT (Pnp3028) chooses (den_candT), so one round of the uniform decider is
  aminT (candT ...) once the answers are known.
    * ansL, cntL, cntL_app, cntL_ans, cntT, den_cntT, den_cntT_ans, mapC, candT, den_candT.
  CIC dependence: none.
-/
import found.Pnp3028
import found.Pnp2646
namespace Found.Pnp3030
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2987 (Rn lift ren wk1 lrec_congr den_ren)
open Found.Pnp2988 (w3 agree_w3)
open Found.Pnp2646 (cntB)
open Found.Pnp3028 (CT)

/-- the answers as a list. -/
def ansL (ans : Nat -> Bool) : Nat -> List Bool
  | 0 => []
  | M + 1 => ansL ans M ++ [ans M]

/-- the number of true entries. -/
def cntL : List Bool -> Nat
  | [] => 0
  | b :: l => cond b 1 0 + cntL l

theorem cntL_app (b : Bool) : forall l : List Bool, cntL (l ++ [b]) = cntL l + cond b 1 0
  | [] => by show cond b 1 0 + 0 = 0 + cond b 1 0; rw [Nat.add_zero, Nat.zero_add]
  | x :: l => by
    show cond x 1 0 + cntL (l ++ [b]) = cond x 1 0 + cntL l + cond b 1 0
    rw [cntL_app b l, Nat.add_assoc]

theorem cntL_ans (ans : Nat -> Bool) : forall M, cntL (ansL ans M) = cntB ans M
  | 0 => rfl
  | M + 1 => by
    show cntL (ansL ans M ++ [ans M]) = cntB ans M + cond (ans M) 1 0
    rw [cntL_app, cntL_ans ans M]

variable {G : List Ty}

/-- the count step in the context (acc, bit, rest). -/


def stC : Tm (.nat :: .bool :: .list .bool :: G) .nat := .ite (.var (.s .z)) (.succ (.var .z)) (.var .z)

def cntT (l : Tm G (.list .bool)) : Tm G .nat := .listrec l .zero stC

theorem den_stC (r : Env G) (tl : List Bool) : forall (b : Bool) (acc : Nat),
    den (stC (G := G)) (Env.cons (t := .nat) acc (Env.cons (t := .bool) b (Env.cons (t := .list .bool) tl r))) =
      cond b 1 0 + acc
  | true, acc => by show Nat.succ acc = 1 + acc; rw [Nat.add_comm]
  | false, acc => by show acc = 0 + acc; rw [Nat.zero_add]

theorem lrec_cnt : forall L : List Bool, lrec (0 : Nat) (fun b _ acc => cond b 1 0 + acc) L = cntL L
  | [] => rfl
  | b :: L => by
    show cond b 1 0 + lrec (0 : Nat) (fun b _ acc => cond b 1 0 + acc) L = cond b 1 0 + cntL L
    rw [lrec_cnt L]

theorem den_cntT (l : Tm G (.list .bool)) (r : Env G) : den (cntT l) r = cntL (den l r) := by
  show lrec (0 : Nat) (fun b tl acc => den (stC (G := G)) (Env.cons (t := .nat) acc (Env.cons (t := .bool) b
    (Env.cons (t := .list .bool) tl r)))) (den l r) = _
  refine (lrec_congr (A := Nat) (B := Bool) (0 : Nat) _ (fun b _ acc => cond b 1 0 + acc)
    (fun b tl acc => den_stC r tl b acc) _).trans ?_
  exact lrec_cnt (den l r)

/-- **the count of the true threshold answers.** -/
theorem den_cntT_ans (l : Tm G (.list .bool)) (r : Env G) (ans : Nat -> Bool) (M : Nat)
    (h : den l r = ansL ans M) : den (cntT l) r = cntB ans M := by
  rw [den_cntT, h, cntL_ans]

/-- the candidate list: (answers, point) to (count, point). -/
def mapC {P : Type} : List (List Bool × P) -> List (Nat × P)
  | [] => []
  | (a, p) :: l => (cntL a, p) :: mapC l

variable {T : Ty}


abbrev CC (G : List Ty) (T : Ty) : List Ty := .list (CT T) :: .prod (.list .bool) T :: .list (.prod (.list .bool) T) :: G

def stK : Tm (CC G T) (.list (CT T)) := .cons (.pair (cntT (.fst (.var (.s .z)))) (.snd (.var (.s .z)))) (.var .z)

theorem den_stK (r : Env G) (tl : List (List Bool × Ty.D T)) (p : List Bool × Ty.D T) (acc : List (Nat × Ty.D T)) :
    den (stK (G := G) (T := T)) (Env.cons (t := .list (CT T)) acc (Env.cons (t := .prod (.list .bool) T) p
      (Env.cons (t := .list (.prod (.list .bool) T)) tl r))) = (cntL p.1, p.2) :: acc := by
  show (den (cntT (G := CC G T) (.fst (.var (.s .z)))) _, p.2) :: acc = _
  rw [den_cntT]
  rfl

def candT (l : Tm G (.list (.prod (.list .bool) T))) : Tm G (.list (CT T)) := .listrec l .nil stK

theorem lrec_mapC {P : Type} : forall L : List (List Bool × P),
    lrec ([] : List (Nat × P)) (fun p _ acc => (cntL p.1, p.2) :: acc) L = mapC L
  | [] => rfl
  | (a, q) :: L => by
    show (cntL a, q) :: lrec ([] : List (Nat × P)) (fun p _ acc => (cntL p.1, p.2) :: acc) L = (cntL a, q) :: mapC L
    rw [lrec_mapC L]

theorem den_candT (l : Tm G (.list (.prod (.list .bool) T))) (r : Env G) :
    den (candT l) r = mapC (den l r) := by
  show lrec ([] : List (Nat × Ty.D T)) (fun p tl acc => den (stK (G := G) (T := T)) (Env.cons (t := .list (CT T)) acc
    (Env.cons (t := .prod (.list .bool) T) p (Env.cons (t := .list (.prod (.list .bool) T)) tl r)))) (den l r) = _
  refine (lrec_congr (A := List (Nat × Ty.D T)) (B := List Bool × Ty.D T) ([] : List (Nat × Ty.D T)) _
    (fun p _ acc => (cntL p.1, p.2) :: acc) (fun p tl acc => den_stK r tl p acc) _).trans ?_
  exact lrec_mapC (den l r)

end Found.Pnp3030

#print axioms Found.Pnp3030.cntL_app
#print axioms Found.Pnp3030.cntL_ans
#print axioms Found.Pnp3030.den_stC
#print axioms Found.Pnp3030.lrec_cnt
#print axioms Found.Pnp3030.den_cntT
#print axioms Found.Pnp3030.den_cntT_ans
#print axioms Found.Pnp3030.den_stK
#print axioms Found.Pnp3030.lrec_mapC
#print axioms Found.Pnp3030.den_candT
