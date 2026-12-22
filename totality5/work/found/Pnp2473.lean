/-
  T330 piece 2473. found/Pnp2473 -- W37 tool (k), step 1: random F_3 linear sums are exactly uniform.
  Walls avoided: W43 (large AND/OR fan-in blows up the exact support count; tool (k) replaces a large OR by a product of
  a few squared random F_3 linear sums, which keeps the character-sum form), B6/W38 (the approximation is over F_3 at
  the gate that is approximated, never a MOD_2 by F_3), W8. This piece is the exact count behind it: for a 0/1 vector b
  of length s+1 with a one, exactly 3^s of the 3^(s+1) vectors rho in F_3^(s+1) have sum_j rho_j b_j = c, for each c
  (cnt_uni); for b = 0 every rho gives 0 (cnt_zero). Hence one squared random sum detects b /= 0 with probability 2/3.
    * zeq, zsub, allZ, dot, cntC, len_allZ, cnt_app, cnt_cons, zeq_shift, one_of, ar_tot, cnt_total, three_shift, HasT, AllF, cnt_uni, dot_zero, cnt_zero.
  CIC dependence: none.
-/
import found.Pnp2466
import lib.Semi
namespace Found.Pnp2473
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3

def zeq : Z3 -> Z3 -> Bool
  | a0, a0 => true
  | a0, a1 => false
  | a0, a2 => false
  | a1, a0 => false
  | a1, a1 => true
  | a1, a2 => false
  | a2, a0 => false
  | a2, a1 => false
  | a2, a2 => true

def zsub (c v : Z3) : Z3 := zadd c (zmul a2 v)

/-- All vectors of F_3^s. -/
def allZ : Nat -> List (List Z3)
  | 0 => [[]]
  | s + 1 => (allZ s).map (List.cons a0) ++ ((allZ s).map (List.cons a1) ++ (allZ s).map (List.cons a2))

def dot : List Z3 -> List Bool -> Z3
  | [], _ => a0
  | _ :: _, [] => a0
  | v :: r, b :: bs => zadd (cond b v a0) (dot r bs)

/-- The number of rho in L with dot rho b = c. -/
def cntC (b : List Bool) (c : Z3) : List (List Z3) -> Nat
  | [] => 0
  | r :: L => cond (zeq (dot r b) c) 1 0 + cntC b c L

theorem len_map' {A B : Type} (f : A -> B) : forall L : List A, (L.map f).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_map' f L)

theorem len_app' {A : Type} : forall L M : List A, (L ++ M).length = L.length + M.length
  | [], M => (Nat.zero_add _).symm
  | _ :: L, M => by
    show (L ++ M).length + 1 = L.length + 1 + M.length
    rw [len_app' L M]; generalize L.length = a; generalize M.length = b; lib_nat

theorem len_allZ : forall s : Nat, (allZ s).length = 3 ^ s
  | 0 => rfl
  | s + 1 => by
    show ((allZ s).map (List.cons a0) ++ ((allZ s).map (List.cons a1) ++ (allZ s).map (List.cons a2))).length = 3 ^ s * 3
    rw [len_app', len_app', len_map', len_map', len_map', len_allZ s]
    generalize 3 ^ s = a; lib_nat

theorem cnt_app (b : List Bool) (c : Z3) : forall L M : List (List Z3), cntC b c (L ++ M) = cntC b c L + cntC b c M
  | [], M => (Nat.zero_add _).symm
  | r :: L, M => by
    show cond (zeq (dot r b) c) 1 0 + cntC b c (L ++ M) = cond (zeq (dot r b) c) 1 0 + cntC b c L + cntC b c M
    rw [cnt_app b c L M]; generalize cond (zeq (dot r b) c) 1 0 = a; generalize cntC b c L = p; generalize cntC b c M = q
    lib_nat

theorem zeq_shift : forall u d c : Z3, zeq (zadd u d) c = zeq d (zsub c u) := by
  intro u d c; cases u <;> cases d <;> cases c <;> rfl

theorem cnt_cons (v : Z3) (bb : Bool) (bs : List Bool) (c : Z3) : forall L : List (List Z3),
    cntC (bb :: bs) c (L.map (List.cons v)) = cntC bs (zsub c (cond bb v a0)) L
  | [] => rfl
  | r :: L => by
    show cond (zeq (zadd (cond bb v a0) (dot r bs)) c) 1 0 + cntC (bb :: bs) c (L.map (List.cons v)) =
      cond (zeq (dot r bs) (zsub c (cond bb v a0))) 1 0 + cntC bs (zsub c (cond bb v a0)) L
    rw [zeq_shift, cnt_cons v bb bs c L]

theorem one_of (d : Z3) : cond (zeq d a0) 1 0 + cond (zeq d a1) 1 0 + cond (zeq d a2) 1 0 = 1 := by
  cases d <;> rfl

theorem ar_tot (p0 q0 p1 q1 p2 q2 : Nat) : p0 + q0 + (p1 + q1) + (p2 + q2) = q0 + q1 + q2 + (p0 + p1 + p2) := by
  lib_nat

theorem cnt_total (b : List Bool) : forall L : List (List Z3), cntC b a0 L + cntC b a1 L + cntC b a2 L = L.length
  | [] => rfl
  | r :: L => by
    show cond (zeq (dot r b) a0) 1 0 + cntC b a0 L + (cond (zeq (dot r b) a1) 1 0 + cntC b a1 L) +
      (cond (zeq (dot r b) a2) 1 0 + cntC b a2 L) = L.length + 1
    rw [← cnt_total b L, ar_tot, one_of]

def HasT : List Bool -> Prop
  | [] => False
  | b :: bs => b = true \/ HasT bs

def AllF : List Bool -> Prop
  | [] => True
  | b :: bs => b = false /\ AllF bs

/-- The three shifts c - v (v = 0, 1, 2) are the three elements. -/
theorem three_shift (b : List Bool) (L : List (List Z3)) (c : Z3) :
    cntC b (zsub c a0) L + (cntC b (zsub c a1) L + cntC b (zsub c a2) L) = L.length := by
  rw [← cnt_total b L]
  cases c with
  | a0 => show cntC b a0 L + (cntC b a2 L + cntC b a1 L) = _; generalize cntC b a0 L = p; generalize cntC b a1 L = q
          generalize cntC b a2 L = r; lib_nat
  | a1 => show cntC b a1 L + (cntC b a0 L + cntC b a2 L) = _; generalize cntC b a0 L = p; generalize cntC b a1 L = q
          generalize cntC b a2 L = r; lib_nat
  | a2 => show cntC b a2 L + (cntC b a1 L + cntC b a0 L) = _; generalize cntC b a0 L = p; generalize cntC b a1 L = q
          generalize cntC b a2 L = r; lib_nat

/-- **Uniformity**: a 0/1 vector with a one has exactly 3^s solutions rho in F_3^(s+1) of dot rho b = c. -/
theorem cnt_uni : forall (s : Nat) (b : List Bool), b.length = s + 1 -> HasT b -> forall c : Z3,
    cntC b c (allZ (s + 1)) = 3 ^ s
  | _, [], hl, _, _ => Nat.noConfusion hl
  | s, true :: bs, hl, _, c => by
    show cntC (true :: bs) c ((allZ s).map (List.cons a0) ++ ((allZ s).map (List.cons a1) ++ (allZ s).map (List.cons a2))) = 3 ^ s
    rw [cnt_app, cnt_app, cnt_cons, cnt_cons, cnt_cons]
    exact (three_shift bs (allZ s) c).trans (len_allZ s)
  | 0, false :: bs, hl, hb, _ => by
    cases bs with
    | nil => exact (hb.elim (fun h => Bool.noConfusion h) (fun h => h.elim))
    | cons _ _ => exact Nat.noConfusion (Nat.succ.inj hl)
  | s + 1, false :: bs, hl, hb, c => by
    have hb' : HasT bs := hb.elim (fun h => Bool.noConfusion h) (fun h => h)
    have hl' : bs.length = s + 1 := Nat.succ.inj hl
    show cntC (false :: bs) c ((allZ (s + 1)).map (List.cons a0) ++ ((allZ (s + 1)).map (List.cons a1) ++
      (allZ (s + 1)).map (List.cons a2))) = 3 ^ (s + 1)
    rw [cnt_app, cnt_app, cnt_cons, cnt_cons, cnt_cons]
    have e : forall v : Z3, zsub c (cond false v a0) = c := by intro v; cases c <;> rfl
    rw [e, e, e, cnt_uni s bs hl' hb' c, Nat.pow_succ]
    generalize 3 ^ s = a; lib_nat

theorem dot_zero : forall (r : List Z3) (b : List Bool), AllF b -> dot r b = a0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | v :: r, bb :: bs, h => by
    show zadd (cond bb v a0) (dot r bs) = a0
    rw [h.1, dot_zero r bs h.2]; rfl

/-- **The zero vector**: every rho gives 0. -/
theorem cnt_zero (b : List Bool) (hb : AllF b) : forall L : List (List Z3), cntC b a0 L = L.length
  | [] => rfl
  | r :: L => by
    show cond (zeq (dot r b) a0) 1 0 + cntC b a0 L = L.length + 1
    rw [dot_zero r b hb, cnt_zero b hb L, Nat.add_comm]; rfl

end Found.Pnp2473

#print axioms Found.Pnp2473.len_map'
#print axioms Found.Pnp2473.len_app'
#print axioms Found.Pnp2473.len_allZ
#print axioms Found.Pnp2473.cnt_app
#print axioms Found.Pnp2473.zeq_shift
#print axioms Found.Pnp2473.cnt_cons
#print axioms Found.Pnp2473.one_of
#print axioms Found.Pnp2473.ar_tot
#print axioms Found.Pnp2473.cnt_total
#print axioms Found.Pnp2473.three_shift
#print axioms Found.Pnp2473.cnt_uni
#print axioms Found.Pnp2473.dot_zero
#print axioms Found.Pnp2473.cnt_zero
