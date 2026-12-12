/-
  stmt/clay/BilSU2 — T45C-b3: the quadratic forms of the ten SU(2) equations at the identity I and at an element X
  of the Lie algebra (X = [[i a, b + i c], [-b + i c, -i a]]).  For each equation f with quadratic part
  B(U, V) = sum c U_v V_w:
      B(I, X) + B(X, I) = 0,     B(X, X) = delta B(I, I),   delta = a^2 + b^2 + c^2   (bil_facts).
  Method: B(U, V) is the evaluation of the polynomial bilP f (second factor shifted to the variables 8 + w) at the
  joined valuation; X is written through the parameters a, b, c (par), and both identities are checked in the kernel
  by MPNorm.check (decide +kernel).  Lean 4 core only, no axioms.
-/
import stmt.clay.PowSU2

namespace Open.YangMillsC.BilSU2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.CoefT Open.YangMillsC.Norm
  Open.YangMillsC.TanSU2 Open.YangMillsC.PowSU2 LibRing

/-! ## quadratic forms -/

def bterm (ρ1 ρ2 : Nat → Q) (c : Q) : List Nat → Q
  | [] => ratR.zero
  | [_] => ratR.zero
  | [v, w] => ratR.mul c (ratR.mul (ρ1 v) (ρ2 w))
  | _ :: _ :: _ :: _ => ratR.zero

/-- B(ρ1, ρ2) = sum over the terms c x_v x_w of c ρ1(v) ρ2(w) -/
def bil (ρ1 ρ2 : Nat → Q) : MP → Q
  | [] => ratR.zero
  | (c, m) :: r => ratR.add (bterm ρ1 ρ2 c m) (bil ρ1 ρ2 r)

def bpoly (c : Q) : List Nat → MP
  | [] => []
  | [_] => []
  | [v, w] => [(c, [v, 8 + w])]
  | _ :: _ :: _ :: _ => []

def bilP : MP → MP
  | [] => []
  | (c, m) :: r => bpoly c m ++ bilP r

def join (ρ1 ρ2 : Nat → Q) (v : Nat) : Q := cond (Nat.blt v 8) (ρ1 v) (ρ2 (v - 8))

theorem join_hi (ρ1 ρ2 : Nat → Q) (w : Nat) : join ρ1 ρ2 (8 + w) = ρ2 w := by
  show cond (Nat.blt (8 + w) 8) _ _ = _; rw [blt_add]
  show ρ2 (8 + w - 8) = ρ2 w; rw [add_sub_left']

theorem join_lo (ρ1 ρ2 : Nat → Q) (v : Nat) (h : Nat.blt v 8 = true) : join ρ1 ρ2 v = ρ1 v := by
  show cond (Nat.blt v 8) _ _ = _; rw [h]; rfl

theorem bterm_ev (ρ1 ρ2 : Nat → Q) (c : Q) (m : List Nat) (h : Below 8 m) :
    bterm ρ1 ρ2 c m = evP (join ρ1 ρ2) (bpoly c m) := by
  cases m with
  | nil => rfl
  | cons v m =>
    cases m with
    | nil => rfl
    | cons w m =>
      cases m with
      | nil =>
        show ratR.mul c (ratR.mul (ρ1 v) (ρ2 w)) =
          ratR.add (ratR.mul c (ratR.mul (join ρ1 ρ2 v) (ratR.mul (join ρ1 ρ2 (8 + w)) ratR.one))) ratR.zero
        rw [join_hi, join_lo ρ1 ρ2 v (h v (List.Mem.head _))]
        lib_ring
      | cons u m => rfl

theorem bil_ev (ρ1 ρ2 : Nat → Q) : ∀ f, AllBelow 8 f → bil ρ1 ρ2 f = evP (join ρ1 ρ2) (bilP f)
  | [], _ => rfl
  | (c, m) :: r, h => by
    show ratR.add (bterm ρ1 ρ2 c m) (bil ρ1 ρ2 r) = evP (join ρ1 ρ2) (mpAdd (bpoly c m) (bilP r))
    rw [evP_add, bterm_ev ρ1 ρ2 c m (h (c, m) (List.Mem.head _)),
      bil_ev ρ1 ρ2 r (fun t ht => h t (List.Mem.tail _ ht))]
    rfl

/-! ## X through the parameters a = Im x_00, b = Re x_01, c = Im x_01 (variables 0, 1, 2) -/

/-- the coordinates of X (0 past variable 7) -/
def xv (X : LM) (v : Nat) : Q :=
  cond (Nat.beq v 0) (X 0 0).1 (cond (Nat.beq v 1) (X 0 0).2 (cond (Nat.beq v 2) (X 0 1).1
    (cond (Nat.beq v 3) (X 0 1).2 (cond (Nat.beq v 4) (X 1 0).1 (cond (Nat.beq v 5) (X 1 0).2
    (cond (Nat.beq v 6) (X 1 1).1 (cond (Nat.beq v 7) (X 1 1).2 ratR.zero)))))))

def th (X : LM) (v : Nat) : Q := cond (Nat.beq v 0) (X 0 0).2 (cond (Nat.beq v 1) (X 0 1).1 (X 0 1).2)

def par (v : Nat) : MP :=
  cond (Nat.beq v 1) [(oneQ, [0])] (cond (Nat.beq v 2) [(oneQ, [1])] (cond (Nat.beq v 3) [(oneQ, [2])]
    (cond (Nat.beq v 4) [(negQ oneQ, [1])] (cond (Nat.beq v 5) [(oneQ, [2])]
    (cond (Nat.beq v 7) [(negQ oneQ, [0])] [])))))

theorem ev1 (ρ : Nat → Q) (c : Q) (w : Nat) : evP ρ [(c, [w])] = ratR.mul c (ρ w) := by
  show ratR.add (ratR.mul c (ratR.mul (ρ w) ratR.one)) ratR.zero = _; lib_ring

theorem xv_par (X : LM) (e : Ent X) (v : Nat) : xv X v = evP (th X) (par v) := by
  cases v with
  | zero => exact e.r00
  | succ v =>
    cases v with
    | zero => show (X 0 0).2 = evP (th X) [(oneQ, [0])]; rw [ev1]; show _ = ratR.mul ratR.one (X 0 0).2; lib_ring
    | succ v =>
      cases v with
      | zero => show (X 0 1).1 = evP (th X) [(oneQ, [1])]; rw [ev1]; show _ = ratR.mul ratR.one (X 0 1).1; lib_ring
      | succ v =>
        cases v with
        | zero => show (X 0 1).2 = evP (th X) [(oneQ, [2])]; rw [ev1]; show _ = ratR.mul ratR.one (X 0 1).2; lib_ring
        | succ v =>
          cases v with
          | zero =>
            show (X 1 0).1 = evP (th X) [(negQ oneQ, [1])]; rw [ev1, e.r10]
            show _ = ratR.mul (ratR.neg ratR.one) (X 0 1).1; lib_ring
          | succ v =>
            cases v with
            | zero =>
              show (X 1 0).2 = evP (th X) [(oneQ, [2])]; rw [ev1, e.i10]
              show _ = ratR.mul ratR.one (X 0 1).2; lib_ring
            | succ v =>
              cases v with
              | zero => exact e.r11
              | succ v =>
                cases v with
                | zero =>
                  show (X 1 1).2 = evP (th X) [(negQ oneQ, [0])]; rw [ev1, e.i11]
                  show _ = ratR.mul (ratR.neg ratR.one) (X 0 0).2; lib_ring
                | succ v => rfl

theorem idv_c (X : LM) (v : Nat) : idv v = evP (th X) (mpC (idv v)) := (evP_C _ _).symm

/-! ## the three substitutions on the 16 variables of bilP f -/

def sXX (v : Nat) : MP := cond (Nat.blt v 8) (par v) (par (v - 8))
def sIX (v : Nat) : MP := cond (Nat.blt v 8) (mpC (idv v)) (par (v - 8))
def sXI (v : Nat) : MP := cond (Nat.blt v 8) (par v) (mpC (idv (v - 8)))

theorem jXX (X : LM) (e : Ent X) (v : Nat) : join (xv X) (xv X) v = evP (th X) (sXX v) := by
  show cond (Nat.blt v 8) _ _ = evP (th X) (cond (Nat.blt v 8) _ _)
  cases Nat.blt v 8 with
  | true => exact xv_par X e v
  | false => exact xv_par X e (v - 8)

theorem jIX (X : LM) (e : Ent X) (v : Nat) : join idv (xv X) v = evP (th X) (sIX v) := by
  show cond (Nat.blt v 8) _ _ = evP (th X) (cond (Nat.blt v 8) _ _)
  cases Nat.blt v 8 with
  | true => exact idv_c X v
  | false => exact xv_par X e (v - 8)

theorem jXI (X : LM) (e : Ent X) (v : Nat) : join (xv X) idv v = evP (th X) (sXI v) := by
  show cond (Nat.blt v 8) _ _ = evP (th X) (cond (Nat.blt v 8) _ _)
  cases Nat.blt v 8 with
  | true => exact xv_par X e v
  | false => exact idv_c X (v - 8)

/-- delta as a polynomial in a, b, c -/
def dP : MP := [(oneQ, [0, 0]), (oneQ, [1, 1]), (oneQ, [2, 2])]

theorem dP_ev (X : LM) : evP (th X) dP = dl X := by
  show ratR.add (ratR.mul ratR.one (ratR.mul (X 0 0).2 (ratR.mul (X 0 0).2 ratR.one)))
    (ratR.add (ratR.mul ratR.one (ratR.mul (X 0 1).1 (ratR.mul (X 0 1).1 ratR.one)))
    (ratR.add (ratR.mul ratR.one (ratR.mul (X 0 1).2 (ratR.mul (X 0 1).2 ratR.one))) ratR.zero)) = _
  unfold dl; lib_ring

/-- **the two identities for one equation f**, from the kernel checks hB and hA -/
theorem bil_facts (X : LM) (e : Ent X) (f : MP) (t : Q) (hf : allBelowB 8 f = true)
    (hB : check (subst sXX (bilP f)) (mpScale t [] dP) = true)
    (hA : check (mpAdd (subst sIX (bilP f)) (subst sXI (bilP f))) [] = true) :
    bil (xv X) (xv X) f = ratR.mul t (dl X) ∧
    ratR.add (bil idv (xv X) f) (bil (xv X) idv f) = ratR.zero := by
  have hb := allBelowB_ok 8 f hf
  constructor
  · rw [bil_ev _ _ f hb, evP_congr _ _ (jXX X e), ← evP_subst, sound _ _ hB (th X), evP_scale, ← dP_ev X]
    show ratR.mul (ratR.mul t ratR.one) _ = _; lib_ring
  · rw [bil_ev _ _ f hb, bil_ev _ _ f hb, evP_congr _ _ (jIX X e), evP_congr _ _ (jXI X e), ← evP_subst,
      ← evP_subst]
    show addQ (evP (th X) (subst sIX (bilP f))) (evP (th X) (subst sXI (bilP f))) = ratR.zero
    rw [← evP_add, sound _ _ hA (th X)]
    rfl

end Open.YangMillsC.BilSU2

#print axioms Open.YangMillsC.BilSU2.join_hi
#print axioms Open.YangMillsC.BilSU2.join_lo
#print axioms Open.YangMillsC.BilSU2.bterm_ev
#print axioms Open.YangMillsC.BilSU2.bil_ev
#print axioms Open.YangMillsC.BilSU2.ev1
#print axioms Open.YangMillsC.BilSU2.xv_par
#print axioms Open.YangMillsC.BilSU2.idv_c
#print axioms Open.YangMillsC.BilSU2.jXX
#print axioms Open.YangMillsC.BilSU2.jIX
#print axioms Open.YangMillsC.BilSU2.jXI
#print axioms Open.YangMillsC.BilSU2.dP_ev
#print axioms Open.YangMillsC.BilSU2.bil_facts
