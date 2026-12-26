/-
  lib/acc/AccModOrQ.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 133: the doubling bound of
  AccModOr for every modulus q. Bottom gates are OR or NOR gates over the first k variables (g.2 = true negates);
  the sum is taken in Z and read modulo q. If the sum plus a constant is divisible by q exactly when AND_{n+1} is
  false (the MOD_q gate [sum ≢ 0] computes AND), then there are at least 2^n bottom gates (modq_or_lb), for every q,
  composite moduli included. Fixing the last variable to 0 makes the whole sum divisible by q, so the gates that
  read it represent AND_n as well as those that do not (stepWq, stepOq; the minus sign is absorbed by divisibility).
  The cheap side of Barrington–Beigel–Rudich is the opposite one ([sum ≡ 0] computes AND), so wall W33 sits exactly
  in the acceptance side of the MOD_6 gate (round 133).
    ind, gv, sz, cw, Dv, WRep, fW, fO, len_split, sz_split, sz_O, sz_W1, sz_W0, dv_sub, stepOq, stepWq, modq_or_lb
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccModOr
import lib.IntRing

namespace LibAccModOrQ
open LibAccModFlip LibAccModOr

def ind : Bool → Int
  | true => 1
  | false => 0

def gv (g : (Nat → Bool) × Bool) (x : Nat → Bool) (k : Nat) : Bool := xor (orS g.1 x k) g.2

def sz (x : Nat → Bool) (k : Nat) : List ((Nat → Bool) × Bool) → Int
  | [] => 0
  | g :: l => ind (gv g x k) + sz x k l

def cw : List ((Nat → Bool) × Bool) → Int
  | [] => 0
  | g :: l => ind (!g.2) + cw l

def Dv (q s : Int) : Prop := ∃ t, s = q * t

def WRep (q : Int) (k : Nat) (gs : List ((Nat → Bool) × Bool)) (c : Int) : Prop :=
  ∀ x, Dv q (sz x k gs + c) ↔ andN x k = false

def fW (m : Nat) : List ((Nat → Bool) × Bool) → List ((Nat → Bool) × Bool)
  | [] => []
  | g :: l => match g.1 m with
    | true => g :: fW m l
    | false => fW m l

def fO (m : Nat) : List ((Nat → Bool) × Bool) → List ((Nat → Bool) × Bool)
  | [] => []
  | g :: l => match g.1 m with
    | true => fO m l
    | false => g :: fO m l

theorem len_split (m : Nat) : ∀ gs : List ((Nat → Bool) × Bool), (fO m gs).length + (fW m gs).length = gs.length
  | [] => rfl
  | g :: l => by
    match h : g.1 m with
    | true =>
      have e1 : fO m (g :: l) = fO m l := by
        show (match g.1 m with | true => fO m l | false => g :: fO m l) = fO m l
        rw [h]
      have e2 : fW m (g :: l) = g :: fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = g :: fW m l
        rw [h]
      rw [e1, e2]
      show (fO m l).length + ((fW m l).length + 1) = l.length + 1
      rw [← len_split m l]
      rfl
    | false =>
      have e1 : fO m (g :: l) = g :: fO m l := by
        show (match g.1 m with | true => fO m l | false => g :: fO m l) = g :: fO m l
        rw [h]
      have e2 : fW m (g :: l) = fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e1, e2]
      show ((fO m l).length + 1) + (fW m l).length = l.length + 1
      rw [← len_split m l]
      exact Nat.succ_add _ _

theorem sz_split (x : Nat → Bool) (k m : Nat) : ∀ gs, sz x k gs = sz x k (fO m gs) + sz x k (fW m gs)
  | [] => rfl
  | g :: l => by
    show ind (gv g x k) + sz x k l = sz x k (fO m (g :: l)) + sz x k (fW m (g :: l))
    rw [sz_split x k m l]
    match h : g.1 m with
    | true =>
      have e1 : fO m (g :: l) = fO m l := by
        show (match g.1 m with | true => fO m l | false => g :: fO m l) = fO m l
        rw [h]
      have e2 : fW m (g :: l) = g :: fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = g :: fW m l
        rw [h]
      rw [e1, e2]
      show ind (gv g x k) + (sz x k (fO m l) + sz x k (fW m l)) = sz x k (fO m l) + (ind (gv g x k) + sz x k (fW m l))
      generalize ind (gv g x k) = a
      generalize sz x k (fO m l) = b
      generalize sz x k (fW m l) = d
      lib_int
    | false =>
      have e1 : fO m (g :: l) = g :: fO m l := by
        show (match g.1 m with | true => fO m l | false => g :: fO m l) = g :: fO m l
        rw [h]
      have e2 : fW m (g :: l) = fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e1, e2]
      show ind (gv g x k) + (sz x k (fO m l) + sz x k (fW m l)) = (ind (gv g x k) + sz x k (fO m l)) + sz x k (fW m l)
      generalize ind (gv g x k) = a
      generalize sz x k (fO m l) = b
      generalize sz x k (fW m l) = d
      lib_int

theorem sz_O (x : Nat → Bool) (m : Nat) (b : Bool) :
    ∀ gs, sz (st x m b) (m + 1) (fO m gs) = sz x m (fO m gs)
  | [] => rfl
  | g :: l => by
    match h : g.1 m with
    | true =>
      have e1 : fO m (g :: l) = fO m l := by
        show (match g.1 m with | true => fO m l | false => g :: fO m l) = fO m l
        rw [h]
      rw [e1]
      exact sz_O x m b l
    | false =>
      have e1 : fO m (g :: l) = g :: fO m l := by
        show (match g.1 m with | true => fO m l | false => g :: fO m l) = g :: fO m l
        rw [h]
      rw [e1]
      show ind (xor (orS g.1 (st x m b) (m + 1)) g.2) + sz (st x m b) (m + 1) (fO m l) =
        ind (xor (orS g.1 x m) g.2) + sz x m (fO m l)
      rw [orS_st, h, sz_O x m b l]
      rfl

theorem sz_W1 (x : Nat → Bool) (m : Nat) : ∀ gs, sz (st x m true) (m + 1) (fW m gs) = cw (fW m gs)
  | [] => rfl
  | g :: l => by
    match h : g.1 m with
    | true =>
      have e2 : fW m (g :: l) = g :: fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = g :: fW m l
        rw [h]
      rw [e2]
      show ind (xor (orS g.1 (st x m true) (m + 1)) g.2) + sz (st x m true) (m + 1) (fW m l) =
        ind (!g.2) + cw (fW m l)
      rw [orS_st, h, sz_W1 x m l]
      cases g.2 <;> rfl
    | false =>
      have e2 : fW m (g :: l) = fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e2]
      exact sz_W1 x m l

theorem sz_W0 (x : Nat → Bool) (m : Nat) : ∀ gs, sz (st x m false) (m + 1) (fW m gs) = sz x m (fW m gs)
  | [] => rfl
  | g :: l => by
    match h : g.1 m with
    | true =>
      have e2 : fW m (g :: l) = g :: fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = g :: fW m l
        rw [h]
      rw [e2]
      show ind (xor (orS g.1 (st x m false) (m + 1)) g.2) + sz (st x m false) (m + 1) (fW m l) =
        ind (xor (orS g.1 x m) g.2) + sz x m (fW m l)
      rw [orS_st, h, sz_W0 x m l]
      rfl
    | false =>
      have e2 : fW m (g :: l) = fW m l := by
        show (match g.1 m with | true => g :: fW m l | false => fW m l) = fW m l
        rw [h]
      rw [e2]
      exact sz_W0 x m l

theorem dv_sub (q X Y : Int) (hX : Dv q X) : Dv q Y ↔ Dv q (X - Y) :=
  match hX with
  | ⟨a, ha⟩ => ⟨fun ⟨b, hb⟩ => ⟨a - b, by rw [ha, hb]; lib_int⟩, fun ⟨c, hc⟩ => ⟨a - c, by
      have e : Y = X - (X - Y) := by lib_int
      rw [e, hc, ha]
      lib_int⟩⟩

theorem stepOq (q : Int) (m : Nat) (gs : List ((Nat → Bool) × Bool)) (c : Int) (h : WRep q (m + 1) gs c) :
    WRep q m (fO m gs) (cw (fW m gs) + c) := fun x => by
  have h1 := h (st x m true)
  rw [sz_split (st x m true) (m + 1) m gs, sz_O, sz_W1, andN_st] at h1
  have e : sz x m (fO m gs) + cw (fW m gs) + c = sz x m (fO m gs) + (cw (fW m gs) + c) := by
    generalize sz x m (fO m gs) = a
    generalize cw (fW m gs) = b
    lib_int
  rw [e] at h1
  exact h1

theorem stepWq (q : Int) (m : Nat) (gs : List ((Nat → Bool) × Bool)) (c : Int) (h : WRep q (m + 1) gs c) :
    WRep q m (fW m gs) (0 - cw (fW m gs)) := fun x => by
  have h1 := stepOq q m gs c h x
  have h0 := h (st x m false)
  rw [sz_split (st x m false) (m + 1) m gs, sz_O, sz_W0, andN_st] at h0
  have hX := h0.mpr rfl
  have e : sz x m (fO m gs) + sz x m (fW m gs) + c - (sz x m (fO m gs) + (cw (fW m gs) + c)) =
      sz x m (fW m gs) + (0 - cw (fW m gs)) := by
    generalize sz x m (fO m gs) = a
    generalize sz x m (fW m gs) = b
    generalize cw (fW m gs) = d
    lib_int
  rw [← e]
  exact (dv_sub q _ _ hX).symm.trans h1

/-- **MOD_q over OR/NOR needs 2^n gates for AND_{n+1}, every q.** -/
theorem modq_or_lb (q : Int) : ∀ n (gs : List ((Nat → Bool) × Bool)) (c : Int), WRep q (n + 1) gs c → 2 ^ n ≤ gs.length
  | 0, [], c, h => absurd ((h (fun _ => true)).mp ((h (fun _ => false)).mpr rfl)) (by decide)
  | 0, _ :: l, _, _ => Nat.succ_le_succ (Nat.zero_le l.length)
  | n + 1, gs, c, h => by
    have hO := modq_or_lb q n (fO (n + 1) gs) _ (stepOq q (n + 1) gs c h)
    have hW := modq_or_lb q n (fW (n + 1) gs) _ (stepWq q (n + 1) gs c h)
    show 2 ^ n * 2 ≤ gs.length
    rw [Nat.mul_two, ← len_split (n + 1) gs]
    exact Nat.add_le_add hO hW

end LibAccModOrQ

#print axioms LibAccModOrQ.len_split
#print axioms LibAccModOrQ.sz_split
#print axioms LibAccModOrQ.sz_O
#print axioms LibAccModOrQ.sz_W1
#print axioms LibAccModOrQ.sz_W0
#print axioms LibAccModOrQ.dv_sub
#print axioms LibAccModOrQ.stepOq
#print axioms LibAccModOrQ.stepWq
#print axioms LibAccModOrQ.modq_or_lb
