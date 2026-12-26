/-
  lib/acc/AccB2Circ.lean — T46 shared library, P vs NP cell 5' (round 642). The character-sum bound AccB2Forms in
  the circuit model of rounds 546-547: an XOR of r MOD_3 gates (gate g counts the inputs j < n with S g j and applies
  a period-3 table t g) that computes the second count bit b2 (possibly negated) has n < 18 r + 18 (b2_circ), with
  no condition on the supports S g. Inputs y : Nat -> Bool are matched with lists (toF; cntS_toF, cntB_toF).
  Compare AccMod3GatesAll.gates_lower_all (Omega(n^(2/3)) under a distinct-supports condition).
    toF, bself, bne, cntS_in, cntB_in, toF_cons_lt, toF_cons_top, cntS_toF, cntB_toF, b2f_bit, xsF_in, xor_cancel,
    ev_md3, b2_circ
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Forms
import lib.acc.AccGatesOff
import lib.acc.AccMod3GatesAll
namespace LibAccB2Circ
set_option autoImplicit false
open LibAccDelta3 (T3)
open LibAccSubXor (ev cntB)
open LibAccSubXorTop (xsF b2f)
open LibAccFacetCount (cntS)
open LibAccEisRun (cnt lf)
open LibAccB2Forms (bit1 b2_forms_lin)
open LibMod (md)

def toF : List Bool → Nat → Bool
  | [], _ => false
  | b :: w, j => cond (Nat.beq j w.length) b (toF w j)

theorem bself : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => bself n

theorem bne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => bne a b (fun e => h (congrArg (· + 1) e))

theorem cntS_in (P : Nat → Bool) (y z : Nat → Bool) : ∀ m, (∀ j, j < m → y j = z j) → cntS P y m = cntS P z m
  | 0, _ => rfl
  | m + 1, h => by
    show cntS P y m + cond (P m && y m) 1 0 = cntS P z m + cond (P m && z m) 1 0
    rw [cntS_in P y z m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem cntB_in (y z : Nat → Bool) : ∀ m, (∀ j, j < m → y j = z j) → cntB y m = cntB z m
  | 0, _ => rfl
  | m + 1, h => by
    show cntB y m + cond (y m) 1 0 = cntB z m + cond (z m) 1 0
    rw [cntB_in y z m (fun j hj => h j (Nat.lt_succ_of_lt hj)), h m (Nat.lt_succ_self m)]

theorem toF_cons_lt (b : Bool) (w : List Bool) (j : Nat) (h : j < w.length) : toF (b :: w) j = toF w j := by
  show cond (Nat.beq j w.length) b (toF w j) = toF w j
  rw [bne j w.length (Nat.ne_of_lt h)]; rfl

theorem toF_cons_top (b : Bool) (w : List Bool) : toF (b :: w) w.length = b := by
  show cond (Nat.beq w.length w.length) b (toF w w.length) = b
  rw [bself]; rfl

theorem cntS_toF (P : Nat → Bool) : ∀ x : List Bool, cntS P (toF x) x.length = lf (fun j => cond (P j) 1 0) x
  | [] => rfl
  | b :: w => by
    show cntS P (toF (b :: w)) w.length + cond (P w.length && toF (b :: w) w.length) 1 0
      = cond b (cond (P w.length) 1 0) 0 + lf (fun j => cond (P j) 1 0) w
    rw [cntS_in P (toF (b :: w)) (toF w) w.length (fun j hj => toF_cons_lt b w j hj), cntS_toF P w, toF_cons_top,
      Nat.add_comm]
    cases b <;> cases P w.length <;> rfl

theorem cntB_toF : ∀ x : List Bool, cntB (toF x) x.length = cnt x
  | [] => rfl
  | b :: w => by
    show cntB (toF (b :: w)) w.length + cond (toF (b :: w) w.length) 1 0 = cond b 1 0 + cnt w
    rw [cntB_in (toF (b :: w)) (toF w) w.length (fun j hj => toF_cons_lt b w j hj), cntB_toF w, toF_cons_top,
      Nat.add_comm]

theorem b2f_bit : ∀ c, b2f c = bit1 c
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | c + 4 => b2f_bit c

theorem xsF_in (F : Nat → (Nat → Bool) → Bool) (y z : Nat → Bool) :
    ∀ r, (∀ g, g < r → F g y = F g z) → xsF F r y = xsF F r z
  | 0, _ => rfl
  | r + 1, h => by
    show xor (xsF F r y) (F r y) = xor (xsF F r z) (F r z)
    rw [xsF_in F y z r (fun g hg => h g (Nat.lt_succ_of_lt hg)), h r (Nat.lt_succ_self r)]

theorem xor_cancel (c a b : Bool) (h : xor c a = xor c b) : a = b := by
  cases c <;> cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem ev_md3 (t : T3) (a b : Nat) (h : md 3 a = md 3 b) : ev t a = ev t b := by
  rw [← Nat.add_zero a, ← Nat.add_zero b, LibAccGatesOff.ev_md t a 0, LibAccGatesOff.ev_md t b 0, h]

/-- **XOR of MOD_3 gates computing b2 needs n < 18 (r + 1), any supports.** -/
theorem b2_circ (n r : Nat) (S : Nat → Nat → Bool) (t : Nat → T3) (c : Bool)
    (hC : ∀ y : Nat → Bool, xsF (fun g y => ev (t g) (cntS (S g) y n)) r y = xor c (b2f (cntB y n))) :
    n < 18 * (r + 1) := by
  apply b2_forms_lin n r (fun g j => cond (S g j) 1 0)
  intro x y hx hy hm
  have ex : ∀ g, cntS (S g) (toF x) n = lf (fun j => cond (S g j) 1 0) x := fun g => by rw [← hx]; exact cntS_toF (S g) x
  have ey : ∀ g, cntS (S g) (toF y) n = lf (fun j => cond (S g j) 1 0) y := fun g => by rw [← hy]; exact cntS_toF (S g) y
  have hX : xsF (fun g y => ev (t g) (cntS (S g) y n)) r (toF x) = xsF (fun g y => ev (t g) (cntS (S g) y n)) r (toF y) :=
    xsF_in _ _ _ r (fun g hg => by
      show ev (t g) (cntS (S g) (toF x) n) = ev (t g) (cntS (S g) (toF y) n)
      rw [ex g, ey g]; exact ev_md3 (t g) _ _ (hm g hg))
  rw [hC, hC] at hX
  have hb := xor_cancel c _ _ hX
  have h1 : cntB (toF x) n = cnt x := by rw [← hx]; exact cntB_toF x
  have h2 : cntB (toF y) n = cnt y := by rw [← hy]; exact cntB_toF y
  rw [h1, h2, b2f_bit, b2f_bit] at hb
  exact hb

end LibAccB2Circ

#print axioms LibAccB2Circ.toF
#print axioms LibAccB2Circ.bself
#print axioms LibAccB2Circ.bne
#print axioms LibAccB2Circ.cntS_in
#print axioms LibAccB2Circ.cntB_in
#print axioms LibAccB2Circ.toF_cons_lt
#print axioms LibAccB2Circ.toF_cons_top
#print axioms LibAccB2Circ.cntS_toF
#print axioms LibAccB2Circ.cntB_toF
#print axioms LibAccB2Circ.b2f_bit
#print axioms LibAccB2Circ.xsF_in
#print axioms LibAccB2Circ.xor_cancel
#print axioms LibAccB2Circ.ev_md3
#print axioms LibAccB2Circ.b2_circ
