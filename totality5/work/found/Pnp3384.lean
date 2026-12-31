/-
  T330 piece 3384. found/Pnp3384 -- H67 route (i), near-linear decider, step (c4g-1): the next point by one program.
  The scan of a round walks the points of allBits k in order, and the next point nxB y of Pnp3368 is the point whose
  value valF is one more. Reversing gives the little-endian value lev (lev_rv), the increment inc of Owf308 adds one to
  lev when the word has a zero (lev_inc), and a word without a zero has lev + 1 = 2^length (lev_full). Since two words of
  the same length and the same valF are equal (valF_inj), the next point is reverse, increment, reverse (nx_eq) for
  every point but the last, and that map is one program (cf_nxR).
    * lev, hasF, ar1, ar3, ar4, ar5, lev_rv, rv_val, lev_inc, lev_full, valF_lt, valF_inj, nxR, cf_nxR, nx_eq.
  CIC dependence: none.
-/
import found.Pnp3368
import found.Pnp2184
import found.Pnp3127
import found.Pnp191
import lib.Semi
namespace Found.Pnp3384
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp2269 (nthL len_nth val_nth)
open Found.Pnp2260 (valF)
open Found.Pnp2184 (rvO revT revT_val cf_revT)
open Found.Owf308 (inc cf_inc)
open Found.Owf219 (CompF)
open Found.Pnp3368 (nxB)

/-- the little-endian value. -/
def lev : List Bool -> Nat
  | [] => 0
  | false :: r => 2 * lev r
  | true :: r => 2 * lev r + 1

/-- the word has a zero. -/
def hasF : List Bool -> Bool
  | [] => false
  | false :: _ => true
  | true :: r => hasF r

theorem ar1 (x p v : Nat) : 2 * x * p + v = x * (p * 2) + (0 + v) := by lib_nat
theorem ar3 (x p v : Nat) : (2 * x + 1) * p + v = x * (p * 2) + (p + v) := by lib_nat
theorem ar4 (x : Nat) : 2 * (x + 1) = 2 * x + 1 + 1 := by lib_nat
theorem ar5 (x : Nat) : 2 * x + 1 + 1 = (x + 1) * 2 := by lib_nat

/-- **reversing turns valF into the little-endian value.** -/
theorem lev_rv : forall (l a : List Bool), lev (rvO l a) = lev a * 2 ^ l.length + valF l
  | [], a => (Nat.mul_one (lev a)).symm
  | c :: r, a => by
    show lev (rvO r (c :: a)) = lev a * 2 ^ (r.length + 1) + valF (c :: r)
    rw [lev_rv r (c :: a), Nat.pow_succ]
    cases c with
    | false => exact ar1 (lev a) (2 ^ r.length) (valF r)
    | true => exact ar3 (lev a) (2 ^ r.length) (valF r)

/-- **valF of a reversed word is its little-endian value.** -/
theorem rv_val : forall (l a : List Bool), valF (rvO l a) = lev l * 2 ^ a.length + valF a
  | [], a => by
    show valF a = 0 * 2 ^ a.length + valF a
    rw [Nat.zero_mul, Nat.zero_add]
  | c :: r, a => by
    show valF (rvO r (c :: a)) = lev (c :: r) * 2 ^ a.length + valF a
    rw [rv_val r (c :: a)]
    show lev r * 2 ^ (a.length + 1) + valF (c :: a) = lev (c :: r) * 2 ^ a.length + valF a
    rw [Nat.pow_succ]
    cases c with
    | false => exact (ar1 (lev r) (2 ^ a.length) (valF a)).symm
    | true => exact (ar3 (lev r) (2 ^ a.length) (valF a)).symm

/-- **the increment adds one when the word has a zero.** -/
theorem lev_inc : forall l : List Bool, hasF l = true -> lev (inc l) = lev l + 1
  | [], h => nomatch h
  | false :: _, _ => rfl
  | true :: r, h => by
    show 2 * lev (inc r) = 2 * lev r + 1 + 1
    rw [lev_inc r h]
    exact ar4 (lev r)

/-- **a word without a zero is all ones.** -/
theorem lev_full : forall l : List Bool, hasF l = false -> lev l + 1 = 2 ^ l.length
  | [], _ => rfl
  | false :: _, h => nomatch h
  | true :: r, h => by
    show 2 * lev r + 1 + 1 = 2 ^ (r.length + 1)
    rw [Nat.pow_succ, ar5, lev_full r h]

theorem valF_lt : forall w : List Bool, valF w < 2 ^ w.length
  | [] => Nat.lt_succ_self 0
  | false :: w => by
    show 0 + valF w < 2 ^ (w.length + 1)
    rw [Nat.zero_add, Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_of_lt_of_le (valF_lt w) (Nat.le_add_right _ _)
  | true :: w => by
    show 2 ^ w.length + valF w < 2 ^ (w.length + 1)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left (valF_lt w) _

/-- **two words of the same length and the same value are equal.** -/
theorem valF_inj : forall (u w : List Bool), u.length = w.length -> valF u = valF w -> u = w
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | b :: u, c :: w, hl, hv => by
    have hl' : u.length = w.length := Nat.succ.inj hl
    have key : b = c /\ valF u = valF w := by
      cases b with
      | false =>
        cases c with
        | false =>
          have h0 : 0 + valF u = 0 + valF w := hv
          exact ⟨rfl, Found.Pnp191.add_cancel 0 _ _ h0⟩
        | true =>
          have h0 : 0 + valF u = 2 ^ w.length + valF w := hv
          rw [Nat.zero_add] at h0
          have hlt := valF_lt u
          rw [hl', h0] at hlt
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt) (Nat.lt_irrefl _)
      | true =>
        cases c with
        | true =>
          have h0 : 2 ^ u.length + valF u = 2 ^ w.length + valF w := hv
          rw [hl'] at h0
          exact ⟨rfl, Found.Pnp191.add_cancel _ _ _ h0⟩
        | false =>
          have h0 : 2 ^ u.length + valF u = 0 + valF w := hv
          rw [Nat.zero_add] at h0
          have hlt := valF_lt w
          rw [← hl', ← h0] at hlt
          exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt) (Nat.lt_irrefl _)
    rw [key.1, valF_inj u w hl' key.2]

/-- reverse, increment, reverse. -/
def nxR (y : List Bool) : List Bool := revT (inc (revT y))

theorem cf_nxR : CompF (fun _ => True) nxR :=
  Found.Pnp3127.cf_c _ revT (Found.Pnp3127.cf_c revT inc cf_revT (cf_inc _)) cf_revT

/-- **for every point but the last, the next point is reverse, increment, reverse.** -/
theorem nx_eq (n j : Nat) (hj : j + 1 < 2 ^ n) : nxB (nthL (allBits n) j) = nxR (nthL (allBits n) j) := by
  have hj0 : j < 2 ^ n := Nat.lt_of_succ_lt hj
  have hl := len_nth n j hj0
  have hv := val_nth n j hj0
  have hr : lev (rvO (nthL (allBits n) j) []) = j := by
    rw [lev_rv, hv]
    show 0 * _ + j = j
    rw [Nat.zero_mul, Nat.zero_add]
  have hrl : (rvO (nthL (allBits n) j) []).length = n := (Found.Pnp2184.len_rvO _ []).trans ((Nat.add_zero _).trans hl)
  have hz : hasF (rvO (nthL (allBits n) j) []) = true := by
    cases e : hasF (rvO (nthL (allBits n) j) []) with
    | true => rfl
    | false =>
      have hf := lev_full _ e
      rw [hr, hrl] at hf
      rw [hf] at hj
      exact absurd hj (Nat.lt_irrefl _)
  have hu : nxR (nthL (allBits n) j) = rvO (inc (rvO (nthL (allBits n) j) [])) [] := by
    unfold nxR
    rw [revT_val, revT_val]
  show nthL (allBits (nthL (allBits n) j).length) (valF (nthL (allBits n) j) + 1) = _
  rw [hl, hv, hu]
  refine valF_inj _ _ ?_ ?_
  · rw [len_nth n (j + 1) hj, Found.Pnp2184.len_rvO, Found.Owf308.inc_len, hrl]
    rfl
  · rw [val_nth n (j + 1) hj]
    rw [rv_val, lev_inc _ hz, hr]
    show j + 1 = (j + 1) * 1 + 0
    rw [Nat.mul_one]

end Found.Pnp3384

#print axioms Found.Pnp3384.ar1
#print axioms Found.Pnp3384.ar3
#print axioms Found.Pnp3384.ar4
#print axioms Found.Pnp3384.ar5
#print axioms Found.Pnp3384.lev_rv
#print axioms Found.Pnp3384.rv_val
#print axioms Found.Pnp3384.lev_inc
#print axioms Found.Pnp3384.lev_full
#print axioms Found.Pnp3384.valF_lt
#print axioms Found.Pnp3384.valF_inj
#print axioms Found.Pnp3384.cf_nxR
#print axioms Found.Pnp3384.nx_eq
