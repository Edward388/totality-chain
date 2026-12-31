/-
  lib/acc/AccB2Aff.lean — T46 shared library, P vs NP cell 5' (round 1174, ladder X4 of W66xm3).
  Affine shift of the Walsh coefficients of the second count bit. lx m u is the pointwise xor of two masks,
  eps_mul: eps m x * eps u x = eps (lx m u) x. fT u x = b2(|x|) xor (u . x) as a 0/1 integer.
    aff_walsh: for m nonzero and m different from u, the Walsh coefficient of fT u at m equals the Walsh
      coefficient of b2 at lx m u (via 2 fT = 1 - eps u + 2 b2 eps u, sum_eps, orth, int2_cancel);
    aff_walsh3: for an even number of inputs this coefficient is 1 or 2 mod 3 (with AccB2Walsh.b2_walsh3).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccB2Walsh
namespace LibAccB2Aff
open LibAccWalsh3 LibAccB2Walsh

/-- Pointwise xor of two masks. -/
def lx : List Bool → List Bool → List Bool
  | [], _ => []
  | _ :: _, [] => []
  | a :: m, b :: u => xor a b :: lx m u

theorem ip_lx : ∀ (m u x : List Bool), m.length = u.length → ip (lx m u) x = xor (ip m x) (ip u x)
  | [], [], x, _ => by cases x <;> rfl
  | [], _ :: _, _, h => Nat.noConfusion h
  | _ :: _, [], _, h => Nat.noConfusion h
  | _ :: _, _ :: _, [], _ => rfl
  | a :: m, b :: u, c :: x, h => by
    show pxor (xor a b && c) (ip (lx m u) x) = xor (pxor (a && c) (ip m x)) (pxor (b && c) (ip u x))
    rw [ip_lx m u x (Nat.succ.inj h)]
    generalize ip m x = p; generalize ip u x = q
    cases a <;> cases b <;> cases c <;> cases p <;> cases q <;> rfl

theorem eps_mul (m u x : List Bool) (h : m.length = u.length) : eps m x * eps u x = eps (lx m u) x := by
  unfold eps; rw [ip_lx m u x h]
  generalize ip m x = p; generalize ip u x = q
  cases p <;> cases q <;> rfl

theorem len_lx : ∀ (m u : List Bool), m.length = u.length → (lx m u).length = m.length
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | _ :: m, _ :: u, h => by
    show (lx m u).length + 1 = m.length + 1
    rw [len_lx m u (Nat.succ.inj h)]

theorem cntT_lx : ∀ (m u : List Bool), m.length = u.length → eqB u m = false → 1 ≤ cntT (lx m u)
  | [], [], _, h => Bool.noConfusion h
  | [], _ :: _, h, _ => Nat.noConfusion h
  | _ :: _, [], h, _ => Nat.noConfusion h
  | false :: m, false :: u, hl, h => cntT_lx m u (Nat.succ.inj hl) h
  | true :: m, true :: u, hl, h => cntT_lx m u (Nat.succ.inj hl) h
  | false :: m, true :: _, _, _ => Nat.succ_le_succ (Nat.zero_le (cntT (lx m _)))
  | true :: m, false :: _, _, _ => Nat.succ_le_succ (Nat.zero_le (cntT (lx m _)))

/-- The 0/1 function b2(|x|) xor (u . x), as an integer. -/
def fT (u x : List Bool) : Int := get4 base (cntB x) + chi u x - 2 * get4 base (cntB x) * chi u x

theorem two_fT (m u x : List Bool) : 2 * (fT u x * eps m x) =
    eps m x + (-1) * (eps u x * eps m x) + 2 * (get4 base (cntB x) * (eps m x * eps u x)) := by
  have h := two_chi u x
  unfold fT
  generalize get4 base (cntB x) = b
  generalize eps m x = em
  calc 2 * ((b + chi u x - 2 * b * chi u x) * em) = (2 * b + 2 * chi u x - 2 * b * (2 * chi u x)) * em := by lib_int
    _ = (2 * b + (1 - eps u x) - 2 * b * (1 - eps u x)) * em := by rw [h]
    _ = em + (-1) * (eps u x * em) + 2 * (b * (em * eps u x)) := by generalize eps u x = eu; lib_int

theorem int2_cancel (a b : Int) (h : 2 * a = 2 * b) : a = b := by
  have hd : 2 * (a - b) = 0 := by
    calc 2 * (a - b) = 2 * a - 2 * b := by lib_int
      _ = 0 := by rw [h]; lib_int
  have h0 : a - b = 0 := by
    revert hd
    generalize a - b = d
    intro hd
    match d, hd with
    | Int.ofNat 0, _ => rfl
    | Int.ofNat (k + 1), hd => exact Int.noConfusion hd (fun e => Nat.noConfusion e)
    | Int.negSucc k, hd => exact Int.noConfusion hd
  calc a = (a - b) + b := by lib_int
    _ = b := by rw [h0]; lib_int

/-- **Affine shift.** For m nonzero and m different from u, the Walsh coefficient of b2 xor (u . x) at m equals the
    Walsh coefficient of b2 at m xor u. -/
theorem aff_walsh (n : Nat) (m u : List Bool) (hm : m.length = n) (hu : u.length = n)
    (h0 : eqB (zeros n) m = false) (hmu : eqB u m = false) :
    sumV n (fun x => fT u x * eps m x) = sumV n (fun x => get4 base (cntB x) * eps (lx m u) x) := by
  apply int2_cancel
  have hmu' : m.length = u.length := by rw [hm, hu]
  rw [← sumV_mul, sumV_congr n _ _ (fun x _ => two_fT m u x), sumV_add, sumV_add, sumV_mul, sumV_mul,
    sum_eps n m hm, h0, orth n u m hu hm, hmu]
  rw [sumV_congr n (fun x => get4 base (cntB x) * (eps m x * eps u x)) (fun x => get4 base (cntB x) * eps (lx m u) x)
    (fun x _ => by rw [eps_mul m u x hmu'])]
  show 0 + (-1) * 0 + 2 * sumV n (fun x => get4 base (cntB x) * eps (lx m u) x) =
    2 * sumV n (fun x => get4 base (cntB x) * eps (lx m u) x)
  generalize sumV n (fun x => get4 base (cntB x) * eps (lx m u) x) = z
  lib_int

/-- **F_3 form.** n even, m nonzero, m different from u: the Walsh coefficient of b2 xor (u . x) at m is 1 or 2 mod 3. -/
theorem aff_walsh3 (n : Nat) (hn : par n = false) (m u : List Bool) (hm : m.length = n) (hu : u.length = n)
    (h0 : eqB (zeros n) m = false) (hmu : eqB u m = false) :
    ∃ k : Int, sumV n (fun x => fT u x * eps m x) = 3 * k + 1 ∨ sumV n (fun x => fT u x * eps m x) = 3 * k + 2 := by
  rw [aff_walsh n m u hm hu h0 hmu]
  have hmu' : m.length = u.length := by rw [hm, hu]
  have hl : (lx m u).length = n := by rw [len_lx m u hmu', hm]
  have := b2_walsh3 (lx m u) (by rw [hl]; exact hn) (cntT_lx m u hmu' hmu)
  rw [hl] at this
  exact this

end LibAccB2Aff

#print axioms LibAccB2Aff.aff_walsh
#print axioms LibAccB2Aff.aff_walsh3
#print axioms LibAccB2Aff.ip_lx
#print axioms LibAccB2Aff.eps_mul
#print axioms LibAccB2Aff.len_lx
#print axioms LibAccB2Aff.cntT_lx
#print axioms LibAccB2Aff.two_fT
#print axioms LibAccB2Aff.int2_cancel
