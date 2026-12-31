/-
  lib/acc/AccRSCount.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3, step B2): the counting part of the
  Razborov–Smolensky probabilistic OR. For a 0/1 input x with at least one 1 and any residue r < p, exactly p^(n-1) of
  the p^n coefficient vectors a ∈ [0,p)^n give a·x ≡ r (mod p); in particular a random linear form misses OR(x) = 1
  (lands on 0) for exactly a 1/p fraction of the vectors, and an all-zero x always gives 0.
    sumN n f            f 0 + … + f (n-1)
    shift_md            Σ_{a<p} g(md p (a + d)) = Σ_{a<p} g(md p a)          (cyclic shift)
    one_hit             r < p  ⇒  Σ_{a<p} [md p (a + d) = r] = 1
    dotB x a            Σ_{i : x_i} a_i
    cntV p n P          Σ over a ∈ [0,p)^n of P a
    cnt_dot             some x_i true, r < p  ⇒  p · #{a : md p (d + a·x) = r} = p^n
    cnt_dot_zero        all x_i false  ⇒  #{a : md p (d + a·x) = md p d} = p^n
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCRT

namespace LibAccRSCount
open LibMod

/-- f 0 + … + f (n-1). -/
def sumN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumN n f + f n

/-- 0/1 value of a Boolean. -/
def ib : Bool → Nat
  | true => 1
  | false => 0

theorem sumN_congr (f g : Nat → Nat) (h : ∀ i, f i = g i) : ∀ n, sumN n f = sumN n g
  | 0 => rfl
  | n + 1 => by show sumN n f + f n = sumN n g + g n; rw [sumN_congr f g h n, h n]

theorem sumN_congr_lt (f g : Nat → Nat) : ∀ n, (∀ i, i < n → f i = g i) → sumN n f = sumN n g
  | 0, _ => rfl
  | n + 1, h => by
    show sumN n f + f n = sumN n g + g n
    rw [sumN_congr_lt f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumN_add (f g : Nat → Nat) : ∀ n, sumN n (fun i => f i + g i) = sumN n f + sumN n g
  | 0 => rfl
  | n + 1 => by
    show sumN n (fun i => f i + g i) + (f n + g n) = (sumN n f + f n) + (sumN n g + g n)
    rw [sumN_add f g n]; generalize sumN n f = A; generalize sumN n g = B; lib_nat

theorem sumN_const (c : Nat) : ∀ n, sumN n (fun _ => c) = n * c
  | 0 => (Nat.zero_mul c).symm
  | n + 1 => by show sumN n (fun _ => c) + c = (n + 1) * c; rw [sumN_const c n]; lib_nat

/-- Shifting the argument by one: Σ f(a+1) + f 0 = Σ f a + f n. -/
theorem sumN_succ (f : Nat → Nat) : ∀ n, sumN n (fun a => f (a + 1)) + f 0 = sumN n f + f n
  | 0 => rfl
  | n + 1 => by
    show sumN n (fun a => f (a + 1)) + f (n + 1) + f 0 = sumN n f + f n + f (n + 1)
    have ih := sumN_succ f n
    calc sumN n (fun a => f (a + 1)) + f (n + 1) + f 0
        = (sumN n (fun a => f (a + 1)) + f 0) + f (n + 1) := Nat.add_right_comm _ _ _
      _ = sumN n f + f n + f (n + 1) := by rw [ih]

theorem add_cancel_r {x y : Nat} : ∀ {c : Nat}, x + c = y + c → x = y
  | 0, h => h
  | _ + 1, h => add_cancel_r (Nat.succ.inj h)

/-- A sum over a full period is invariant under the shift a ↦ a + 1. -/
theorem sumN_cyc (F : Nat → Nat) (n : Nat) (h : F n = F 0) : sumN n (fun a => F (a + 1)) = sumN n F :=
  add_cancel_r (by rw [sumN_succ F n, h])

/-- **Cyclic shift.** -/
theorem shift_md {p : Nat} (hp : 0 < p) (g : Nat → Nat) : ∀ d, sumN p (fun a => g (md p (a + d))) = sumN p (fun a => g (md p a))
  | 0 => rfl
  | d + 1 => by
    have e : sumN p (fun a => g (md p (a + (d + 1)))) = sumN p (fun a => (fun b => g (md p (b + d))) (a + 1)) :=
      sumN_congr _ _ (fun a => by show g (md p (a + (d + 1))) = g (md p (a + 1 + d)); rw [Nat.succ_add]; rfl) p
    rw [e, sumN_cyc (fun b => g (md p (b + d))) p (by
      show g (md p (p + d)) = g (md p (0 + d))
      rw [Nat.zero_add, Nat.add_comm p d, show d + p = d + p * 1 from by rw [Nat.mul_one], md_add_mul hp])]
    exact shift_md hp g d

theorem ne_beq {x r : Nat} (h : x ≠ r) : Nat.beq x r = false := by
  cases e : Nat.beq x r with
  | false => rfl
  | true => exact absurd (beq_true e) h

theorem sum_eq_lo (r : Nat) : ∀ n, n ≤ r → sumN n (fun a => ib (Nat.beq a r)) = 0
  | 0, _ => rfl
  | n + 1, h => by
    show sumN n (fun a => ib (Nat.beq a r)) + ib (Nat.beq n r) = 0
    rw [sum_eq_lo r n (Nat.le_of_succ_le h), ne_beq (Nat.ne_of_lt h)]; rfl

theorem sum_eq_hi (r : Nat) : ∀ k, sumN (r + 1 + k) (fun a => ib (Nat.beq a r)) = 1
  | 0 => by
    show sumN r (fun a => ib (Nat.beq a r)) + ib (Nat.beq r r) = 1
    rw [sum_eq_lo r r (Nat.le_refl r), beq_self]; rfl
  | k + 1 => by
    show sumN (r + 1 + k) (fun a => ib (Nat.beq a r)) + ib (Nat.beq (r + 1 + k) r) = 1
    rw [sum_eq_hi r k, ne_beq (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self r) (Nat.le_add_right (r + 1) k)))]; rfl

/-- **Exactly one residue hits r.** -/
theorem one_hit {p : Nat} (hp : 0 < p) {r : Nat} (hr : r < p) (d : Nat) : sumN p (fun a => ib (Nat.beq (md p (a + d)) r)) = 1 := by
  rw [shift_md hp (fun b => ib (Nat.beq b r)) d,
    sumN_congr_lt _ (fun a => ib (Nat.beq a r)) p (fun a ha => by show ib (Nat.beq (md p a) r) = _; rw [md_of_lt hp ha])]
  match Nat.le.dest hr with
  | ⟨k, hk⟩ => rw [← hk]; exact sum_eq_hi r k

/-- First entry (0 for the empty list) and the rest. -/
def hd : List Nat → Nat
  | [] => 0
  | a :: _ => a
def tl : List Nat → List Nat
  | [] => []
  | _ :: as => as

/-- Σ_{i : x_i} a_i. -/
def dotB : List Bool → List Nat → Nat
  | [], _ => 0
  | b :: bs, as => cond b (hd as) 0 + dotB bs (tl as)

/-- Σ over a ∈ [0,p)^n of P a. -/
def cntV (p : Nat) : Nat → (List Nat → Nat) → Nat
  | 0, P => P []
  | n + 1, P => sumN p (fun a => cntV p n (fun as => P (a :: as)))

/-- Some entry true. -/
def anyT : List Bool → Bool
  | [] => false
  | b :: bs => (b || anyT bs)

theorem cntV_congr (p : Nat) : ∀ n (P Q : List Nat → Nat), (∀ a, P a = Q a) → cntV p n P = cntV p n Q
  | 0, _, _, h => h []
  | n + 1, _, _, h => sumN_congr _ _ (fun a => cntV_congr p n _ _ (fun as => h (a :: as))) p

theorem cntV_add (p : Nat) : ∀ n (P Q : List Nat → Nat), cntV p n (fun a => P a + Q a) = cntV p n P + cntV p n Q
  | 0, _, _ => rfl
  | n + 1, P, Q => by
    show sumN p (fun a => cntV p n (fun as => P (a :: as) + Q (a :: as))) =
      sumN p (fun a => cntV p n (fun as => P (a :: as))) + sumN p (fun a => cntV p n (fun as => Q (a :: as)))
    rw [sumN_congr _ _ (fun a => cntV_add p n (fun as => P (a :: as)) (fun as => Q (a :: as))) p, sumN_add]

theorem cntV_const (p c : Nat) : ∀ n, cntV p n (fun _ => c) = p ^ n * c
  | 0 => (Nat.one_mul c).symm
  | n + 1 => by
    show sumN p (fun _ => cntV p n (fun _ => c)) = p ^ (n + 1) * c
    rw [cntV_const p c n, sumN_const, Nat.pow_succ]; generalize p ^ n = x; lib_nat

theorem cntV_sumN (p n : Nat) (G : Nat → List Nat → Nat) : ∀ m,
    cntV p n (fun as => sumN m (fun a => G a as)) = sumN m (fun a => cntV p n (G a))
  | 0 => by rw [show (0 : Nat) = p ^ n * 0 from (Nat.mul_zero _).symm]; exact cntV_const p 0 n
  | m + 1 => by
    show cntV p n (fun as => sumN m (fun a => G a as) + G m as) = sumN m (fun a => cntV p n (G a)) + cntV p n (G m)
    rw [cntV_add, cntV_sumN p n G m]

/-- **Counting part of the probabilistic OR.** If some x_i is true, then for every r < p and shift d exactly p^(n-1)
    of the vectors a ∈ [0,p)^n (n = |x|) give md p (d + a·x) = r. -/
theorem cnt_dot {p : Nat} (hp : 0 < p) {r : Nat} (hr : r < p) : ∀ (x : List Bool) (d : Nat), anyT x = true →
    p * cntV p x.length (fun a => ib (Nat.beq (md p (d + dotB x a)) r)) = p ^ x.length
  | [], _, h => Bool.noConfusion h
  | true :: bs, d, _ => by
    show p * sumN p (fun a => cntV p bs.length (fun as => ib (Nat.beq (md p (d + (a + dotB bs as))) r))) = p ^ (bs.length + 1)
    rw [← cntV_sumN p bs.length (fun a as => ib (Nat.beq (md p (d + (a + dotB bs as))) r)) p,
      cntV_congr p bs.length _ (fun _ => 1) (fun as => by
        show sumN p (fun a => ib (Nat.beq (md p (d + (a + dotB bs as))) r)) = 1
        rw [sumN_congr _ (fun a => ib (Nat.beq (md p (a + (d + dotB bs as))) r))
          (fun a => by rw [show d + (a + dotB bs as) = a + (d + dotB bs as) from by
            generalize dotB bs as = D; lib_nat]) p]
        exact one_hit hp hr _),
      cntV_const, Nat.pow_succ, Nat.mul_one, Nat.mul_comm]
  | false :: bs, d, h => by
    show p * sumN p (fun a => cntV p bs.length (fun as => ib (Nat.beq (md p (d + (0 + dotB bs as))) r))) = p ^ (bs.length + 1)
    have ih := cnt_dot hp hr bs d h
    rw [sumN_congr _ (fun _ => cntV p bs.length (fun as => ib (Nat.beq (md p (d + dotB bs as)) r)))
      (fun a => cntV_congr p bs.length _ _ (fun as => by rw [Nat.zero_add])) p, sumN_const, Nat.pow_succ, ← ih]
    generalize cntV p bs.length (fun as => ib (Nat.beq (md p (d + dotB bs as)) r)) = C; lib_nat

/-- All entries false: every vector gives the shift d itself. -/
theorem dot_zero : ∀ (x : List Bool) (a : List Nat), anyT x = false → dotB x a = 0
  | [], _, _ => rfl
  | false :: bs, a, h => by show 0 + dotB bs (tl a) = 0; rw [Nat.zero_add]; exact dot_zero bs (tl a) h
  | true :: _, _, h => Bool.noConfusion h

theorem cnt_dot_zero (p : Nat) (x : List Bool) (d : Nat) (h : anyT x = false) :
    cntV p x.length (fun a => ib (Nat.beq (md p (d + dotB x a)) (md p d))) = p ^ x.length := by
  rw [cntV_congr p x.length _ (fun _ => 1) (fun a => by rw [dot_zero x a h, Nat.add_zero, beq_self]; rfl),
    cntV_const, Nat.mul_one]

end LibAccRSCount

#print axioms LibAccRSCount.sumN_cyc
#print axioms LibAccRSCount.shift_md
#print axioms LibAccRSCount.one_hit
#print axioms LibAccRSCount.cntV_sumN
#print axioms LibAccRSCount.cnt_dot
#print axioms LibAccRSCount.cnt_dot_zero

#print axioms LibAccRSCount.sumN_congr
#print axioms LibAccRSCount.sumN_congr_lt
#print axioms LibAccRSCount.sumN_add
#print axioms LibAccRSCount.sumN_const
#print axioms LibAccRSCount.sumN_succ
#print axioms LibAccRSCount.add_cancel_r
#print axioms LibAccRSCount.ne_beq
#print axioms LibAccRSCount.sum_eq_lo
#print axioms LibAccRSCount.sum_eq_hi
#print axioms LibAccRSCount.cntV_congr
#print axioms LibAccRSCount.cntV_add
#print axioms LibAccRSCount.cntV_const
#print axioms LibAccRSCount.dot_zero
