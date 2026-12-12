/-
  stmt/clay/AltFact — T45C-b3 size side: the alternating factorial convolution vanishes,
      sum_{a + b = n} (-1)^a / (a! b!) = 0   for n ≥ 1,
  in the convolution form CoefT.cv of t-coefficients of products (alt_zero).  It is the coefficient identity behind
  exp(-tX) exp(tX) = I and C(t)^2 + delta S(t)^2 = 1 for the exponential curves of SU(2).  Method: the closed form of
  the partial sums, cv u v i (j + 1) = (-1)^i / ((i + j + 1) i! j!) (by induction on i), whose last step cancels.
  Rational helpers: qN is additive and multiplicative, qN (n + 1) ≠ 0, inverses are multiplicative.
  Lean 4 core only, no axioms.
-/
import stmt.clay.CoefT

namespace Open.YangMillsC.AltFact

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.CoefT LibRing

/-! ## rational helpers -/

theorem qN_succ (n : Nat) : qN (n + 1) = ratR.add (qN n) ratR.one := by
  show normQ (Int.ofNat (n + 1)) 1 (Nat.succ_pos 0) = addQ (normQ (Int.ofNat n) 1 (Nat.succ_pos 0)) (normQ 1 1 (Nat.succ_pos 0))
  rw [add_nn]
  apply (normQ_eq_iff _ _ _ _ _ _).2
  show (Int.ofNat n + 1) * 1 = (Int.ofNat n * 1 + 1 * 1) * 1
  lib_int

theorem qN_zero : qN 0 = ratR.zero := rfl

theorem qN_add (a : Nat) : ∀ b, qN (a + b) = ratR.add (qN a) (qN b)
  | 0 => by show qN a = ratR.add (qN a) (qN 0); rw [qN_zero]; lib_ring
  | b + 1 => by
    show qN ((a + b) + 1) = ratR.add (qN a) (qN (b + 1))
    rw [qN_succ, qN_succ, qN_add a b]; lib_ring

theorem qN_mul (a b : Nat) : qN (a * b) = ratR.mul (qN a) (qN b) := by
  show normQ (Int.ofNat a * Int.ofNat b) 1 (Nat.succ_pos 0) = mulQ (normQ (Int.ofNat a) 1 (Nat.succ_pos 0)) (normQ (Int.ofNat b) 1 (Nat.succ_pos 0))
  rw [mul_nn]
  all_goals (apply (normQ_eq_iff _ _ _ _ _ _).2; rfl)

theorem qN_ne (n : Nat) : qN (n + 1) ≠ zeroQ := by
  intro h
  have h' := (normQ_eq_iff _ _ _ _ _ _).1 h
  exact Int.noConfusion h' (fun h3 => Nat.noConfusion h3)

theorem inv_r (x : Q) (hx : x ≠ zeroQ) : ratR.mul x (invQ x) = ratR.one := mul_invQ x hx

theorem mul_ne (x y : Q) (hx : x ≠ zeroQ) (hy : y ≠ zeroQ) : ratR.mul x y ≠ zeroQ := by
  intro h
  cases rat_noZD x y h with
  | inl h1 => exact hx h1
  | inr h2 => exact hy h2

theorem inv_mul (x y : Q) (hx : x ≠ zeroQ) (hy : y ≠ zeroQ) :
    invQ (ratR.mul x y) = ratR.mul (invQ x) (invQ y) := by
  have hxy := inv_r _ (mul_ne x y hx hy)
  calc invQ (ratR.mul x y)
      = ratR.mul (invQ (ratR.mul x y)) (ratR.mul (ratR.mul x (invQ x)) (ratR.mul y (invQ y))) := by
        rw [inv_r x hx, inv_r y hy]; lib_ring
    _ = ratR.mul (ratR.mul (ratR.mul x y) (invQ (ratR.mul x y))) (ratR.mul (invQ x) (invQ y)) := by lib_ring
    _ = ratR.mul (invQ x) (invQ y) := by rw [hxy]; lib_ring

theorem fact_ne : ∀ n, qN (factN n) ≠ zeroQ
  | 0 => qN_ne 0
  | n + 1 => by
    show qN ((n + 1) * factN n) ≠ zeroQ
    rw [qN_mul]; exact mul_ne _ _ (qN_ne n) (fact_ne n)

/-! ## the two sequences -/

def vF (b : Nat) : Q := invQ (qN (factN b))

def sgn : Nat → Q
  | 0 => ratR.one
  | a + 1 => ratR.neg (sgn a)

def uF (a : Nat) : Q := ratR.mul (sgn a) (vF a)

theorem vF_zero : vF 0 = ratR.one := rfl

theorem vF_succ (b : Nat) : vF (b + 1) = ratR.mul (invQ (qN (b + 1))) (vF b) := by
  show invQ (qN ((b + 1) * factN b)) = _
  rw [qN_mul, inv_mul _ _ (qN_ne b) (fact_ne b)]; rfl

theorem add_rc (i j : Nat) : i + 1 + j = i + j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih => show Nat.succ (i + 1 + j) = Nat.succ (i + j + 1); rw [ih]

/-- three inverses: 1/(A+B) (1/A + 1/B) = 1/(AB) in the form needed below -/
theorem key3 (A B N α β ν : Q) (hA : ratR.mul A α = ratR.one) (hB : ratR.mul B β = ratR.one)
    (hN : ratR.mul N ν = ratR.one) (hs : N = ratR.add A B) :
    ratR.add (ratR.mul ν α) (ratR.mul ν β) = ratR.mul α β := by
  calc ratR.add (ratR.mul ν α) (ratR.mul ν β)
      = ratR.add (ratR.mul (ratR.mul ν α) (ratR.mul B β)) (ratR.mul (ratR.mul ν β) (ratR.mul A α)) := by
        rw [hA, hB]; lib_ring
    _ = ratR.mul (ratR.mul α β) (ratR.mul ν (ratR.add A B)) := by lib_ring
    _ = ratR.mul (ratR.mul α β) (ratR.mul ν N) := by rw [hs]
    _ = ratR.mul (ratR.mul α β) (ratR.mul N ν) := by lib_ring
    _ = ratR.mul α β := by rw [hN]; lib_ring

/-- **the partial sums**: cv u v i (j + 1) = (-1)^i / ((i + j + 1) i! j!) -/
theorem partial_sum (i : Nat) : ∀ j, cv uF vF i (j + 1) =
    ratR.mul (sgn i) (ratR.mul (invQ (qN (i + j + 1))) (ratR.mul (vF i) (vF j))) := by
  induction i with
  | zero =>
    intro j
    show ratR.mul (ratR.mul (sgn 0) (vF 0)) (vF (j + 1)) = _
    rw [vF_succ, Nat.zero_add]
    lib_ring
  | succ i ih =>
    intro j
    show ratR.add (ratR.mul (uF (i + 1)) (vF (j + 1))) (cv uF vF i (j + 1 + 1)) = _
    rw [ih (j + 1)]
    have e1 : qN (i + (j + 1) + 1) = qN (i + j + 1 + 1) := rfl
    rw [e1, add_rc i j]
    have hs : qN (i + j + 1 + 1) = ratR.add (qN (i + 1)) (qN (j + 1)) := by
      rw [← qN_add]
      show qN (i + j + 1 + 1) = qN (Nat.succ (i + 1 + j))
      rw [add_rc i j]
    have k := key3 _ _ _ _ _ _ (inv_r _ (qN_ne i)) (inv_r _ (qN_ne j)) (inv_r _ (qN_ne (i + j + 1))) hs
    show ratR.add (ratR.mul (ratR.mul (ratR.neg (sgn i)) (vF (i + 1))) (vF (j + 1))) _ =
      ratR.mul (ratR.neg (sgn i)) _
    rw [vF_succ i, vF_succ j]
    generalize invQ (qN (i + 1)) = α at k ⊢
    generalize invQ (qN (j + 1)) = β at k ⊢
    generalize invQ (qN (i + j + 1 + 1)) = ν at k ⊢
    calc _ = ratR.add (ratR.mul (ratR.neg (sgn i)) (ratR.mul ν (ratR.mul (ratR.mul α (vF i)) (vF j))))
          (ratR.mul (ratR.mul (sgn i) (ratR.mul (vF i) (vF j)))
            (ratR.add (ratR.neg (ratR.mul α β)) (ratR.add (ratR.mul ν α) (ratR.mul ν β)))) := by lib_ring
      _ = ratR.add (ratR.mul (ratR.neg (sgn i)) (ratR.mul ν (ratR.mul (ratR.mul α (vF i)) (vF j))))
          (ratR.mul (ratR.mul (sgn i) (ratR.mul (vF i) (vF j)))
            (ratR.add (ratR.neg (ratR.mul α β)) (ratR.mul α β))) := by rw [k]
      _ = _ := by lib_ring

/-- **the alternating factorial convolution vanishes**: sum_{a+b=i+1} (-1)^a/(a! b!) = 0 -/
theorem alt_zero (i : Nat) : cv uF vF (i + 1) 0 = ratR.zero := by
  show ratR.add (ratR.mul (uF (i + 1)) (vF 0)) (cv uF vF i (0 + 1)) = _
  rw [partial_sum i 0]
  have e : qN (i + 0 + 1) = qN (i + 1) := rfl
  rw [e]
  show ratR.add (ratR.mul (ratR.mul (ratR.neg (sgn i)) (vF (i + 1))) (vF 0)) _ = _
  rw [vF_succ i, vF_zero]
  lib_ring

end Open.YangMillsC.AltFact

#print axioms Open.YangMillsC.AltFact.qN_succ
#print axioms Open.YangMillsC.AltFact.qN_zero
#print axioms Open.YangMillsC.AltFact.qN_add
#print axioms Open.YangMillsC.AltFact.qN_mul
#print axioms Open.YangMillsC.AltFact.qN_ne
#print axioms Open.YangMillsC.AltFact.inv_r
#print axioms Open.YangMillsC.AltFact.mul_ne
#print axioms Open.YangMillsC.AltFact.inv_mul
#print axioms Open.YangMillsC.AltFact.fact_ne
#print axioms Open.YangMillsC.AltFact.vF_zero
#print axioms Open.YangMillsC.AltFact.vF_succ
#print axioms Open.YangMillsC.AltFact.add_rc
#print axioms Open.YangMillsC.AltFact.key3
#print axioms Open.YangMillsC.AltFact.partial_sum
#print axioms Open.YangMillsC.AltFact.alt_zero
