/-
  ym/PsdSos — T45C-g1 step 18 (polynomial model, tool for the positivity of the product Haar integral): a symmetric
  positive semidefinite matrix over an ordered field with decidable zero is a nonnegative combination of squares of
  linear forms (LDLᵀ by peeling the first index):
      ∀ a,  Σ_{j,k<n} a_j a_k M_jk  =  Σ_{(d,l) ∈ D} d · (Σ_{j<n} l_j a_j)²,     d ≥ 0.
    qf_peel     q_M(a) = a₀² M₀₀ + 2 a₀ S + q_{M′}(a′),  S = Σ_j a_{j+1} M_{0,j+1}
    qf_schur    M₀₀ = m ≠ 0:  q_M(a) = m (a₀ + S/m)² + q_{M″}(a′),  M″ = M′ − c cᵀ/m   (Schur complement)
    cross_zero  M₀₀ = 0 and q_M ≥ 0  ⇒  S = 0 for every a′
    psd_sos     the decomposition
  Lean 4 core only, no axioms.
-/
import YMChain
import lib.RingTac

namespace PsdSos

open YMChain

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- Σ_{j<n} f j, peeling the first index -/
def sumN (f : Nat → R) : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (f 0) (sumN (fun j => f (j + 1)) n)

theorem sumN_congr : ∀ (n : Nat) (f g : Nat → R), (∀ j, f j = g j) → sumN K f n = sumN K g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, e => by
    show K.add (f 0) (sumN K (fun j => f (j + 1)) n) = K.add (g 0) (sumN K (fun j => g (j + 1)) n)
    rw [e 0, sumN_congr n _ _ (fun j => e (j + 1))]

theorem sumN_add : ∀ (n : Nat) (f g : Nat → R), sumN K (fun j => K.add (f j) (g j)) n = K.add (sumN K f n) (sumN K g n)
  | 0, _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | n + 1, f, g => by
    show K.add (K.add (f 0) (g 0)) (sumN K (fun j => K.add (f (j + 1)) (g (j + 1))) n) =
      K.add (K.add (f 0) (sumN K (fun j => f (j + 1)) n)) (K.add (g 0) (sumN K (fun j => g (j + 1)) n))
    rw [sumN_add n]
    generalize sumN K (fun j => f (j + 1)) n = A; generalize sumN K (fun j => g (j + 1)) n = B
    lib_ring

theorem sumN_mul (c : R) : ∀ (n : Nat) (f : Nat → R), sumN K (fun j => K.mul c (f j)) n = K.mul c (sumN K f n)
  | 0, _ => by show K.zero = K.mul c K.zero; lib_ring
  | n + 1, f => by
    show K.add (K.mul c (f 0)) (sumN K (fun j => K.mul c (f (j + 1))) n) =
      K.mul c (K.add (f 0) (sumN K (fun j => f (j + 1)) n))
    rw [sumN_mul c n]
    generalize sumN K (fun j => f (j + 1)) n = A
    lib_ring

/-- the quadratic form Σ_{j,k<n} a_j a_k M_jk -/
def qf (M : Nat → Nat → R) (n : Nat) (a : Nat → R) : R :=
  sumN K (fun j => K.mul (a j) (sumN K (fun k => K.mul (a k) (M j k)) n)) n

/-- the cross term S = Σ_j a_{j+1} M_{0,j+1} -/
def crossS (M : Nat → Nat → R) (n : Nat) (a : Nat → R) : R := sumN K (fun j => K.mul (a (j + 1)) (M 0 (j + 1))) n

/-- the cross term for a shifted vector: Σ_k b_k M_{0,k+1} -/
def crossB (M : Nat → Nat → R) (n : Nat) (b : Nat → R) : R := sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n

/-- the lower-right block M′ -/
def lowM (M : Nat → Nat → R) : Nat → Nat → R := fun j k => M (j + 1) (k + 1)

/-- **peeling the first index** -/
theorem qf_peel (M : Nat → Nat → R) (hs : ∀ j k, M j k = M k j) (n : Nat) (a : Nat → R) :
    qf K M (n + 1) a = K.add (K.add (K.mul (K.mul (a 0) (a 0)) (M 0 0))
      (K.mul (K.add (crossS K M n a) (crossS K M n a)) (a 0))) (qf K (lowM M) n (fun j => a (j + 1))) := by
  show K.add (K.mul (a 0) (K.add (K.mul (a 0) (M 0 0)) (sumN K (fun k => K.mul (a (k + 1)) (M 0 (k + 1))) n)))
      (sumN K (fun j => K.mul (a (j + 1)) (K.add (K.mul (a 0) (M (j + 1) 0))
        (sumN K (fun k => K.mul (a (k + 1)) (M (j + 1) (k + 1))) n))) n) = _
  rw [sumN_congr K n (fun j => K.mul (a (j + 1)) (K.add (K.mul (a 0) (M (j + 1) 0))
        (sumN K (fun k => K.mul (a (k + 1)) (M (j + 1) (k + 1))) n)))
      (fun j => K.add (K.mul (a 0) (K.mul (a (j + 1)) (M 0 (j + 1))))
      (K.mul (a (j + 1)) (sumN K (fun k => K.mul (a (k + 1)) (M (j + 1) (k + 1))) n))) (fun j => by
        rw [hs (j + 1) 0]
        generalize sumN K (fun k => K.mul (a (k + 1)) (M (j + 1) (k + 1))) n = T
        lib_ring),
    sumN_add, sumN_mul]
  show K.add (K.mul (a 0) (K.add (K.mul (a 0) (M 0 0)) (crossS K M n a)))
      (K.add (K.mul (a 0) (crossS K M n a)) (qf K (lowM M) n (fun j => a (j + 1)))) = _
  generalize crossS K M n a = S; generalize qf K (lowM M) n (fun j => a (j + 1)) = Q
  lib_ring

/-- the Schur complement M″ = M′ − c cᵀ/m, c_j = M_{0,j+1} -/
def schur (M : Nat → Nat → R) (im : R) : Nat → Nat → R :=
  fun j k => K.add (M (j + 1) (k + 1)) (K.neg (K.mul (K.mul (M 0 (j + 1)) (M 0 (k + 1))) im))

theorem qf_schur_low (M : Nat → Nat → R) (im : R) (n : Nat) (b : Nat → R) :
    qf K (schur K M im) n b = K.add (qf K (lowM M) n b)
      (K.neg (K.mul (K.mul (crossB K M n b) (crossB K M n b)) im)) := by
  unfold qf crossB
  rw [sumN_congr K n _ (fun j => K.add (K.mul (b j) (sumN K (fun k => K.mul (b k) (lowM M j k)) n))
      (K.mul (K.neg (K.mul (M 0 (j + 1)) im)) (K.mul (b j) (sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n))))
    (fun j => by
      show K.mul (b j) (sumN K (fun k => K.mul (b k) (K.add (M (j + 1) (k + 1))
        (K.neg (K.mul (K.mul (M 0 (j + 1)) (M 0 (k + 1))) im)))) n) = _
      rw [sumN_congr K n _ (fun k => K.add (K.mul (b k) (M (j + 1) (k + 1)))
          (K.mul (K.neg (K.mul (M 0 (j + 1)) im)) (K.mul (b k) (M 0 (k + 1))))) (fun k => by
            generalize M (j + 1) (k + 1) = x; generalize M 0 (j + 1) = y; generalize M 0 (k + 1) = z
            lib_ring),
        sumN_add, sumN_mul]
      show K.mul (b j) (K.add (sumN K (fun k => K.mul (b k) (lowM M j k)) n) _) = _
      generalize sumN K (fun k => K.mul (b k) (lowM M j k)) n = A
      generalize sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n = B
      generalize M 0 (j + 1) = y
      lib_ring),
    sumN_add]
  rw [sumN_congr K n (fun j => K.mul (K.neg (K.mul (M 0 (j + 1)) im)) (K.mul (b j) (sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n)))
      (fun j => K.mul (K.neg (K.mul (sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n) im)) (K.mul (b j) (M 0 (j + 1))))
      (fun j => by
        generalize sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n = B
        generalize M 0 (j + 1) = y
        lib_ring),
    sumN_mul]
  generalize sumN K (fun k => K.mul (b k) (M 0 (k + 1))) n = B
  lib_ring

/-- **the Schur step** (m ≠ 0, m · im = 1) -/
theorem qf_schur (M : Nat → Nat → R) (hs : ∀ j k, M j k = M k j) (im : R) (hmi : K.mul (M 0 0) im = K.one)
    (n : Nat) (a : Nat → R) :
    qf K M (n + 1) a = K.add (K.mul (M 0 0) (K.mul (K.add (a 0) (K.mul im (crossS K M n a)))
      (K.add (a 0) (K.mul im (crossS K M n a))))) (qf K (schur K M im) n (fun j => a (j + 1))) := by
  rw [qf_peel K M hs n a, qf_schur_low K M im n (fun j => a (j + 1))]
  have e : crossB K M n (fun j => a (j + 1)) = crossS K M n a := rfl
  rw [e]
  generalize crossS K M n a = S; generalize qf K (lowM M) n (fun j => a (j + 1)) = Q
  generalize M 0 0 = m at hmi ⊢
  have t : K.add (K.mul m (K.mul (K.add (a 0) (K.mul im S)) (K.add (a 0) (K.mul im S))))
      (K.add Q (K.neg (K.mul (K.mul S S) im))) =
      K.add (K.add (K.mul (K.mul (a 0) (a 0)) m) (K.mul (K.add S S) (K.mul (a 0) (K.mul m im))))
        (K.add Q (K.add (K.mul (K.mul (K.mul S S) im) (K.mul m im)) (K.neg (K.mul (K.mul S S) im)))) := by
    lib_ring
  rw [t, hmi]
  lib_ring

/-! ## the case M₀₀ = 0 -/

section
variable (inv : R → R) (mul_inv : ∀ a, a ≠ K.zero → K.mul a (inv a) = K.one)
  (dec : ∀ a : R, a = K.zero ∨ a ≠ K.zero) (h10 : K.one ≠ K.zero)

theorem one_le_two (h1 : O.le K.zero K.one) : O.le K.one (K.add K.one K.one) := by
  have := O.add_le_add _ _ _ _ (O.le_refl K.one) h1
  rw [show K.add K.one K.zero = K.one from by lib_ring] at this
  exact this

include h10 in
theorem two_ne (h1 : O.le K.zero K.one) : K.add K.one K.one ≠ K.zero := fun e => by
  have a := one_le_two K O h1; rw [e] at a; exact h10 (O.le_antisymm _ _ a h1)

include h10 in
theorem not_neg_one (h1 : O.le K.zero K.one) : ¬ O.le K.zero (K.neg K.one) := fun h => by
  have := O.add_le_add _ _ _ _ h (O.le_refl K.one)
  rw [show K.add K.zero K.one = K.one from by lib_ring, show K.add (K.neg K.one) K.one = K.zero from by lib_ring] at this
  exact h10 (O.le_antisymm _ _ this h1)

include h10 in
theorem dbl_ne (h1 : O.le K.zero K.one) (S : R) (hS : S ≠ K.zero) : K.add S S ≠ K.zero := fun e => by
  have e2 : K.mul (K.add K.one K.one) S = K.zero := by rw [← e]; lib_ring
  exact hS (O.pos_mul_eq_zero _ _ (O.le_trans _ _ _ h1 (one_le_two K O h1)) (two_ne K O h10 h1) e2)

/-- the vector (t, b) -/
def consV (t : R) (b : Nat → R) : Nat → R
  | 0 => t
  | j + 1 => b j

include mul_inv dec h10 in
/-- **M₀₀ = 0 and q_M ≥ 0 force the cross term to vanish** -/
theorem cross_zero (h1 : O.le K.zero K.one) (M : Nat → Nat → R) (hs : ∀ j k, M j k = M k j) (n : Nat)
    (hpsd : ∀ u, O.le K.zero (qf K M (n + 1) u)) (h0 : M 0 0 = K.zero) (b : Nat → R) :
    crossB K M n b = K.zero := by
  cases dec (crossB K M n b) with
  | inl h => exact h
  | inr hS =>
    exfalso
    let S := crossB K M n b
    let q := qf K (lowM M) n b
    let t := K.mul (K.neg (K.add q K.one)) (inv (K.add S S))
    have hp := hpsd (consV t b)
    rw [qf_peel K M hs n] at hp
    have e1 : crossS K M n (consV t b) = S := rfl
    have e2 : qf K (lowM M) n (fun j => consV t b (j + 1)) = q := rfl
    rw [e1, e2, h0] at hp
    have hi := mul_inv (K.add S S) (dbl_ne K O h10 h1 S hS)
    have e3 : K.add (K.add (K.mul (K.mul t t) K.zero) (K.mul (K.add S S) t)) q = K.neg K.one := by
      show K.add (K.add (K.mul (K.mul t t) K.zero) (K.mul (K.add S S) (K.mul (K.neg (K.add q K.one)) (inv (K.add S S))))) q = _
      have t1 : K.add (K.add (K.mul (K.mul t t) K.zero) (K.mul (K.add S S) (K.mul (K.neg (K.add q K.one)) (inv (K.add S S))))) q =
          K.add (K.mul (K.neg (K.add q K.one)) (K.mul (K.add S S) (inv (K.add S S)))) q := by
        generalize K.mul t t = tt; generalize inv (K.add S S) = iv
        lib_ring
      rw [t1, hi]
      lib_ring
    have hp' : O.le K.zero (K.add (K.add (K.mul (K.mul t t) K.zero) (K.mul (K.add S S) t)) q) := hp
    rw [e3] at hp'
    exact not_neg_one K O h10 h1 hp'

/-! ## the decomposition -/

/-- the linear form Σ_{j<n} l_j a_j -/
def lin (l : Nat → R) (n : Nat) (a : Nat → R) : R := sumN K (fun j => K.mul (l j) (a j)) n

/-- Σ_{(d,l) ∈ D} d (l·a)² -/
def sosV (D : List (R × (Nat → R))) (n : Nat) (a : Nat → R) : R :=
  D.foldr (fun p acc => K.add (K.mul p.1 (K.mul (lin K p.2 n a) (lin K p.2 n a))) acc) K.zero

def liftD (D : List (R × (Nat → R))) : List (R × (Nat → R)) := D.map (fun p => (p.1, consV K.zero p.2))

theorem lin_lift (l : Nat → R) (n : Nat) (a : Nat → R) :
    lin K (consV K.zero l) (n + 1) a = lin K l n (fun j => a (j + 1)) := by
  show K.add (K.mul K.zero (a 0)) (sumN K (fun j => K.mul (l j) (a (j + 1))) n) =
    sumN K (fun j => K.mul (l j) (a (j + 1))) n
  generalize sumN K (fun j => K.mul (l j) (a (j + 1))) n = A
  show K.add (K.mul K.zero (a 0)) A = A
  lib_ring

theorem sosV_lift (n : Nat) (a : Nat → R) : ∀ D : List (R × (Nat → R)),
    sosV K (liftD K D) (n + 1) a = sosV K D n (fun j => a (j + 1))
  | [] => rfl
  | p :: D => by
    show K.add (K.mul p.1 (K.mul (lin K (consV K.zero p.2) (n + 1) a) (lin K (consV K.zero p.2) (n + 1) a)))
        (sosV K (liftD K D) (n + 1) a) = K.add (K.mul p.1 (K.mul (lin K p.2 n (fun j => a (j + 1))) (lin K p.2 n (fun j => a (j + 1)))))
        (sosV K D n (fun j => a (j + 1)))
    rw [lin_lift, sosV_lift n a D]

theorem liftD_nn (D : List (R × (Nat → R))) (h : ∀ p, p ∈ D → O.le K.zero p.1) :
    ∀ p, p ∈ liftD K D → O.le K.zero p.1 := by
  induction D with
  | nil => intro p hp; nomatch hp
  | cons q D ih =>
    intro p hp
    cases hp with
    | head => exact h q (List.Mem.head _)
    | tail _ hp' => exact ih (fun p' hp'' => h p' (List.Mem.tail _ hp'')) p hp'

theorem sumN_zmul (n : Nat) (f : Nat → R) : sumN K (fun j => K.mul K.zero (f j)) n = K.zero := by
  rw [sumN_mul]; lib_ring

include mul_inv dec h10 in
/-- **LDLᵀ: a symmetric positive semidefinite form is a nonnegative sum of squares of linear forms** -/
theorem psd_sos (h1 : O.le K.zero K.one) : ∀ (n : Nat) (M : Nat → Nat → R), (∀ j k, M j k = M k j) →
    (∀ u, O.le K.zero (qf K M n u)) →
    ∃ D : List (R × (Nat → R)), (∀ p, p ∈ D → O.le K.zero p.1) ∧ ∀ a, qf K M n a = sosV K D n a
  | 0, _, _, _ => ⟨[], (fun _ hp => nomatch hp), fun _ => rfl⟩
  | n + 1, M, hs, hpsd => by
    have hsL : ∀ j k, lowM M j k = lowM M k j := fun j k => hs (j + 1) (k + 1)
    cases dec (M 0 0) with
    | inl h0 =>
      have pL : ∀ v, O.le K.zero (qf K (lowM M) n v) := fun v => by
        have hp := hpsd (consV K.zero v)
        rw [qf_peel K M hs n, h0] at hp
        have e : K.add (K.add (K.mul (K.mul (consV K.zero v 0) (consV K.zero v 0)) K.zero)
            (K.mul (K.add (crossS K M n (consV K.zero v)) (crossS K M n (consV K.zero v))) (consV K.zero v 0)))
            (qf K (lowM M) n (fun j => consV K.zero v (j + 1))) = qf K (lowM M) n v := by
          show K.add (K.add (K.mul (K.mul K.zero K.zero) K.zero)
            (K.mul (K.add (crossS K M n (consV K.zero v)) (crossS K M n (consV K.zero v))) K.zero))
            (qf K (lowM M) n v) = _
          generalize crossS K M n (consV K.zero v) = S; generalize qf K (lowM M) n v = Q
          lib_ring
        rw [e] at hp; exact hp
      obtain ⟨D, hD, hDa⟩ := psd_sos h1 n (lowM M) hsL pL
      refine ⟨liftD K D, liftD_nn K O D hD, fun a => ?_⟩
      rw [qf_peel K M hs n, h0, sosV_lift]
      have hc : crossS K M n a = K.zero := cross_zero K O inv mul_inv dec h10 h1 M hs n hpsd h0 (fun j => a (j + 1))
      rw [hc, ← hDa]
      generalize qf K (lowM M) n (fun j => a (j + 1)) = Q
      lib_ring
    | inr hm =>
      let im := inv (M 0 0)
      have hmi : K.mul (M 0 0) im = K.one := mul_inv _ hm
      have hm0 : O.le K.zero (M 0 0) := by
        have hp := hpsd (consV K.one (fun _ => K.zero))
        rw [qf_peel K M hs n] at hp
        have e1 : crossS K M n (consV K.one (fun _ => K.zero)) = K.zero := sumN_zmul K n _
        have e2 : qf K (lowM M) n (fun j => consV K.one (fun _ => K.zero) (j + 1)) = K.zero := sumN_zmul K n _
        rw [e1, e2] at hp
        have e3 : K.add (K.add (K.mul (K.mul (consV K.one (fun _ => K.zero) 0) (consV K.one (fun _ => K.zero) 0)) (M 0 0))
            (K.mul (K.add K.zero K.zero) (consV K.one (fun _ => K.zero) 0))) K.zero = M 0 0 := by
          show K.add (K.add (K.mul (K.mul K.one K.one) (M 0 0)) (K.mul (K.add K.zero K.zero) K.one)) K.zero = _
          lib_ring
        rw [e3] at hp; exact hp
      have hsS : ∀ j k, schur K M im j k = schur K M im k j := fun j k => by
        show K.add (M (j + 1) (k + 1)) (K.neg (K.mul (K.mul (M 0 (j + 1)) (M 0 (k + 1))) im)) =
          K.add (M (k + 1) (j + 1)) (K.neg (K.mul (K.mul (M 0 (k + 1)) (M 0 (j + 1))) im))
        rw [hs (j + 1) (k + 1), K.mul_comm (M 0 (j + 1))]
      have pS : ∀ v, O.le K.zero (qf K (schur K M im) n v) := fun v => by
        have hp := hpsd (consV (K.neg (K.mul im (crossB K M n v))) v)
        rw [qf_schur K M hs im hmi n] at hp
        have e1 : crossS K M n (consV (K.neg (K.mul im (crossB K M n v))) v) = crossB K M n v := rfl
        rw [e1] at hp
        have e2 : K.add (K.mul (M 0 0) (K.mul (K.add (consV (K.neg (K.mul im (crossB K M n v))) v 0) (K.mul im (crossB K M n v)))
            (K.add (consV (K.neg (K.mul im (crossB K M n v))) v 0) (K.mul im (crossB K M n v)))))
            (qf K (schur K M im) n (fun j => consV (K.neg (K.mul im (crossB K M n v))) v (j + 1))) =
            qf K (schur K M im) n v := by
          show K.add (K.mul (M 0 0) (K.mul (K.add (K.neg (K.mul im (crossB K M n v))) (K.mul im (crossB K M n v)))
            (K.add (K.neg (K.mul im (crossB K M n v))) (K.mul im (crossB K M n v))))) (qf K (schur K M im) n v) = _
          generalize crossB K M n v = B; generalize qf K (schur K M im) n v = Q; generalize M 0 0 = m
          lib_ring
        rw [e2] at hp; exact hp
      obtain ⟨D, hD, hDa⟩ := psd_sos h1 n (schur K M im) hsS pS
      let L : Nat → R := consV K.one (fun j => K.mul im (M 0 (j + 1)))
      refine ⟨(M 0 0, L) :: liftD K D, fun p hp => ?_, fun a => ?_⟩
      · cases hp with
        | head => exact hm0
        | tail _ hp' => exact liftD_nn K O D hD p hp'
      · have hL : lin K L (n + 1) a = K.add (a 0) (K.mul im (crossS K M n a)) := by
          show K.add (K.mul K.one (a 0)) (sumN K (fun j => K.mul (K.mul im (M 0 (j + 1))) (a (j + 1))) n) = _
          rw [sumN_congr K n _ (fun j => K.mul im (K.mul (a (j + 1)) (M 0 (j + 1)))) (fun j => by
            generalize M 0 (j + 1) = y; generalize a (j + 1) = x; lib_ring), sumN_mul]
          show K.add (K.mul K.one (a 0)) (K.mul im (crossS K M n a)) = _
          lib_ring
        show qf K M (n + 1) a = K.add (K.mul (M 0 0) (K.mul (lin K L (n + 1) a) (lin K L (n + 1) a))) (sosV K (liftD K D) (n + 1) a)
        rw [qf_schur K M hs im hmi n a, hL, sosV_lift, hDa]

end

end PsdSos

#print axioms PsdSos.qf_peel
#print axioms PsdSos.qf_schur
#print axioms PsdSos.cross_zero
#print axioms PsdSos.psd_sos
