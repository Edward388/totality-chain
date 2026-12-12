/-
  ym/GridCell — T45, G44 (middle range): turning a Nat certificate into the ring inequality on one cell.
  Part 1: rational powers. For x = k/D and e ≤ E:  x^e · D^E = k^e · D^{E−e} (as casts). Lean 4 core only, no axioms.
-/
import ym.GridQ
import lib.NatSub

namespace GridCell

open YMChain LinkIntegral SU2Char SmallQ

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem cN_pow (k : Nat) : ∀ e, pwR K (cN K k) e = cN K (k ^ e)
  | 0 => by show K.one = cN K 1; rw [SU2CharExp.cN_one]
  | e + 1 => by
    show K.mul (pwR K (cN K k) e) (cN K k) = cN K (k ^ e * k)
    rw [cN_pow k e, SU2CharExp.cN_mul]

theorem inv_pow_cancel (d i : R) (hi : K.mul d i = K.one) : ∀ e, K.mul (pwR K i e) (pwR K d e) = K.one
  | 0 => by show K.mul K.one K.one = K.one; rw [K.one_mul]
  | e + 1 => by
    show K.mul (K.mul (pwR K i e) i) (K.mul (pwR K d e) d) = K.one
    rw [show K.mul (K.mul (pwR K i e) i) (K.mul (pwR K d e) d) = K.mul (K.mul (pwR K i e) (pwR K d e)) (K.mul d i) by lib_ring,
      inv_pow_cancel d i hi e, hi, K.one_mul]

/-- x^e · D^E = cN (k^e · D^(E−e)) for x = k · D⁻¹, e ≤ E -/
theorem pw_rat (k D : Nat) (i : R) (hi : K.mul (cN K D) i = K.one) (e E : Nat) (h : e ≤ E) :
    K.mul (pwR K (K.mul (cN K k) i) e) (pwR K (cN K D) E) = cN K (k ^ e * D ^ (E - e)) := by
  have hE : E = e + (E - e) := (LibNatSub.add_sub_of_le h).symm
  rw [SU2CharExp.cN_mul, ← cN_pow, ← cN_pow, HeatDec.pw_mul_pw]
  conv => lhs; rw [hE]
  rw [GKS.pwR_add]
  have c := inv_pow_cancel K (cN K D) i hi e
  generalize pwR K (cN K k) e = A; generalize pwR K (cN K D) (E - e) = B
  rw [show K.mul (K.mul A (pwR K i e)) (K.mul (pwR K (cN K D) e) B) = K.mul (K.mul A B) (K.mul (pwR K i e) (pwR K (cN K D) e)) by lib_ring, c]
  lib_ring

def cNn (m : Nat) : Nat := 4 * ((m + 1) * (m + 2))
def eNn (m : Nat) : Nat := 4 * ((m + 1) * (m + 1)) + 4 * (m + 1) + 1
def cPn (m : Nat) : Nat := 4 * ((m + 1) * (m + 1))
def ePn (m : Nat) : Nat := 4 * ((m + 1) * (m + 1)) + 2

/-- Σ_{j<n} c(m+j) k^{e(m+j)} D^{E − e(m+j)} -/
def natS (c e : Nat → Nat) (k D E : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | m, n + 1 => c m * (k ^ e m * D ^ (E - e m)) + natS c e k D E (m + 1) n

/-- generic term c(m)·x^{e(m)} -/
def tm (c e : Nat → Nat) (x : R) (m : Nat) : R := K.mul (cN K (c m)) (pwR K x (e m))

theorem natS_cast (c e : Nat → Nat) (k D E : Nat) (i : R) (hi : K.mul (cN K D) i = K.one) :
    ∀ n m, (∀ j, j < n → e (m + j) ≤ E) →
      K.mul (sumF K (tm K c e (K.mul (cN K k) i)) m n) (pwR K (cN K D) E) = cN K (natS c e k D E m n)
  | 0, m, _ => by show K.mul K.zero _ = K.zero; rw [K.mul_comm, DetChain.mul_zero]
  | n + 1, m, h => by
    have ih := natS_cast c e k D E i hi n (m + 1) (fun j hj => by
      rw [show m + 1 + j = m + (j + 1) by lib_nat]; exact h (j + 1) (Nat.succ_lt_succ hj))
    have p := pw_rat K k D i hi (e m) E (by have := h 0 (Nat.succ_pos n); rw [Nat.add_zero] at this; exact this)
    show K.mul (K.add (K.mul (cN K (c m)) (pwR K (K.mul (cN K k) i) (e m))) (sumF K (tm K c e (K.mul (cN K k) i)) (m + 1) n))
      (pwR K (cN K D) E) = cN K (c m * (k ^ e m * D ^ (E - e m)) + natS c e k D E (m + 1) n)
    rw [cN_add, SU2CharExp.cN_mul, ← p, ← ih]
    lib_ring

theorem tN_eq (Q : R) (m : Nat) : tN K Q m = tm K cNn eNn Q m := rfl
theorem tP_eq (Q : R) (m : Nat) : tP K Q m = tm K cPn ePn Q m := rfl

theorem sumF_split (f : Nat → R) : ∀ a b m, sumF K f m (a + b) = K.add (sumF K f m a) (sumF K f (m + a) b)
  | 0, b, m => by rw [Nat.zero_add, Nat.add_zero]; show _ = K.add K.zero _; rw [K.zero_add]
  | a + 1, b, m => by
    rw [show a + 1 + b = (a + b) + 1 by lib_nat]
    show K.add (f m) (sumF K f (m + 1) (a + b)) = K.add (K.add (f m) (sumF K f (m + 1) a)) (sumF K f (m + (a + 1)) b)
    rw [sumF_split f a b (m + 1), show m + 1 + a = m + (a + 1) by lib_nat]
    generalize sumF K f (m + 1) a = A; generalize sumF K f (m + (a + 1)) b = B; lib_ring

theorem sumF_mono (f g : Nat → R) (h : ∀ m, O.le (f m) (g m)) : ∀ n m, O.le (sumF K f m n) (sumF K g m n)
  | 0, _ => O.le_refl _
  | n + 1, m => O.add_le_add _ _ _ _ (h m) (sumF_mono f g h n (m + 1))

section Cell

theorem pow_ne (h10 : K.one ≠ K.zero) (d i : R) (hi : K.mul d i = K.one) (E : Nat) : pwR K d E ≠ K.zero := by
  intro hz
  have c := inv_pow_cancel K d i hi E
  rw [hz, DetChain.mul_zero] at c; exact h10 c.symm

theorem tm_mono (h1 : O.le K.zero K.one) (c e : Nat → Nat) (x y : R) (hx : O.le K.zero x) (hxy : O.le x y) (m : Nat) :
    O.le (tm K c e x m) (tm K c e y m) := by
  have := O.mul_le_mul_right _ _ _ (SU2Strong4D.pw_mono K O h1 x y hx hxy (e m)) (SU2CharExp.cN_nn K O h1 (c m))
  unfold tm; rw [K.mul_comm _ (cN K (c m)), K.mul_comm _ (cN K (c m))] at this; exact this

theorem tm_nn (h1 : O.le K.zero K.one) (c e : Nat → Nat) (x : R) (hx : O.le K.zero x) (m : Nat) : O.le K.zero (tm K c e x m) :=
  O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) (AreaLower.pw_nn K O x hx h1 _)

/-- compare two scaled sums through their Nat images -/
theorem cmp (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D E : Nat) (i : R) (hi : K.mul (cN K D) i = K.one)
    (hi0 : O.le K.zero i) (A B : R) (a b : Nat) (hA : K.mul A (pwR K (cN K D) E) = cN K a)
    (hB : K.mul B (pwR K (cN K D) E) = cN K b) (hab : a ≤ b) : O.le A B := by
  have hd0 : O.le K.zero (pwR K (cN K D) E) := AreaLower.pw_nn K O _ (SU2CharExp.cN_nn K O h1 D) h1 E
  apply GridQ.cancel K O F (pwR K (cN K D) E) A B hd0 (pow_ne K h10 _ i hi E)
  rw [K.mul_comm _ A, K.mul_comm _ B, hA, hB]; exact SU2CharExp.cN_mono K O h1 _ _ hab

theorem sumF_nn (h1 : O.le K.zero K.one) (f : Nat → R) (hf : ∀ m, O.le K.zero (f m)) : ∀ n m, O.le K.zero (sumF K f m n) :=
  SmallQ.sum_nn K O f hf

/-- **one cell [k1/D, k2/D] of the middle range** -/
theorem cell (F : OField.OF K O) (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (D k1 k2 E m0 nmin : Nat) (i : R)
    (hi : K.mul (cN K D) i = K.one) (hi0 : O.le K.zero i) (Q : R)
    (hQ1 : O.le (K.mul (cN K k1) i) Q) (hQ2 : O.le Q (K.mul (cN K k2) i)) (hk : k2 ≤ D)
    (ce : ∀ j, j < m0 + 1 → eNn j ≤ E ∧ ePn j ≤ E)
    (ca : ∀ n, n < m0 + 1 → nmin ≤ n → natS cNn eNn k2 D E 0 n ≤ natS cPn ePn k1 D E 0 n)
    (cb : natS cNn eNn k2 D E 0 m0 + 2 * (cNn m0 * (k2 ^ eNn m0 * D ^ (E - eNn m0))) ≤ natS cPn ePn k1 D E 0 m0)
    (cc : 2 * (m0 + 3) * k2 ^ (16 + 8 * m0) ≤ (m0 + 1) * D ^ (16 + 8 * m0)) :
    ∀ n, nmin ≤ n → O.le (sumF K (tN K Q) 0 n) (sumF K (tP K Q) 0 n) := by
  have x10 : O.le K.zero (K.mul (cN K k1) i) := O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 _) hi0
  have hQ0 : O.le K.zero Q := O.le_trans _ _ _ x10 hQ1
  have x2le : O.le (K.mul (cN K k2) i) K.one := by
    have := O.mul_le_mul_right _ _ _ (SU2CharExp.cN_mono K O h1 _ _ hk) hi0; rw [hi] at this; exact this
  have hQ1' : O.le Q K.one := O.le_trans _ _ _ hQ2 x2le
  have x20 : O.le K.zero (K.mul (cN K k2) i) := O.le_trans _ _ _ hQ0 hQ2
  -- termwise sandwich
  have mN : ∀ n m, O.le (sumF K (tN K Q) m n) (sumF K (tm K cNn eNn (K.mul (cN K k2) i)) m n) :=
    sumF_mono K O _ _ (fun m => tm_mono K O h1 cNn eNn Q _ hQ0 hQ2 m)
  have mP : ∀ n m, O.le (sumF K (tm K cPn ePn (K.mul (cN K k1) i)) m n) (sumF K (tP K Q) m n) :=
    sumF_mono K O _ _ (fun m => tm_mono K O h1 cPn ePn _ Q x10 hQ1 m)
  have castN : ∀ n, n < m0 + 1 → K.mul (sumF K (tm K cNn eNn (K.mul (cN K k2) i)) 0 n) (pwR K (cN K D) E)
      = cN K (natS cNn eNn k2 D E 0 n) := fun n hn =>
    natS_cast K cNn eNn k2 D E i hi n 0 (fun j hj => by
      rw [Nat.zero_add]; exact (ce j (Nat.lt_trans hj hn)).1)
  have castP : ∀ n, n < m0 + 1 → K.mul (sumF K (tm K cPn ePn (K.mul (cN K k1) i)) 0 n) (pwR K (cN K D) E)
      = cN K (natS cPn ePn k1 D E 0 n) := fun n hn =>
    natS_cast K cPn ePn k1 D E i hi n 0 (fun j hj => by
      rw [Nat.zero_add]; exact (ce j (Nat.lt_trans hj hn)).2)
  intro n hnm
  cases Nat.lt_or_ge n (m0 + 1) with
  | inl hn =>
    have c := cmp K O F h1 h10 D E i hi hi0 _ _ _ _ (castN n hn) (castP n hn) (ca n hn hnm)
    exact O.le_trans _ _ _ (mN n 0) (O.le_trans _ _ _ c (mP n 0))
  | inr hn =>
    obtain ⟨r, hr⟩ := Nat.le.dest (Nat.le_of_succ_le hn)
    rw [← hr]
    -- tail condition in the ring at x2
    have cond : O.le (K.mul (cN K (2 * (m0 + 3))) (pwR K (K.mul (cN K k2) i) (16 + 8 * m0))) (cN K (m0 + 1)) := by
      have p := pw_rat K k2 D i hi (16 + 8 * m0) (16 + 8 * m0) (Nat.le_refl _)
      have z : 16 + 8 * m0 - (16 + 8 * m0) = 0 := LibNatSub.sub_eq_zero (Nat.le_refl _)
      rw [z] at p
      apply GridQ.cancel K O F (pwR K (cN K D) (16 + 8 * m0)) _ _ (AreaLower.pw_nn K O _ (SU2CharExp.cN_nn K O h1 D) h1 _)
        (pow_ne K h10 _ i hi _)
      rw [show K.mul (pwR K (cN K D) (16 + 8 * m0)) (K.mul (cN K (2 * (m0 + 3))) (pwR K (K.mul (cN K k2) i) (16 + 8 * m0)))
          = K.mul (cN K (2 * (m0 + 3))) (K.mul (pwR K (K.mul (cN K k2) i) (16 + 8 * m0)) (pwR K (cN K D) (16 + 8 * m0))) by lib_ring,
        p, cN_pow, ← SU2CharExp.cN_mul, ← SU2CharExp.cN_mul]
      apply SU2CharExp.cN_mono K O h1
      rw [Nat.pow_zero, Nat.mul_one, Nat.mul_comm (D ^ (16 + 8 * m0))]
      exact cc
    have tail := GridQ.tail_neg K O F h1 h10 _ x20 x2le m0 cond r 0
    rw [Nat.add_zero] at tail
    have split := sumF_split K (tm K cNn eNn (K.mul (cN K k2) i)) m0 r 0
    rw [Nat.zero_add] at split
    have pterm := pw_rat K k2 D i hi (eNn m0) E (ce m0 (Nat.lt_succ_self m0)).1
    have big : K.mul (K.add (sumF K (tm K cNn eNn (K.mul (cN K k2) i)) 0 m0)
        (K.add (tN K (K.mul (cN K k2) i) m0) (tN K (K.mul (cN K k2) i) m0))) (pwR K (cN K D) E)
        = cN K (natS cNn eNn k2 D E 0 m0 + 2 * (cNn m0 * (k2 ^ eNn m0 * D ^ (E - eNn m0)))) := by
      rw [cN_add, SU2CharExp.cN_mul, SU2CharExp.cN_mul, ← castN m0 (Nat.lt_succ_self m0), ← pterm,
        show (2 : Nat) = 1 + 1 from rfl, cN_add, SU2CharExp.cN_one]
      show _ = K.add _ (K.mul (K.add K.one K.one) (K.mul (cN K (cNn m0)) (K.mul (pwR K (K.mul (cN K k2) i) (eNn m0)) (pwR K (cN K D) E))))
      rw [tN_eq K]; unfold tm; lib_ring
    have c := cmp K O F h1 h10 D E i hi hi0 _ _ _ _ big (castP m0 (Nat.lt_succ_self m0)) cb
    have s1 : O.le (sumF K (tm K cNn eNn (K.mul (cN K k2) i)) 0 (m0 + r))
        (K.add (sumF K (tm K cNn eNn (K.mul (cN K k2) i)) 0 m0) (K.add (tN K (K.mul (cN K k2) i) m0) (tN K (K.mul (cN K k2) i) m0))) := by
      rw [split]; exact O.add_le_add _ _ _ _ (O.le_refl _) tail
    have s2 : O.le (sumF K (tm K cPn ePn (K.mul (cN K k1) i)) 0 m0) (sumF K (tm K cPn ePn (K.mul (cN K k1) i)) 0 (m0 + r)) := by
      rw [sumF_split K _ m0 r 0, Nat.zero_add]
      have := O.add_le_add _ _ _ _ (O.le_refl (sumF K (tm K cPn ePn (K.mul (cN K k1) i)) 0 m0))
        (sumF_nn K O h1 _ (fun m => tm_nn K O h1 cPn ePn _ x10 m) r m0)
      rw [DetChain.add_zero'] at this; exact this
    exact O.le_trans _ _ _ (mN _ 0) (O.le_trans _ _ _ s1 (O.le_trans _ _ _ c (O.le_trans _ _ _ s2 (mP _ 0))))
end Cell

/-- the middle-range property at Q for truncations n ≥ nmin -/
def Good (Q : R) (nmin : Nat) : Prop := ∀ n, nmin ≤ n → O.le (sumF K (tN K Q) 0 n) (sumF K (tP K Q) 0 n)

theorem good_mono (Q : R) (a b : Nat) (hab : a ≤ b) (h : Good K O Q a) : Good K O Q b :=
  fun n hn => h n (Nat.le_trans hab hn)

/-- gluing two adjacent cells -/
theorem join (lo mid hi : R) (nm : Nat) (A : ∀ Q, O.le lo Q → O.le Q mid → Good K O Q nm)
    (B : ∀ Q, O.le mid Q → O.le Q hi → Good K O Q nm) : ∀ Q, O.le lo Q → O.le Q hi → Good K O Q nm := by
  intro Q h1 h2
  cases O.le_total Q mid with
  | inl h => exact A Q h1 h
  | inr h => exact B Q h h2

end GridCell

#print axioms GridCell.cN_pow
#print axioms GridCell.pw_rat
#print axioms GridCell.natS_cast
#print axioms GridCell.sumF_split
#print axioms GridCell.cell
#print axioms GridCell.cmp
#print axioms GridCell.join
