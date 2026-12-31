/-
  lib/EulerCrit.lean — T46 shared library, cycle 21: Euler's criterion (complete).

  p = 2m + 1 prime (m ≥ 1), 𝔽_p = LibMod.znR (2m):
    monoP, ev_monoP       coefficient list of x^m and its value
    sq_ne                 1 ≤ i < j ≤ m ⇒ i² ≠ j²     (j² − i² = (j−i)(j+i), 0 < i+j < p)
    euler_nonsquare       a ≠ 0, a not a square ⇒ a^m = −1
    euler_criterion       a ≠ 0 ⇒ (a^m = 1 ↔ a is a square)
  Proof: 1², …, m² are m distinct roots of x^m − 1 (Euler.euler_square); if a non-square a had a^m = 1,
  there would be m + 1 roots, contradicting Poly.roots_lt; hence the other case of Euler.euler_pm.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Euler
import lib.Poly

namespace LibEulerCrit
open DetChain LibRing LibMod LibZp LibPoly

/-! ## Coefficient list of x^m -/

section Mono
variable {R : Type} (K : CRing R)

def zeros : Nat → List R
  | 0 => []
  | n + 1 => K.zero :: zeros n

def monoP (m : Nat) : List R := zeros K m ++ [K.one]

theorem ev_monoP (x : R) : ∀ m, ev K (monoP K m) x = pw K x m
  | 0 => by show K.add K.one (K.mul x K.zero) = K.one; lib_ring
  | m + 1 => by
    show K.add K.zero (K.mul x (ev K (monoP K m) x)) = K.mul (pw K x m) x
    rw [ev_monoP x m]; lib_ring

theorem len_monoP : ∀ m, (monoP K m).length = m + 1
  | 0 => rfl
  | m + 1 => by
    show (zeros K m ++ [K.one]).length + 1 = m + 1 + 1
    rw [show (zeros K m ++ [K.one]) = monoP K m from rfl, len_monoP m]

end Mono

/-! ## Squares in 𝔽_p -/

variable (m : Nat)

/-- k = 2(m+1), p = 2m + 3. -/
abbrev k := 2 * (m + 1)

theorem small {j : Nat} (h : j ≤ 2 * (m + 1)) : j < k m + 1 := Nat.succ_le_succ h

theorem le_two (a : Nat) (h : a ≤ m + 1) : a ≤ 2 * (m + 1) := by
  rw [show 2 * (m + 1) = (m + 1) + (m + 1) by lib_nat]
  exact Nat.le_trans h (LibMod.le_add_l (m + 1) (m + 1))

theorem one_lt : 1 < k m + 1 := small m (le_two m 1 (Nat.succ_le_succ (Nat.zero_le m)))

theorem two_lt : 2 < k m + 1 := by
  apply small m
  rw [show 2 * (m + 1) = (m + m) + 2 by lib_nat]
  exact LibMod.le_add_l 2 (m + m)

theorem val_mk (j : Nat) (hj : j < k m + 1) : (mk (k m) j).val = j := md_of_lt (pos (k m)) hj

theorem mk_ne_zero (j : Nat) (h0 : 0 < j) (hj : j < k m + 1) : mk (k m) j ≠ (znR (k m)).zero := by
  intro e
  have := congrArg Subtype.val e
  rw [val_mk m j hj] at this
  rw [this] at h0
  exact Nat.lt_irrefl 0 h0

def sq (j : Nat) : ZN (k m) := (znR (k m)).mul (mk (k m) j) (mk (k m) j)

/-- 1 ≤ i < j ≤ m+1 ⇒ i² ≠ j². -/
theorem sq_ne (hp : Prime1 (k m)) (i j : Nat) (hi : 0 < i) (hij : i < j) (hj : j ≤ m + 1) : sq m i ≠ sq m j := by
  intro e
  let K := znR (k m)
  have hjp : j < k m + 1 := small m (le_two m j hj)
  have hip : i < k m + 1 := Nat.lt_trans hij hjp
  have h0 : K.mul (sub K (mk (k m) j) (mk (k m) i)) (K.add (mk (k m) j) (mk (k m) i)) = K.zero := by
    have : K.mul (sub K (mk (k m) j) (mk (k m) i)) (K.add (mk (k m) j) (mk (k m) i))
        = sub K (K.mul (mk (k m) j) (mk (k m) j)) (K.mul (mk (k m) i) (mk (k m) i)) := by lib_ring
    rw [this]
    show sub K (sq m j) (sq m i) = K.zero
    rw [← e]; lib_ring
  cases zp_noZD (k m) hp _ _ h0 with
  | inl h1 =>
    have := congrArg Subtype.val (LibVieta.sub_zero_eq K _ _ h1)
    rw [val_mk m j hjp, val_mk m i hip] at this
    rw [this] at hij; exact Nat.lt_irrefl i hij
  | inr h2 =>
    have hv : md (k m + 1) (j + i) = 0 := by
      have := congrArg Subtype.val h2
      show md (k m + 1) (j + i) = 0
      have e2 : md (k m + 1) ((mk (k m) j).val + (mk (k m) i).val) = 0 := this
      rw [val_mk m j hjp, val_mk m i hip] at e2
      exact e2
    have hd := dvd_of_md_zero hv
    have hpos : 0 < j + i := Nat.lt_of_lt_of_le hi (LibMod.le_add_l i j)
    have hle := LibOrd.le_of_dvd' hpos hd
    have hlt : j + i < k m + 1 := by
      apply small m
      rw [show 2 * (m + 1) = (m + 1) + (m + 1) by lib_nat]
      exact LibSum.nat_add_le_add _ _ _ _ hj (Nat.le_trans (Nat.le_of_lt hij) hj)
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt)

/-- 1², …, n² (decreasing order). -/
def sqs : Nat → List (ZN (k m))
  | 0 => []
  | n + 1 => sq m (n + 1) :: sqs n

theorem mem_sqs {b : ZN (k m)} : ∀ {n}, b ∈ sqs m n → ∃ i, i < n ∧ b = sq m (i + 1)
  | 0, h => nomatch h
  | n + 1, h => by
    cases h with
    | head => exact ⟨n, Nat.lt_succ_self n, rfl⟩
    | tail _ h' =>
      obtain ⟨i, hi, e⟩ := mem_sqs h'
      exact ⟨i, Nat.le.step hi, e⟩

theorem len_sqs : ∀ n, (sqs m n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (len_sqs n)

theorem dist_sqs (hp : Prime1 (k m)) : ∀ n, n ≤ m + 1 → Dist (sqs m n)
  | 0, _ => trivial
  | n + 1, hn => ⟨fun b hb => by
      obtain ⟨i, hi, e⟩ := mem_sqs m hb
      rw [e]
      exact sq_ne m hp (i + 1) (n + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_le_succ hi) hn,
    dist_sqs hp n (Nat.le_trans (Nat.le.step Nat.le.refl) hn)⟩

/-! ## The criterion -/

/-- **A non-square satisfies a^((p−1)/2) = −1.** -/
theorem euler_nonsquare (hp : Prime1 (k m)) (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero)
    (hns : ∀ b, (znR (k m)).mul b b ≠ a) : pw (znR (k m)) a (m + 1) = (znR (k m)).neg (znR (k m)).one := by
  let K := znR (k m)
  have hk : k m = 2 * (m + 1) := rfl
  cases LibEuler.euler_pm (m + 1) hp a ha with
  | inr h => exact h
  | inl h1 =>
    exfalso
    let P : List (ZN (k m)) := addP K [K.neg K.one] (monoP K (m + 1))
    have evP : ∀ x, ev K P x = sub K (pw K x (m + 1)) K.one := by
      intro x
      show ev K (addP K [K.neg K.one] (monoP K (m + 1))) x = _
      rw [ev_addP, ev_monoP]
      show K.add (K.add (K.neg K.one) (K.mul x K.zero)) (pw K x (m + 1)) = _
      lib_ring
    have lenP : P.length = m + 1 + 1 := by
      show (K.add (K.neg K.one) K.zero :: monoP K m).length = m + 1 + 1
      show (monoP K m).length + 1 = m + 1 + 1
      rw [len_monoP]
    have notZ : ¬ AllZ K P := by
      intro hz
      have h0 : K.add (K.neg K.one) K.zero = K.zero := hz.1
      have h1 : K.one = K.zero := by
        have : K.one = K.neg (K.add (K.neg K.one) K.zero) := by lib_ring
        rw [this, h0]; lib_ring
      have := congrArg Subtype.val h1
      have e1 : (K.one).val = 1 := val_mk m 1 (one_lt m)
      rw [e1] at this
      exact Nat.noConfusion this
    have hd : Dist (a :: sqs m (m + 1)) := ⟨fun b hb => by
        obtain ⟨i, _, e⟩ := mem_sqs m hb
        rw [e]; exact hns (mk (k m) (i + 1)), dist_sqs m hp (m + 1) Nat.le.refl⟩
    have hr : ∀ x, x ∈ a :: sqs m (m + 1) → ev K P x = K.zero := by
      intro x hx
      rw [evP]
      cases hx with
      | head => rw [h1]; lib_ring
      | tail _ hx' =>
        obtain ⟨i, hi, e⟩ := mem_sqs m hx'
        rw [e]
        have hip : i + 1 < k m + 1 := small m (le_two m (i + 1) hi)
        rw [show sq m (i + 1) = K.mul (mk (k m) (i + 1)) (mk (k m) (i + 1)) from rfl,
          LibEuler.euler_square (m + 1) hp _ (mk_ne_zero m (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) hip)]
        lib_ring
    have hlt := roots_lt K (zp_noZD (k m) hp) P (a :: sqs m (m + 1)) notZ hd hr
    rw [lenP] at hlt
    have : (a :: sqs m (m + 1)).length = m + 1 + 1 := congrArg (· + 1) (len_sqs m (m + 1))
    rw [this] at hlt
    exact Nat.lt_irrefl _ hlt

/-- Equality test on ZN (compare values, no axioms). -/
instance decZN (j : Nat) : DecidableEq (ZN j) := fun x y =>
  match Nat.decEq x.val y.val with
  | isTrue h => isTrue (ext j h)
  | isFalse h => isFalse (fun e => h (congrArg Subtype.val e))

/-- Is there a square root among 0, …, n−1? -/
def anySq (a : ZN (k m)) : Nat → Bool
  | 0 => false
  | n + 1 => anySq a n || decide ((znR (k m)).mul (mk (k m) n) (mk (k m) n) = a)

theorem anySq_true (a : ZN (k m)) : ∀ n, anySq m a n = true → ∃ b, (znR (k m)).mul b b = a
  | 0, h => Bool.noConfusion h
  | n + 1, h => by
    have h' : (anySq m a n || decide ((znR (k m)).mul (mk (k m) n) (mk (k m) n) = a)) = true := h
    cases h1 : anySq m a n with
    | true => exact anySq_true a n h1
    | false => rw [h1] at h'; exact ⟨mk (k m) n, of_decide_eq_true h'⟩

theorem anySq_false (a : ZN (k m)) : ∀ n, anySq m a n = false → ∀ i, i < n → (znR (k m)).mul (mk (k m) i) (mk (k m) i) ≠ a
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    have h' : (anySq m a n || decide ((znR (k m)).mul (mk (k m) n) (mk (k m) n) = a)) = false := h
    cases h1 : anySq m a n with
    | true => rw [h1] at h'; exact Bool.noConfusion h'
    | false =>
      rw [h1] at h'
      cases Nat.lt_or_ge i n with
      | inl hlt => exact anySq_false a n h1 i hlt
      | inr hge =>
        rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) hge]
        intro e
        rw [show decide ((znR (k m)).mul (mk (k m) n) (mk (k m) n) = a) = true from decide_eq_true e] at h'
        exact Bool.noConfusion h'

/-- **Euler's criterion.** a ≠ 0 ⇒ (a^((p−1)/2) = 1 ↔ a is a square). -/
theorem euler_criterion (hp : Prime1 (k m)) (a : ZN (k m)) (ha : a ≠ (znR (k m)).zero) :
    pw (znR (k m)) a (m + 1) = (znR (k m)).one ↔ ∃ b, (znR (k m)).mul b b = a := by
  constructor
  · intro h
    cases hs : anySq m a (k m + 1) with
    | true => exact anySq_true m a _ hs
    | false =>
      exfalso
      have hns : ∀ b, (znR (k m)).mul b b ≠ a := by
        intro b
        rw [← mk_val (k m) b]
        exact anySq_false m a _ hs b.val b.property
      have hneg := euler_nonsquare m hp a ha hns
      rw [h] at hneg
      -- 1 = −1 ⇒ 1 + 1 = 0 ⇒ 2 ≡ 0 (mod p), p ≥ 3
      let K := znR (k m)
      have h2 : K.add K.one K.one = K.zero := by
        have : K.add K.one K.one = K.add K.one (K.neg K.one) := by rw [← hneg]
        rw [this]; exact K.add_neg _
      have hv := congrArg Subtype.val h2
      have e2 : md (k m + 1) ((mk (k m) 1).val + (mk (k m) 1).val) = 0 := hv
      rw [val_mk m 1 (one_lt m), md_of_lt (pos (k m)) (two_lt m)] at e2
      exact Nat.noConfusion e2
  · intro ⟨b, hb⟩
    have hb0 : b ≠ (znR (k m)).zero := by
      intro e; rw [e] at hb; apply ha; rw [← hb]; exact zero_mul' (znR (k m)) _
    rw [← hb]; exact LibEuler.euler_square (m + 1) hp b hb0

/-- Test: in 𝔽_7 (m + 1 = 3): 2 = 3² is a square, 3 is not. -/
example : (pw (znR (k 2)) (mk (k 2) 3) 3).val = 6 := rfl

end LibEulerCrit

#print axioms LibEulerCrit.sq_ne
#print axioms LibEulerCrit.euler_nonsquare
#print axioms LibEulerCrit.euler_criterion

#print axioms LibEulerCrit.ev_monoP
#print axioms LibEulerCrit.len_monoP
#print axioms LibEulerCrit.small
#print axioms LibEulerCrit.le_two
#print axioms LibEulerCrit.one_lt
#print axioms LibEulerCrit.two_lt
#print axioms LibEulerCrit.val_mk
#print axioms LibEulerCrit.mk_ne_zero
#print axioms LibEulerCrit.mem_sqs
#print axioms LibEulerCrit.len_sqs
#print axioms LibEulerCrit.dist_sqs
#print axioms LibEulerCrit.anySq_true
#print axioms LibEulerCrit.anySq_false
