/-
  ns/IntVanish.lean — T37 cycle 728 (goal G441): an integer Crank–Nicolson Galerkin scheme (h, ν, k_n ≥ 1) whose
  nonlinearity vanishes with the midpoint sum (Nn = N(a_{t+1} + a_t), N(0) = 0, as for the dyadic model) is
  identically zero after at most E₀ steps.

  Lean 4 core plus ns/IntStretch, ns/DyadicModelT (sumN_const), ns/DyadicModelB (sumN_ext_lt).
    dbl_zero     x + x = 0 ⇒ x = 0                         (ℤ, by constructors)
    vanish       E(t+1) = E(t) ⇒ a_t(n) = 0 for n < N  and E(t) = 0
    e_mono       E(t + d) ≤ E(t)
    count        (∃ t < T, E t = 0) ∨ T ≤ #drops before T
    extinct      E(0) = e ⇒ E(e) = 0, so a_e(n) = 0 for all n < N
-/
import ns.IntStretch
import ns.DyadicModelT

namespace IntVanish
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicLarge DyadicModelMode DyadicModelSupp
  IntDrops IntFlip IntStretch DyadicModelB DyadicModelT

theorem dbl_zero : ∀ x : Int, x + x = 0 → x = 0
  | Int.ofNat p, h => by
    have h' : Int.ofNat (p + p) = Int.ofNat 0 := h
    have e := Int.ofNat.inj h'
    rw [Nat.eq_zero_of_add_eq_zero_left e]; rfl
  | Int.negSucc p, h => by
    have h' : Int.negSucc (Nat.succ (p + p)) = 0 := h
    exact Int.noConfusion h'

theorem sum_zero (f : Nat → Int) (N : Nat) (h : ∀ n, n < N → f n = 0) : sumN intR f N = 0 := by
  rw [sumN_ext_lt f (fun _ => 0) N h, sumN_const]; show Int.ofNat N * 0 = 0; lib_int

theorem vanish (a a' k Nn : Nat → Int) (h nu : Int) (N : Nat)
    (hh : Le intR intCone 1 h) (hnu : Le intR intCone 1 nu) (hk : ∀ n, Le intR intCone 1 (k n))
    (step : ∀ n, intR.add (a' n) (intR.neg (a n))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k n) (intR.add (a' n) (a n))))) (Nn n)))
    (neutral : sumN intR (fun n => intR.mul (intR.add (a' n) (a n)) (Nn n)) N = intR.zero)
    (hN : (∀ n, n < N → a' n + a n = 0) → ∀ n, n < N → Nn n = 0)
    (heq : sumN intR (fun n => intR.mul (a' n) (a' n)) N = sumN intR (fun n => intR.mul (a n) (a n)) N) :
    (∀ n, n < N → a n = 0) ∧ sumN intR (fun n => intR.mul (a n) (a n)) N = 0 := by
  have fl := flip a a' k Nn h nu N hh hnu hk step neutral heq
  have hs : ∀ n, n < N → a' n + a n = 0 := fun n hn => by rw [fl n hn]; lib_int
  have hz := hN hs
  have ha : ∀ n, n < N → a n = 0 := by
    intro n hn
    have st := step n
    have s0 : a' n + a n = 0 := hs n hn
    have z0 : Nn n = 0 := hz n hn
    have st' : a' n + -a n = h * (-(nu * (k n * (a' n + a n))) + Nn n) := st
    rw [s0, z0] at st'
    have st2 : a' n + -a n = 0 := by rw [st']; lib_int
    have f0 : a' n = -a n := fl n hn
    rw [f0] at st2
    have : a n + a n = -(-a n + -a n) := by lib_int
    exact dbl_zero _ (by rw [this, st2]; rfl)
  exact ⟨ha, sum_zero _ N (fun n hn => by show a n * a n = 0; rw [ha n hn]; rfl)⟩

theorem e_mono (E : Nat → Int) (mono : ∀ t, Le intR intCone (E (t + 1)) (E t)) (t : Nat) :
    ∀ d, Le intR intCone (E (t + d)) (E t)
  | 0 => le_refl' intR intCone _
  | d + 1 => le_trans' intR intCone _ _ _ (mono (t + d)) (e_mono E mono t d)

theorem dr_one (E : Nat → Int) (t : Nat) (h : E (t + 1) ≠ E t) : dr E t = 1 := by
  unfold dr
  cases Int.decEq (E (t + 1)) (E t) with
  | isTrue p => exact absurd p h
  | isFalse _ => rfl

theorem count (E : Nat → Int) (hv : ∀ t, E (t + 1) = E t → E t = 0) : ∀ T,
    (∃ t, t < T ∧ E t = 0) ∨ Le intR intCone (Int.ofNat T) (sumN intR (dr E) T)
  | 0 => Or.inr (le_refl' intR intCone _)
  | T + 1 => by
    cases count E hv T with
    | inl l => cases l with
      | intro t ht => exact Or.inl ⟨t, Nat.lt_succ_of_lt ht.1, ht.2⟩
    | inr r =>
      cases Int.decEq (E T) 0 with
      | isTrue z => exact Or.inl ⟨T, Nat.lt_succ_self T, z⟩
      | isFalse z =>
        have d1 : dr E T = 1 := dr_one E T (fun q => z (hv T q))
        refine Or.inr ?_
        show Le intR intCone (intR.add (Int.ofNat T) 1) (intR.add (sumN intR (dr E) T) (dr E T))
        rw [d1]
        exact le_add' intR intCone _ _ _ _ r (le_refl' intR intCone 1)

theorem extinct (a : Nat → Nat → Int) (k : Nat → Int) (Nn : Nat → Nat → Int) (h nu : Int) (N : Nat)
    (hh : Le intR intCone 1 h) (hnu : Le intR intCone 1 nu) (hk : ∀ n, Le intR intCone 1 (k n))
    (step : ∀ t n, intR.add (a (t + 1) n) (intR.neg (a t n))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k n) (intR.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN intR (fun n => intR.mul (intR.add (a (t + 1) n) (a t n)) (Nn t n)) N = intR.zero)
    (hN : ∀ t, (∀ n, n < N → a (t + 1) n + a t n = 0) → ∀ n, n < N → Nn t n = 0)
    (e : Nat) (hE : IntDrops.En a N 0 = Int.ofNat e) :
    IntDrops.En a N e = 0 := by
  have hv : ∀ t, IntDrops.En a N (t + 1) = IntDrops.En a N t → IntDrops.En a N t = 0 := fun t q =>
    (vanish (a t) (a (t + 1)) k (Nn t) h nu N hh hnu hk (step t) (neutral t) (hN t) q).2
  have mono := step_mono a k Nn h nu N (nn_of_ge1 _ hh) (nn_of_ge1 _ hnu) (fun n => nn_of_ge1 _ (hk n)) step neutral
  have dd := int_drops a k Nn h nu N (nn_of_ge1 _ hh) (nn_of_ge1 _ hnu) (fun n => nn_of_ge1 _ (hk n))
    step neutral (e + 1)
  rw [hE] at dd
  cases count (IntDrops.En a N) hv (e + 1) with
  | inr r => exact absurd (le_trans' intR intCone _ _ _ r dd) (no_le_pred (Int.ofNat e))
  | inl l =>
    cases l with
    | intro t ht =>
      have ⟨d, hd⟩ := DyadicModelZ.le_dest (Nat.le_of_lt_succ ht.1)
      have l2 := e_mono _ mono t d
      rw [hd, ht.2] at l2
      exact nn_le_zero _ (sq_sum_nonneg intR intCone (a e) N) l2

end IntVanish

#print axioms IntVanish.dbl_zero
#print axioms IntVanish.sum_zero
#print axioms IntVanish.vanish
#print axioms IntVanish.e_mono
#print axioms IntVanish.dr_one
#print axioms IntVanish.count
#print axioms IntVanish.extinct
