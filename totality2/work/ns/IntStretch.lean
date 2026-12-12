/-
  ns/IntStretch.lean — T37 cycle 725 (goal G438): an integer Crank–Nicolson Galerkin scheme (h, ν, k_n ≥ 1) has,
  for every L, a stretch of L consecutive pure sign-flip steps that starts before time L·E₀ (exactly: in one of
  the first E₀ + 1 blocks of length L).

  Lean 4 core plus ns/IntFlip (flip, nn_le_zero, nn_of_ge1), ns/IntDrops (dr, int_drops, succ_le_of_ne).
    sumN_shift   Σ_{i<n+L} f = Σ_{i<n} f + Σ_{i<L} f(n+i)
    blocks       Σ_{i<L·q} f = Σ_{j<q} Σ_{i<L} f(L·j+i)
    search       B ≥ 0  ⇒  (∃ j < q, B j = 0) ∨ q ≤ Σ_{j<q} B j
    stretch      E(0) = e  ⇒  ∃ j ≤ e, ∀ i < L, ∀ n < N, a_{Lj+i+1}(n) = −a_{Lj+i}(n)
  So the integer dynamics is 2-periodic (a_{t+2} = a_t) on arbitrarily long windows: pigeonhole on the ≤ E₀ drops.
-/
import ns.IntFlip

namespace IntStretch
open DetChain NSChain DyadicSmallGlobal LibInt LibRing IntOrd DyadicLarge DyadicModelMode DyadicModelSupp
  IntDrops IntFlip

theorem sumN_shift (f : Nat → Int) (n : Nat) : ∀ L,
    sumN intR f (n + L) = sumN intR f n + sumN intR (fun i => f (n + i)) L
  | 0 => by show sumN intR f n = sumN intR f n + 0; lib_int
  | L + 1 => by
    show sumN intR f (n + L) + f (n + L) = sumN intR f n + (sumN intR (fun i => f (n + i)) L + f (n + L))
    rw [sumN_shift f n L]; lib_int

theorem blocks (f : Nat → Int) (L : Nat) : ∀ q,
    sumN intR f (L * q) = sumN intR (fun j => sumN intR (fun i => f (L * j + i)) L) q
  | 0 => rfl
  | q + 1 => by
    show sumN intR f (L * q + L) = sumN intR (fun j => sumN intR (fun i => f (L * j + i)) L) q
      + sumN intR (fun i => f (L * q + i)) L
    rw [sumN_shift, blocks f L q]

theorem search (B : Nat → Int) (hB : ∀ j, NN (B j)) : ∀ q,
    (∃ j, j < q ∧ B j = 0) ∨ Le intR intCone (Int.ofNat q) (sumN intR B q)
  | 0 => Or.inr (le_refl' intR intCone _)
  | q + 1 => by
    cases search B hB q with
    | inl l =>
      cases l with
      | intro j hj => exact Or.inl ⟨j, Nat.lt_succ_of_lt hj.1, hj.2⟩
    | inr r =>
      cases Int.decEq (B q) 0 with
      | isTrue z => exact Or.inl ⟨q, Nat.lt_succ_self q, z⟩
      | isFalse z =>
        have h0 : Le intR intCone 0 (B q) := ⟨B q, hB q, by show 0 + B q = B q; lib_int⟩
        have h1 := succ_le_of_ne 0 (B q) h0 (fun e => z e.symm)
        have h1' : Le intR intCone 1 (B q) := by
          have e : (0 : Int) + 1 = 1 := rfl
          rw [e] at h1; exact h1
        exact Or.inr (le_add' intR intCone _ _ _ _ r h1')

theorem dr_nn (e : Nat → Int) (t : Nat) : NN (dr e t) := by
  unfold dr
  cases Int.decEq (e (t + 1)) (e t) with
  | isTrue _ => exact ⟨0, rfl⟩
  | isFalse _ => exact ⟨1, rfl⟩

theorem eq_of_dr (e : Nat → Int) (t : Nat) (h : dr e t = 0) : e (t + 1) = e t := by
  unfold dr at h
  cases q : Int.decEq (e (t + 1)) (e t) with
  | isTrue p => exact p
  | isFalse _ =>
    rw [q] at h
    exact Int.noConfusion h (fun e' => Nat.noConfusion e')

theorem stretch (a : Nat → Nat → Int) (k : Nat → Int) (Nn : Nat → Nat → Int) (h nu : Int) (N : Nat)
    (hh : Le intR intCone 1 h) (hnu : Le intR intCone 1 nu) (hk : ∀ n, Le intR intCone 1 (k n))
    (step : ∀ t n, intR.add (a (t + 1) n) (intR.neg (a t n))
      = intR.mul h (intR.add (intR.neg (intR.mul nu (intR.mul (k n) (intR.add (a (t + 1) n) (a t n))))) (Nn t n)))
    (neutral : ∀ t, sumN intR (fun n => intR.mul (intR.add (a (t + 1) n) (a t n)) (Nn t n)) N = intR.zero)
    (e : Nat) (hE : IntDrops.En a N 0 = Int.ofNat e) (L : Nat) :
    ∃ j, j < e + 1 ∧ ∀ i, i < L → ∀ n, n < N → a (L * j + i + 1) n = -a (L * j + i) n := by
  have d := int_drops a k Nn h nu N (nn_of_ge1 _ hh) (nn_of_ge1 _ hnu) (fun n => nn_of_ge1 _ (hk n))
    step neutral (L * (e + 1))
  rw [blocks, hE] at d
  let B : Nat → Int := fun j => sumN intR (fun i => dr (IntDrops.En a N) (L * j + i)) L
  have hB : ∀ j, NN (B j) := fun j => sumN_nn intR intCone _ (fun i => dr_nn _ _) L
  cases search B hB (e + 1) with
  | inr r => exact absurd (le_trans' intR intCone _ _ _ r d) (no_le_pred (Int.ofNat e))
  | inl l =>
    cases l with
    | intro j hj =>
      refine ⟨j, hj.1, ?_⟩
      intro i hi n hn
      have hz : dr (IntDrops.En a N) (L * j + i) = 0 := by
        have l1 := term_le intR intCone (fun i => dr (IntDrops.En a N) (L * j + i)) (fun i => dr_nn _ _) i L hi
        have hB0 : B j = 0 := hj.2
        have l2 : Le intR intCone (dr (IntDrops.En a N) (L * j + i)) 0 := by
          have : sumN intR (fun i => dr (IntDrops.En a N) (L * j + i)) L = 0 := hB0
          rw [this] at l1; exact l1
        exact nn_le_zero _ (dr_nn _ _) l2
      have heq := eq_of_dr _ _ hz
      exact flip (a (L * j + i)) (a (L * j + i + 1)) k (Nn (L * j + i)) h nu N hh hnu hk
        (step (L * j + i)) (neutral (L * j + i)) heq n hn

end IntStretch

#print axioms IntStretch.sumN_shift
#print axioms IntStretch.blocks
#print axioms IntStretch.search
#print axioms IntStretch.dr_nn
#print axioms IntStretch.eq_of_dr
#print axioms IntStretch.stretch
