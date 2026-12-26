/-
  ym/ArcHalf — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 11): the sequences s_k = 2 sin(πk/2h) needed by
  ym/ModeMass and ym/BoxModes exist for h = 2^n, by halving the arc; only square roots and reciprocals are used.
    Arc h p s   s_0 = 0, s_{k+2} = p s_{k+1} − s_k, p ≤ 2, s_k ≥ 0 for k ≤ h, s_h = 2, s_1² = 4 − p²
    arc0        h = 1, p = 0: the sequence 0, 2, …
    halve       **from Arc h p s and p' ≥ 0 with p'² = 2 + p and a reciprocal v ≥ 0 of p', Arc (2h) p' s'**, s'_1 = v s_1
    arcs        **so for every n an arc with h = 2^n**, given P 0 = 0, P (n+1) ≥ 0, P (n+1)² = 2 + P n and reciprocals of the P (n+1)
  The square roots and reciprocals are hypotheses here: in a real field P (n+1) = √(2 + P n) ≥ √2.  Over every ordered commutative
  ring.  Lean 4 core only, no axioms.
-/
import ym.ModeMass

namespace ArcHalf

open YMChain QBinom UVRec GaussLoss

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

structure Arc (h : Nat) (p : R) (s : Nat → R) : Prop where
  z : s 0 = K.zero
  rc : ∀ k, s (k + 2) = K.add (K.mul p (s (k + 1))) (K.neg (s k))
  le : O.le p (tw K)
  nn : ∀ k, k ≤ h → O.le K.zero (s k)
  top : s h = tw K
  one : K.mul (s 1) (s 1) = K.add (fo K) (K.neg (K.mul p p))

/-- the sequence with a given first term -/
def sq (p y : R) : Nat → R
  | 0 => K.zero
  | 1 => y
  | k + 2 => K.add (K.mul p (sq p y (k + 1))) (K.neg (sq p y k))

theorem arc0 (h1 : O.le K.zero K.one) : Arc K O 1 K.zero (sq K K.zero (tw K)) where
  z := rfl
  rc := fun _ => rfl
  le := nn_add K O _ _ h1 h1
  nn := fun k hk => match k, hk with
    | 0, _ => O.le_refl _
    | 1, _ => nn_add K O _ _ h1 h1
    | k + 2, h => absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero k)
  top := rfl
  one := by
    show K.mul (tw K) (tw K) = _
    unfold fo tw
    lib_ring

/-- a square root of at most 4 is at most 2 -/
theorem two_le (h1 : O.le K.zero K.one) (x : R) (h : O.le (K.mul x x) (fo K)) : O.le x (tw K) := by
  cases O.le_total x (tw K) with
  | inl a => exact a
  | inr a =>
    have d := to_sub K O _ _ a
    have t : O.le K.zero (tw K) := nn_add K O _ _ h1 h1
    -- 4 − x² = −(d² + 4 d), so −3 d ≥ d² ≥ 0 and −d ≥ 0
    have e := nn_add K O _ _ (to_sub K O _ _ h) (nn_add K O _ _ (O.mul_nonneg _ _ d d) (nn_add K O _ _ d (nn_add K O _ _ d d)))
    refine of_cert K O _ _ _ e ?_
    unfold fo tw
    lib_ring

section
variable (h : Nat) (p p' v : R) (s : Nat → R) (A : Arc K O h p s) (hq : K.mul p' p' = K.add (tw K) p) (hv : K.mul p' v = K.one)

include A hq hv in
/-- the even terms are the old sequence -/
theorem ev : ∀ k, sq K p' (K.mul v (s 1)) (k + k) = s k ∧ sq K p' (K.mul v (s 1)) (k + k + 2) = s (k + 1)
  | 0 => by
    refine ⟨A.z.symm, ?_⟩
    show K.add (K.mul p' (K.mul v (s 1))) (K.neg K.zero) = s 1
    have e : K.add (K.mul p' (K.mul v (s 1))) (K.neg K.zero) = K.mul (K.mul p' v) (s 1) := by
      generalize s 1 = a
      lib_ring
    rw [e, hv, K.one_mul]
  | k + 1 => by
    obtain ⟨a, b⟩ := ev k
    have i : k + 1 + (k + 1) = k + k + 2 := by lib_nat
    rw [i]
    refine ⟨b, ?_⟩
    have e : sq K p' (K.mul v (s 1)) (k + k + 2 + 2) =
        K.add (K.mul (K.add (K.mul p' p') (K.neg (tw K))) (sq K p' (K.mul v (s 1)) (k + k + 2))) (K.neg (sq K p' (K.mul v (s 1)) (k + k))) := by
      show K.add (K.mul p' (K.add (K.mul p' (sq K p' (K.mul v (s 1)) (k + k + 2))) (K.neg (sq K p' (K.mul v (s 1)) (k + k + 1))))) (K.neg (sq K p' (K.mul v (s 1)) (k + k + 2))) = _
      have f : sq K p' (K.mul v (s 1)) (k + k + 2) = K.add (K.mul p' (sq K p' (K.mul v (s 1)) (k + k + 1))) (K.neg (sq K p' (K.mul v (s 1)) (k + k))) := rfl
      rw [f]
      generalize sq K p' (K.mul v (s 1)) (k + k + 1) = y
      generalize sq K p' (K.mul v (s 1)) (k + k) = x
      unfold tw
      lib_ring
    rw [e, a, b, hq, A.rc k]
    generalize s (k + 1) = y
    generalize s k = x
    generalize tw K = t
    lib_ring

include A hq hv in
/-- the odd terms -/
theorem od (k : Nat) : sq K p' (K.mul v (s 1)) (k + k + 1) = K.mul v (K.add (s k) (s (k + 1))) := by
  obtain ⟨a, b⟩ := ev K O h p p' v s A hq hv k
  rw [← a, ← b]
  have f : sq K p' (K.mul v (s 1)) (k + k + 2) = K.add (K.mul p' (sq K p' (K.mul v (s 1)) (k + k + 1))) (K.neg (sq K p' (K.mul v (s 1)) (k + k))) := rfl
  rw [f]
  generalize sq K p' (K.mul v (s 1)) (k + k + 1) = y
  generalize sq K p' (K.mul v (s 1)) (k + k) = x
  have e : K.mul v (K.add x (K.add (K.mul p' y) (K.neg x))) = K.mul (K.mul p' v) y := by lib_ring
  rw [e, hv, K.one_mul]

/-- every index is even or odd -/
theorem par : ∀ k, ∃ i, k = i + i ∨ k = i + i + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | k + 1 => by
    obtain ⟨i, e⟩ := par k
    cases e with
    | inl e => exact ⟨i, Or.inr (congrArg Nat.succ e)⟩
    | inr e => exact ⟨i + 1, Or.inl ((congrArg Nat.succ e).trans (show i + i + 1 + 1 = i + 1 + (i + 1) by lib_nat))⟩

theorem half_le : ∀ i h : Nat, i + i ≤ h + h → i ≤ h
  | 0, _, _ => Nat.zero_le _
  | i + 1, 0, e => absurd e (Nat.not_succ_le_zero _)
  | i + 1, h + 1, e => by
    have q : i + 1 + (i + 1) = i + i + 1 + 1 := by lib_nat
    have r : h + 1 + (h + 1) = h + h + 1 + 1 := by lib_nat
    rw [q, r] at e
    exact Nat.succ_le_succ (half_le i h (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ e)))

theorem half_lt : ∀ i h : Nat, i + i + 1 ≤ h + h → i + 1 ≤ h
  | _, 0, e => absurd e (Nat.not_succ_le_zero _)
  | 0, h + 1, _ => Nat.succ_le_succ (Nat.zero_le h)
  | i + 1, h + 1, e => by
    have q : i + 1 + (i + 1) + 1 = i + i + 1 + 1 + 1 := by lib_nat
    have r : h + 1 + (h + 1) = h + h + 1 + 1 := by lib_nat
    rw [q, r] at e
    exact Nat.succ_le_succ (half_lt i h (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ e)))

include A hq hv in
/-- **the halved arc** -/
theorem halve (h1 : O.le K.zero K.one) (v0 : O.le K.zero v) : Arc K O (h + h) p' (sq K p' (K.mul v (s 1))) where
  z := rfl
  rc := fun _ => rfl
  le := two_le K O h1 p' (by
    rw [hq]
    exact of_cert K O _ _ _ (to_sub K O _ _ A.le) (by
      unfold fo
      generalize tw K = t
      lib_ring))
  nn := fun k hk => by
    obtain ⟨i, e⟩ := par k
    cases e with
    | inl e =>
      rw [e] at hk ⊢
      rw [(ev K O h p p' v s A hq hv i).1]
      exact A.nn i (half_le i h hk)
    | inr e =>
      rw [e] at hk ⊢
      rw [od K O h p p' v s A hq hv i]
      have l := half_lt i h hk
      exact O.mul_nonneg _ _ v0 (nn_add K O _ _ (A.nn i (Nat.le_of_succ_le l)) (A.nn (i + 1) l))
  top := (ev K O h p p' v s A hq hv h).1.trans A.top
  one := by
    show K.mul (K.mul v (s 1)) (K.mul v (s 1)) = _
    have a : K.mul (K.mul v (s 1)) (K.mul v (s 1)) = K.mul (K.mul v v) (K.mul (s 1) (s 1)) := by
      generalize s 1 = x
      lib_ring
    -- 4 − p² = p'² (4 − p'²)
    have b : K.add (fo K) (K.neg (K.mul p p)) = K.mul (K.mul p' p') (K.add (fo K) (K.neg (K.mul p' p'))) := by
      rw [hq]
      unfold fo tw
      lib_ring
    rw [a, A.one, b]
    generalize K.add (fo K) (K.neg (K.mul p' p')) = w
    have c : K.mul (K.mul v v) (K.mul (K.mul p' p') w) = K.mul (K.mul (K.mul p' v) (K.mul p' v)) w := by lib_ring
    rw [c, hv, K.one_mul, K.one_mul]

end

def pw : Nat → Nat
  | 0 => 1
  | n + 1 => pw n + pw n

/-- **arcs for every power of two** -/
theorem arcs (h1 : O.le K.zero K.one) (P v : Nat → R) (P0 : P 0 = K.zero) (hP : ∀ n, K.mul (P (n + 1)) (P (n + 1)) = K.add (tw K) (P n))
    (hv : ∀ n, K.mul (P (n + 1)) (v n) = K.one) (v0 : ∀ n, O.le K.zero (v n)) : ∀ n, ∃ s, Arc K O (pw n) (P n) s
  | 0 => by
    rw [P0]
    exact ⟨_, arc0 K O h1⟩
  | n + 1 => by
    obtain ⟨s, A⟩ := arcs h1 P v P0 hP hv v0 n
    exact ⟨_, halve K O (pw n) (P n) (P (n + 1)) (v n) s A (hP n) (hv n) h1 (v0 n)⟩

end ArcHalf

#print axioms ArcHalf.arc0
#print axioms ArcHalf.two_le
#print axioms ArcHalf.halve
#print axioms ArcHalf.arcs
