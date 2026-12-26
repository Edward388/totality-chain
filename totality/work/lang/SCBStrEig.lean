/-
  lang/SCBStrEig — SC_MAP step S11-B5s: the strings of a Lefschetz decomposition are eigenvectors of X = Λ L + L Λ.
  For a decomposition v = Σ_t L^t p_t of lang/SCBLefDecR (GoodR: p_t of weight m − 2t, primitive with parameter
  k + 2t; KGoodR: Λ p_t = 0, lang/SCBPrimKillR) with m + k = N, put kt k t = k + 2t (by recursion). For every t with
  2t ≤ m:
      p_t has some weight m' with m' + kt k t = m + k and Λ p_t = 0                  (elem)
      X (L^t p_t) = (c_t + c_(t−1)) L^t p_t with c_r = (r + 1)(kt k t − r)             (str_eig, lang/SCBCasStr)
      Λ^s L^s p_t = (c_0 ⋯ c_(s−1)) p_t                                               (str_lam, lang/SCBStringR)
  These are the eigenvector and inverse clauses of hstr in lang/SCBSepGen.lefB_of_eig, with w t v = L^t p_t and the
  sum of lang/SCBHornerR.
    kt, add_two_swap, succ_add2, elem, str_eig, str_lam
  Lean 4 core plus lang/SCBCasStr, lang/SCBHornerR; proofs by hand (lib_ring), no axioms.
-/
import lang.SCBCasStr
import lang.SCBHornerR

namespace SCBStrEig

open DetChain LibRing SCBLag SCBStringR SCBLefDecR SCBPrimKillR SCBHornerR SCBCasStr
open SCBEig (ofN)
open SCBInv (lamPow)

/-- kt k t = k + 2t. -/
def kt : Nat → Nat → Nat
  | k, 0 => k
  | k, t + 1 => kt (k + 2) t

theorem add_two_swap (m : Nat) : ∀ k, m + (k + 2) = (m + 2) + k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (add_two_swap m k)

theorem succ_add2 (a : Nat) : ∀ b, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (succ_add2 a b)

section
variable {R : Type} (K : CRing R)

/-- **the t-th primitive vector has a weight m' with m' + (k + 2t) = m + k and is killed by Λ.** -/
theorem elem (wt : Nat → Nat) (L Λ : (Nat → R) → Nat → R) (hΛ : Lin1 K Λ) :
    ∀ t (ps : List (Nat → R)) m k, t + t ≤ m → GoodR K wt L m k ps → KGoodR K Λ m k ps →
      Exists fun m' : Nat => m' + kt k t = m + k ∧ HomR K wt m' (pt K ps t) ∧ ∀ i, Λ (pt K ps t) i = K.zero
  | 0, [], m, _, _, _, _ => ⟨m, rfl, fun _ _ => rfl, fun i => zero_map K Λ hΛ (fun _ => K.zero) (fun _ => rfl) i⟩
  | 0, _ :: _, m, _, _, ⟨hp, _, _⟩, ⟨hk, _⟩ => ⟨m, rfl, hp, hk⟩
  | t + 1, ps, m, k, ht, hg, hk => by
    have h2 : Nat.succ (Nat.succ (t + t)) ≤ m := by
      have e : (t + 1) + (t + 1) = Nat.succ (Nat.succ (t + t)) := congrArg Nat.succ (succ_add2 t t)
      rw [← e]
      exact ht
    cases m with
    | zero => exact absurd h2 (Nat.not_succ_le_zero _)
    | succ m1 =>
      cases m1 with
      | zero => exact absurd (Nat.le_of_succ_le_succ h2) (Nat.not_succ_le_zero _)
      | succ m2 =>
        have ht' : t + t ≤ m2 := Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ h2)
        cases ps with
        | nil =>
          obtain ⟨m', hs, hh, hl⟩ := elem wt L Λ hΛ t [] m2 (k + 2) ht' trivial trivial
          exact ⟨m', hs.trans (add_two_swap m2 k), hh, hl⟩
        | cons p ps =>
          obtain ⟨m', hs, hh, hl⟩ := elem wt L Λ hΛ t ps m2 (k + 2) ht' (hg.2.2 m2 rfl) (hk.2 m2 rfl)
          exact ⟨m', hs.trans (add_two_swap m2 k), hh, hl⟩

/-- **X (L^t p_t) = (c_t + c_(t−1)) L^t p_t.** -/
theorem str_eig (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (ps : List (Nat → R)) (m k : Nat) (hN : m + k = N) (hg : GoodR K wt L m k ps) (hk : KGoodR K Λ m k ps)
    (t : Nat) (ht : t + t ≤ m) (i : Nat) :
    casX K L Λ (itR L t (pt K ps t)) i = K.mul (K.add (cE K t (kt k t)) (cP K (kt k t) t)) (itR L t (pt K ps t) i) := by
  obtain ⟨m', hs, hh, hl⟩ := elem K wt L Λ hΛ t ps m k ht hg hk
  have hc' : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m' + kt k t)))) (v i) := by
    rw [hs, hN]
    exact hc
  exact cas_string K wt m' (kt k t) L Λ hL hLw hc' (pt K ps t) hh hl t i

/-- **Λ^s L^s p_t = (c_0 ⋯ c_(s−1)) p_t.** -/
theorem str_lam (wt : Nat → Nat) (N : Nat) (L Λ : (Nat → R) → Nat → R) (hL : Lin1 K L) (hΛ : Lin1 K Λ)
    (hLw : ∀ e (v : Nat → R), HomR K wt e v → HomR K wt (e + 2) (L v))
    (hc : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K N))) (v i))
    (ps : List (Nat → R)) (m k : Nat) (hN : m + k = N) (hg : GoodR K wt L m k ps) (hk : KGoodR K Λ m k ps)
    (t : Nat) (ht : t + t ≤ m) (s i : Nat) :
    lamPow Λ s (itR L s (pt K ps t)) i = K.mul (prodR K (kt k t) s) (pt K ps t i) := by
  obtain ⟨m', hs, hh, hl⟩ := elem K wt L Λ hΛ t ps m k ht hg hk
  have hc' : ∀ e (v : Nat → R), HomR K wt e v → ∀ i,
      K.add (L (Λ v) i) (K.neg (Λ (L v) i)) = K.mul (K.add (ofN K e) (K.neg (ofN K (m' + kt k t)))) (v i) := by
    rw [hs, hN]
    exact hc
  exact lam_powR K wt m' (kt k t) L Λ hL hΛ hLw hc' (pt K ps t) hh hl s i

end

end SCBStrEig

#print axioms SCBStrEig.kt
#print axioms SCBStrEig.add_two_swap
#print axioms SCBStrEig.succ_add2
#print axioms SCBStrEig.elem
#print axioms SCBStrEig.str_eig
#print axioms SCBStrEig.str_lam
