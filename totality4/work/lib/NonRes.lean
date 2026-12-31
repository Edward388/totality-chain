/-
  lib/NonRes.lean — T46 shared library, cycle 31: existence of a quadratic nonresidue.

  p = 2m + 3 prime, 𝔽_p = LibMod.znR (k m):
    nzs j                 [mk j, …, mk 1]  (distinct nonzero elements, j ≤ p − 1)
    some_or_all           either every element of the list has the property, or some element lacks it (decidable, no classical logic)
    nonres_exists         ∃ n ≠ 0, n^((p−1)/2) = −1
    nonsquare_exists      ∃ n, ∀ b, b² ≠ n
  Proof: if every nonzero element satisfies x^(m+1) = 1 then x^(m+1) − 1 has 2(m+1) distinct roots, contradicting Poly.roots_lt.
  (The n to plug into QuadExt.frob_conj, and for constructing 𝔽_{p²}.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Legendre

namespace LibNonRes
open DetChain LibRing LibMod LibZp LibPoly LibEulerCrit

theorem some_or_all {A : Type} (P : A → Prop) [DecidablePred P] :
    ∀ l : List A, (∀ x, x ∈ l → P x) ∨ (∃ x, x ∈ l ∧ ¬ P x)
  | [] => Or.inl (fun _ h => nomatch h)
  | a :: l => by
    cases some_or_all P l with
    | inr h => obtain ⟨x, hx, hn⟩ := h; exact Or.inr ⟨x, .tail a hx, hn⟩
    | inl h =>
      by_cases ha : P a
      · exact Or.inl (fun x hx => by
          cases hx with
          | head => exact ha
          | tail _ hx' => exact h x hx')
      · exact Or.inr ⟨a, .head l, ha⟩

variable (m : Nat)

def nzs : Nat → List (ZN (k m))
  | 0 => []
  | j + 1 => mk (k m) (j + 1) :: nzs j

theorem mem_nzs {x : ZN (k m)} : ∀ {j}, x ∈ nzs m j → ∃ i, i < j ∧ x = mk (k m) (i + 1)
  | 0, h => nomatch h
  | j + 1, h => by
    cases h with
    | head => exact ⟨j, Nat.lt_succ_self j, rfl⟩
    | tail _ h' => obtain ⟨i, hi, e⟩ := mem_nzs h'; exact ⟨i, Nat.le.step hi, e⟩

theorem len_nzs : ∀ j, (nzs m j).length = j
  | 0 => rfl
  | j + 1 => congrArg (· + 1) (len_nzs j)

theorem dist_nzs : ∀ j, j ≤ k m → Dist (nzs m j)
  | 0, _ => trivial
  | j + 1, hj => ⟨fun x hx => by
      obtain ⟨i, hi, e⟩ := mem_nzs m hx
      rw [e]
      intro h
      have := congrArg Subtype.val h
      rw [val_mk m (i + 1) (Nat.lt_trans (Nat.succ_le_succ hi) (Nat.succ_le_succ hj)),
        val_mk m (j + 1) (Nat.succ_le_succ hj)] at this
      rw [Nat.succ.inj this] at hi
      exact Nat.lt_irrefl j hi,
    dist_nzs j (Nat.le_trans (Nat.le.step Nat.le.refl) hj)⟩

theorem nz_of_mem {x : ZN (k m)} {j : Nat} (hj : j ≤ k m) (hx : x ∈ nzs m j) : x ≠ (znR (k m)).zero := by
  obtain ⟨i, hi, e⟩ := mem_nzs m hx
  rw [e]
  exact mk_ne_zero m (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) (Nat.succ_le_succ (Nat.le_trans hi hj))

variable (hp : Prime1 (k m))
include hp

/-- **Existence of a nonresidue.** -/
theorem nonres_exists : ∃ n : ZN (k m), n ≠ (znR (k m)).zero ∧
    pw (znR (k m)) n (m + 1) = (znR (k m)).neg (znR (k m)).one := by
  let K := znR (k m)
  cases some_or_all (fun x => pw K x (m + 1) = K.one) (nzs m (k m)) with
  | inr h =>
    obtain ⟨x, hx, hn⟩ := h
    have hx0 := nz_of_mem m Nat.le.refl hx
    cases LibEuler.euler_pm (m + 1) hp x hx0 with
    | inl h1 => exact absurd h1 hn
    | inr h2 => exact ⟨x, hx0, h2⟩
  | inl hall =>
    exfalso
    let P : List (ZN (k m)) := addP K [K.neg K.one] (monoP K (m + 1))
    have evP : ∀ x, ev K P x = sub K (pw K x (m + 1)) K.one := by
      intro x
      show ev K (addP K [K.neg K.one] (monoP K (m + 1))) x = _
      rw [ev_addP, ev_monoP]
      show K.add (K.add (K.neg K.one) (K.mul x K.zero)) (pw K x (m + 1)) = _
      lib_ring
    have lenP : P.length = m + 1 + 1 := by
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
    have hr : ∀ x, x ∈ nzs m (k m) → ev K P x = K.zero := by
      intro x hx; rw [evP, hall x hx]; lib_ring
    have hlt := roots_lt K (zp_noZD (k m) hp) P (nzs m (k m)) notZ (dist_nzs m (k m) Nat.le.refl) hr
    rw [lenP, len_nzs] at hlt
    -- 2(m+1) < m + 2 is false
    have : m + 1 + 1 ≤ k m := by
      show m + 1 + 1 ≤ 2 * (m + 1)
      rw [show 2 * (m + 1) = (m + 1 + 1) + m by lib_nat]
      exact LibGcd.le_add' _ m
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt this)

/-- **Existence of a nonsquare.** -/
theorem nonsquare_exists : ∃ n : ZN (k m), ∀ b, (znR (k m)).mul b b ≠ n := by
  obtain ⟨n, hn0, hn⟩ := nonres_exists m hp
  refine ⟨n, fun b hb => ?_⟩
  have := (euler_criterion m hp n hn0).2 ⟨b, hb⟩
  rw [hn] at this
  exact LibLeg.neg_one_ne m this

end LibNonRes

#print axioms LibNonRes.some_or_all
#print axioms LibNonRes.nonres_exists
#print axioms LibNonRes.nonsquare_exists

#print axioms LibNonRes.mem_nzs
#print axioms LibNonRes.len_nzs
#print axioms LibNonRes.dist_nzs
#print axioms LibNonRes.nz_of_mem
