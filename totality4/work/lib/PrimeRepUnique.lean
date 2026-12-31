/-
  lib/PrimeRepUnique.lean — T46 shared library (G2349, for agent1 T48–T51 and agent2): uniqueness of the
  representation of a prime by N(x, y) = x² + xy + Ky² (K ≥ 2, any class number).
  If p is prime and N(x, y) = N(u, v) = p then (u, v) is one of ±(x, y), ±(x + y, −y)
  (the units ±1 and the Galois conjugation of ℤ[(1 + √−(4K−1))/2]).
    split_prod     (xv − yu)·((x + y)v + yu) = v²·N(x, y) − y²·N(u, v)
    int_mul_zero   a·b = 0 ⇒ a = 0 ∨ b = 0 (Int, via natAbs)
    norm_zero      N(a, b) = 0 ⇒ a = b = 0 (K ≥ 2)
    same_root      N(x, y) = N(u, v) = p, p ∣ xv − yu ⇒ (u, v) = ±(x, y)
                   (lib/NormCS.cs_identity: 4p² − B² = (4K − 1)(xv − yu)², so xv − yu = 0 and N(u ∓ x, v ∓ y) = 2p ∓ B)
    prime_rep_unique  the four-way statement
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormCS

namespace LibPrimeRepUnique
open LibInt LibGcd LibNormPiA LibNormSmall LibNormCS

theorem split_prod (K x y u v : Int) :
    (x * v - y * u) * ((x + y) * v - (-y) * u) = v * v * N K x y - y * y * N K u v := by
  unfold N; lib_int

theorem natAbs_zero : ∀ a : Int, a.natAbs = 0 → a = 0
  | Int.ofNat n, h => by have h' : n = 0 := h; rw [h']; rfl
  | Int.negSucc _, h => Nat.noConfusion h

theorem nat_mul_zero : ∀ a b : Nat, a * b = 0 → a = 0 ∨ b = 0
  | 0, _, _ => Or.inl rfl
  | _, 0, _ => Or.inr rfl
  | _ + 1, _ + 1, h => Nat.noConfusion h

theorem int_mul_zero {a b : Int} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have h' := congrArg Int.natAbs h
  rw [natAbs_mul] at h'
  exact (nat_mul_zero _ _ h').elim (fun ha => Or.inl (natAbs_zero a ha)) (fun hb => Or.inr (natAbs_zero b hb))

theorem sq_zero {x : Int} (h : x * x = 0) : x = 0 := (int_mul_zero h).elim id id

/-- **Positive definiteness**: N(a, b) = 0 ⇒ a = b = 0 for K ≥ 2. -/
theorem norm_zero (k : Nat) (a b : Int) (h : N ((k + 2 : Nat) : Int) a b = 0) : a = 0 ∧ b = 0 := by
  have hk : (0 + 1 + (k + 1) : Nat) = k + 2 := by lib_nat
  have h' : a * a + a * b + ((0 + 1 + (k + 1) : Nat) : Int) * (b * b) = ((0 : Nat) : Int) := by
    rw [hk]; unfold N at h; exact h
  obtain ⟨hb, ha⟩ := norm_small 0 (k + 1) a b h'
  exact ⟨sq_zero ha, hb⟩

/-- Nat core of the size argument: 4p² = B² + (4k + 7)(pm)² forces m = 0. -/
theorem m_zero (p Bn k M : Nat) (hp : 0 < p)
    (h : 4 * (p * p) = Bn * Bn + (4 * k + 7) * ((p * (M + 1)) * (p * (M + 1)))) : False := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, by
    cases p with
    | zero => exact absurd hp (Nat.lt_irrefl 0)
    | succ p => rfl⟩
  subst hq
  have hle : 4 * ((q + 1) * (q + 1)) + 1 ≤ Bn * Bn + (4 * k + 7) * (((q + 1) * (M + 1)) * ((q + 1) * (M + 1))) := by
    lib_nat_le
  rw [← h] at hle
  exact Nat.lt_irrefl _ hle

/-- **Same root class**: N(x, y) = N(u, v) = p prime, p ∣ xv − yu ⇒ (u, v) = ±(x, y). -/
theorem same_root (k : Nat) {p : Nat} (h1 : 1 < p) (x y u v : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (huv : N ((k + 2 : Nat) : Int) u v = (p : Int))
    (hd : IDv (p : Int) (x * v - y * u)) : (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) := by
  obtain ⟨m, hm⟩ := hd
  have cs := cs_identity ((k + 2 : Nat) : Int) x y u v
  rw [hxy, huv, hm] at cs
  -- m = 0
  have hm0 : m = 0 := by
    cases hmc : m.natAbs with
    | zero => exact natAbs_zero m hmc
    | succ M =>
      exfalso
      have e : ((4 * (p * p) : Nat) : Int)
          = ((B ((k + 2 : Nat) : Int) x y u v).natAbs * (B ((k + 2 : Nat) : Int) x y u v).natAbs
             + (4 * k + 7) * ((p * (M + 1)) * (p * (M + 1))) : Nat) := by
        have e2 : (((p * (M + 1)) * (p * (M + 1)) : Nat) : Int) = ((p : Int) * m) * ((p : Int) * m) := by
          rw [sq_natAbs ((p : Int) * m), natAbs_mul, hmc]; rfl
        show (4 : Int) * ((p : Int) * (p : Int)) = (((B ((k + 2 : Nat) : Int) x y u v).natAbs
             * (B ((k + 2 : Nat) : Int) x y u v).natAbs : Nat) : Int)
             + (4 * (k : Int) + 7) * (((p * (M + 1)) * (p * (M + 1)) : Nat) : Int)
        rw [← sq_natAbs, e2]
        have e3 : (4 : Int) * ((p : Int) * (p : Int)) = (4 * (p : Int) * (p : Int) - B ((k + 2 : Nat) : Int) x y u v * B ((k + 2 : Nat) : Int) x y u v)
            + B ((k + 2 : Nat) : Int) x y u v * B ((k + 2 : Nat) : Int) x y u v := by lib_int
        rw [e3, cs]
        show (4 * ((k : Int) + 2) - 1) * _ + _ = _; lib_int
      exact m_zero p _ k M (Nat.lt_trans (Nat.lt_succ_self 0) h1) (Int.ofNat.inj e)
  rw [hm0] at cs
  -- product of the two norms vanishes
  have hprod : N ((k + 2 : Nat) : Int) (u - x) (v - y) * N ((k + 2 : Nat) : Int) (u + x) (v + y) = 0 := by
    have e : N ((k + 2 : Nat) : Int) (u - x) (v - y) * N ((k + 2 : Nat) : Int) (u + x) (v + y)
        = (4 * N ((k + 2 : Nat) : Int) x y * N ((k + 2 : Nat) : Int) u v
              - B ((k + 2 : Nat) : Int) x y u v * B ((k + 2 : Nat) : Int) x y u v)
          + (N ((k + 2 : Nat) : Int) u v - N ((k + 2 : Nat) : Int) x y) * (N ((k + 2 : Nat) : Int) u v - N ((k + 2 : Nat) : Int) x y) := by
      unfold N B; lib_int
    rw [e, hxy, huv, cs]; lib_int
  cases int_mul_zero hprod with
  | inl h0 =>
    obtain ⟨ha, hb⟩ := norm_zero k _ _ h0
    exact Or.inl ⟨calc u = (u - x) + x := by lib_int
                    _ = 0 + x := by rw [ha]
                    _ = x := by lib_int,
                  calc v = (v - y) + y := by lib_int
                    _ = 0 + y := by rw [hb]
                    _ = y := by lib_int⟩
  | inr h0 =>
    obtain ⟨ha, hb⟩ := norm_zero k _ _ h0
    exact Or.inr ⟨calc u = (u + x) - x := by lib_int
                    _ = 0 - x := by rw [ha]
                    _ = -x := by lib_int,
                  calc v = (v + y) - y := by lib_int
                    _ = 0 - y := by rw [hb]
                    _ = -y := by lib_int⟩

/-- **Uniqueness of prime representations** by x² + xy + Ky² (K ≥ 2). -/
theorem prime_rep_unique (k : Nat) {p : Nat} (hP : ∀ d, d ∣ p → d = 1 ∨ d = p) (h1 : 1 < p) (x y u v : Int)
    (hxy : N ((k + 2 : Nat) : Int) x y = (p : Int)) (huv : N ((k + 2 : Nat) : Int) u v = (p : Int)) :
    (u = x ∧ v = y) ∨ (u = -x ∧ v = -y) ∨ (u = x + y ∧ v = -y) ∨ (u = -(x + y) ∧ v = y) := by
  have hp : IDv (p : Int) ((x * v - y * u) * ((x + y) * v - (-y) * u)) :=
    ⟨v * v - y * y, by rw [split_prod, hxy, huv]; lib_int⟩
  cases euclid_int hP hp with
  | inl hA => exact (same_root k h1 x y u v hxy huv hA).elim Or.inl (fun h => Or.inr (Or.inl h))
  | inr hB =>
    have hc : N ((k + 2 : Nat) : Int) (x + y) (-y) = (p : Int) := by
      rw [← hxy]; unfold N; lib_int
    cases same_root k h1 (x + y) (-y) u v hc huv hB with
    | inl h => exact Or.inr (Or.inr (Or.inl h))
    | inr h => exact Or.inr (Or.inr (Or.inr ⟨h.1, by rw [h.2]; lib_int⟩))

end LibPrimeRepUnique

#print axioms LibPrimeRepUnique.split_prod
#print axioms LibPrimeRepUnique.int_mul_zero
#print axioms LibPrimeRepUnique.norm_zero
#print axioms LibPrimeRepUnique.m_zero
#print axioms LibPrimeRepUnique.same_root
#print axioms LibPrimeRepUnique.prime_rep_unique

#print axioms LibPrimeRepUnique.natAbs_zero
#print axioms LibPrimeRepUnique.nat_mul_zero
#print axioms LibPrimeRepUnique.sq_zero
