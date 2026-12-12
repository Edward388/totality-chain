/-
  lang/G4b1 — G4 (b1), the arithmetic half: **an L-series whose Euler factors at p ≠ 11 are 1 − a_p X + p X² with
  a_p ≡ 1 + p (mod 5) is ≡ σ(n) (mod 5) at every n prime to 11**.
  The Euler factor's characteristic polynomial x² − a_p x + p ≡ (x − 1)(x − p) (mod 5), whose power sums are σ(p^k) = 1 + p + … + p^k:
    geo, geo_rec       G_k = 1 + p + … + p^k satisfies G_(k+2) = (1 + p) G_(k+1) − p G_k
    pp_cong            c_0 = 1, c_1 = a_p ≡ 1 + p, c_(k+2) = a_p c_(k+1) − p c_k  ⇒  c_k ≡ G_k (mod 5) for all k
    pull               n ≥ 2 with p | n (p prime) ⇒ n = p^(k+1)·m, p ∤ m, m < n
    factor             n ≥ 2 ⇒ n = p^(k+1)·m with p prime, p ∤ m, m < n
    g4b1               a, s multiplicative (on p^(k+1)·m, p ∤ m), a(1) = s(1) = 1, the Euler recursion and a_p ≡ 1 + p at p ≠ 11,
                       s(p^k) = 1 + … + p^k  ⇒  a(n) ≡ s(n) = σ(n) (mod 5) for every n ≥ 1 with 11 ∤ n
  (The curve input a_p ≡ 1 + p (mod 5) for 11a is G4Count.g4; see G4b1c.) Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.G4Count

namespace G4b1

open FTAChain Frobenius

def geo (p : Int) : Nat → Int
  | 0 => 1
  | k + 1 => geo p k + pw LibInt.intR p (k + 1)

theorem geo_rec (p : Int) (k : Nat) : geo p (k + 2) = (1 + p) * geo p (k + 1) - p * geo p k := by
  show geo p k + pw LibInt.intR p (k + 1) + LibInt.intR.mul (pw LibInt.intR p (k + 1)) p = (1 + p) * (geo p k + pw LibInt.intR p (k + 1)) - p * geo p k
  generalize geo p k = g
  generalize pw LibInt.intR p (k + 1) = q
  show g + q + q * p = (1 + p) * (g + q) - p * g
  lib_int

/-- **c_k ≡ G_k (mod 5)** for the Euler-factor recursion with a_p ≡ 1 + p. -/
theorem pp_cong (A p : Int) (hA : ∃ t, A - (1 + p) = 5 * t) (c : Nat → Int) (h0 : c 0 = 1) (h1 : c 1 = A)
    (hrec : ∀ k, c (k + 2) = A * c (k + 1) - p * c k) : ∀ k, (∃ t, c k - geo p k = 5 * t) ∧ (∃ t, c (k + 1) - geo p (k + 1) = 5 * t)
  | 0 => by
    match hA with
    | ⟨t, ht⟩ =>
      refine ⟨⟨0, by rw [h0]; show (1 : Int) - 1 = 5 * 0; rfl⟩, ⟨t, ?_⟩⟩
      rw [h1, ← ht]; show A - (1 + LibInt.intR.mul LibInt.intR.one p) = A - (1 + p); rw [LibInt.intR.one_mul]
  | k + 1 => by
    match pp_cong A p hA c h0 h1 hrec k, hA with
    | ⟨_, ⟨t1, e1⟩⟩, ⟨t, ht⟩ =>
      match (pp_cong A p hA c h0 h1 hrec k).1 with
      | ⟨t0, e0⟩ =>
        refine ⟨⟨t1, e1⟩, ⟨A * t1 + geo p (k + 1) * t - p * t0, ?_⟩⟩
        rw [hrec, geo_rec]
        have ec1 : c (k + 1) = geo p (k + 1) + 5 * t1 := by rw [← e1]; lib_int
        have ec0 : c k = geo p k + 5 * t0 := by rw [← e0]; lib_int
        have eA : A = 1 + p + 5 * t := by rw [← ht]; lib_int
        rw [ec1, ec0, eA]; lib_int

theorem az : ∀ a b : Nat, a + b = 0 → a = 0
  | _, 0, h => h
  | _, _ + 1, h => Nat.noConfusion h

/-- extraction of the full power of a prime p = l + 2 dividing x + 1. -/
theorem pull (l : Nat) : ∀ fuel x, Le x fuel → Dv (l + 2) (x + 1) →
    ∃ k m, x + 1 = (l + 2) ^ (k + 1) * (m + 1) ∧ (Dv (l + 2) (m + 1) → False) ∧ Lt m x
  | 0, x, hle, ⟨q, hq⟩ => by
    cases q with
    | zero => exact absurd (hq.trans (nzero_mul _)) (fun e => Nat.noConfusion e)
    | succ q' =>
      have hlt : Lt q' x := ⟨q' * l + q' + l, Nat.succ.inj (show q' + (q' * l + q' + l + 1) + 1 = x + 1 by rw [hq]; lib_nat)⟩
      cases dv_dec (l + 1) (q' + 1) with
      | inr nd => exact ⟨0, q', by show x + 1 = 1 * (l + 2) * (q' + 1); rw [hq]; lib_nat, nd, hlt⟩
      | inl _ =>
        match hle, hlt with
        | ⟨c, hc⟩, ⟨c', hc'⟩ =>
          rw [az x c hc] at hc'
          exact Nat.noConfusion hc'
  | f + 1, x, hle, ⟨q, hq⟩ => by
    cases q with
    | zero => exact absurd (hq.trans (nzero_mul _)) (fun e => Nat.noConfusion e)
    | succ q' =>
      have hlt : Lt q' x := ⟨q' * l + q' + l, Nat.succ.inj (show q' + (q' * l + q' + l + 1) + 1 = x + 1 by rw [hq]; lib_nat)⟩
      cases dv_dec (l + 1) (q' + 1) with
      | inr nd => exact ⟨0, q', by show x + 1 = 1 * (l + 2) * (q' + 1); rw [hq]; lib_nat, nd, hlt⟩
      | inl d =>
        match hle, hlt with
        | ⟨c, hc⟩, ⟨c', hc'⟩ =>
          match pull l f q' ⟨c' + c, Nat.succ.inj (show q' + (c' + c) + 1 = f + 1 by rw [← hc, ← hc']; lib_nat)⟩ d with
          | ⟨k, m, hk, hnd, ⟨c'', hc''⟩⟩ =>
            refine ⟨k + 1, m, ?_, hnd, ⟨c'' + c' + 1, by rw [← hc', ← hc'']; lib_nat⟩⟩
            show x + 1 = (l + 2) ^ (k + 1) * (l + 2) * (m + 1)
            rw [hq]
            show (q' + 1) * (l + 2) = (l + 2) ^ (k + 1) * (l + 2) * (m + 1)
            rw [hk]
            generalize (l + 2) ^ (k + 1) = P
            lib_nat

/-- every n = i + 2 is p^(k+1)·(m+1) with p = l + 2 prime, p ∤ m + 1, m < i + 1. -/
theorem factor (i : Nat) : ∃ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) ∧ i + 2 = (l + 2) ^ (k + 1) * (m + 1) ∧
    (Dv (l + 2) (m + 1) → False) ∧ Lt m (i + 1) := by
  match lp_exists i with
  | ⟨l, hl, hmin⟩ =>
    match pull l (i + 1) (i + 1) ⟨0, rfl⟩ hl with
    | ⟨k, m, hk, hnd, hlt⟩ => exact ⟨l, k, m, lp_prime (i + 1 + 1) l hl hmin, hk, hnd, hlt⟩

/-- **G4 (b1)**: a(n) ≡ σ(n) (mod 5) at every n prime to 11. -/
theorem g4b1 (a s : Nat → Int) (ha1 : a 1 = 1) (hs1 : s 1 = 1)
    (hmA : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      a ((l + 2) ^ (k + 1) * (m + 1)) = a ((l + 2) ^ (k + 1)) * a (m + 1))
    (hmS : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      s ((l + 2) ^ (k + 1) * (m + 1)) = s ((l + 2) ^ (k + 1)) * s (m + 1))
    (hrec : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) →
      a ((l + 2) ^ (k + 2)) = a (l + 2) * a ((l + 2) ^ (k + 1)) - Int.ofNat (l + 2) * a ((l + 2) ^ k))
    (hap : ∀ l, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) → ∃ t, a (l + 2) - (1 + Int.ofNat (l + 2)) = 5 * t)
    (hsp : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → s ((l + 2) ^ k) = geo (Int.ofNat (l + 2)) k) :
    ∀ i, (Dv 11 (i + 1) → False) → ∃ t, a (i + 1) - s (i + 1) = 5 * t := by
  have hpp : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) →
      ∃ t, a ((l + 2) ^ (k + 1)) - s ((l + 2) ^ (k + 1)) = 5 * t := fun l k hp h11 => by
    have h1 : (l + 2) ^ 1 = l + 2 := by show 1 * (l + 2) = l + 2; exact (nmul_comm 1 (l + 2)).trans (nmul_one _)
    have hc := pp_cong (a (l + 2)) (Int.ofNat (l + 2)) (hap l hp h11) (fun k => a ((l + 2) ^ k)) ha1
      (by show a ((l + 2) ^ 1) = a (l + 2); rw [h1]) (fun k => hrec l k hp h11) k
    rw [hsp l (k + 1) hp]
    exact hc.2
  have main : ∀ fuel i, Le i fuel → (Dv 11 (i + 1) → False) → ∃ t, a (i + 1) - s (i + 1) = 5 * t := by
    intro fuel
    induction fuel with
    | zero =>
      intro i hle _
      match hle with
      | ⟨c, hc⟩ =>
        rw [az i c hc, ha1, hs1]; exact ⟨0, rfl⟩
    | succ f ih =>
      intro i hle h11
      cases i with
      | zero => rw [ha1, hs1]; exact ⟨0, rfl⟩
      | succ i' =>
        match factor i' with
        | ⟨l, k, m, hp, hn, hnd, ⟨c', hc'⟩⟩ =>
          match hle with
          | ⟨c, hc⟩ =>
            have hm11 : Dv 11 (m + 1) → False := fun h => h11 (by
              show Dv 11 (i' + 2); rw [hn]; exact dv_mul_left _ 11 _ h)
            have hp11 : l + 2 = 11 → False := fun e => h11 (by
              show Dv 11 (i' + 2)
              exact ⟨(l + 2) ^ k * (m + 1), by
                rw [hn, ← e]; show (l + 2) ^ k * (l + 2) * (m + 1) = (l + 2) ^ k * (m + 1) * (l + 2)
                generalize (l + 2) ^ k = P; lib_nat⟩)
            match ih m ⟨c' + c, Nat.succ.inj (show m + (c' + c) + 1 = f + 1 by rw [← hc, ← hc']; lib_nat)⟩ hm11, hpp l k hp hp11 with
            | ⟨t2, e2⟩, ⟨t1, e1⟩ =>
              refine ⟨t1 * s (m + 1) + s ((l + 2) ^ (k + 1)) * t2 + 5 * t1 * t2, ?_⟩
              show a (i' + 2) - s (i' + 2) = _
              rw [hn, hmA l k m hp hnd, hmS l k m hp hnd]
              have ea1 : a ((l + 2) ^ (k + 1)) = s ((l + 2) ^ (k + 1)) + 5 * t1 := by rw [← e1]; lib_int
              have ea2 : a (m + 1) = s (m + 1) + 5 * t2 := by rw [← e2]; lib_int
              rw [ea1, ea2]; lib_int
  exact fun i h => main i i ⟨0, rfl⟩ h

end G4b1

#print axioms G4b1.geo_rec
#print axioms G4b1.az
#print axioms G4b1.pp_cong
#print axioms G4b1.pull
#print axioms G4b1.factor
#print axioms G4b1.g4b1
