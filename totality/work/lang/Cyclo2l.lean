/-
  lang/Cyclo2l — T43, cycle 417: **p ≡ 1 (mod 2^a) and p ≡ 1 (mod ℓ^b) at once** (ℓ odd prime, a, b ≥ 1), i.e. p ≡ 1 (mod 2^a ℓ^b).

  Φ_{2^a ℓ^b}(x) = Φ_{ℓ^b}(−x^(2^(a−1))), and Φ_ℓ(−y) = 1 + (y − 1)(y + y³ + … + y^(ℓ−2)) is a natural number. With
  x = ℓ·(B + 2)!, y = x^(2^(a−1) ℓ^(b−1)), N₀ = Φ_ℓ(−y) ≡ 1 (mod x). For a prime q | N₀: z = −x^(2^(a−1)) has Φ_ℓ(z^(ℓ^(b−1))) = 0, so
  ℓ^b | q − 1 (ChebPow.ordpow); z^(ℓ^b) = 1 gives (x^(ℓ^b))^(2^(a−1)) = −1, so 2^a | q − 1 (Two2.ord2).
    oddsum, oddsumR, emb_pow, emb_oddsum, geo_neg, ferm1, dv_oddsum, inf_2l
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import lang.ChebPowAll
import lang.Two2Inf

namespace Cyclo2l

open FTAChain ZMod YMChain ConicSum G4Gen G4Map InfSplit Cheb

def oddsum (y : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => oddsum y k + y ^ (2 * k + 1)

def oddsumR {R : Type} (K : DetChain.CRing R) (u : R) : Nat → R
  | 0 => K.zero
  | k + 1 => K.add (oddsumR K u k) (Frobenius.pw K u (2 * k + 1))

theorem emb_pow {R : Type} (K : DetChain.CRing R) (a : Nat) : ∀ n, emb K (a ^ n) = Frobenius.pw K (emb K a) n
  | 0 => by show K.add K.zero K.one = K.one; lib_ring
  | n + 1 => by
    show emb K (a ^ n * a) = K.mul (Frobenius.pw K (emb K a) n) (emb K a)
    rw [emb_mul, emb_pow K a n]

theorem emb_oddsum {R : Type} (K : DetChain.CRing R) (y : Nat) : ∀ k, emb K (oddsum y k) = oddsumR K (emb K y) k
  | 0 => rfl
  | k + 1 => by
    show emb K (oddsum y k + y ^ (2 * k + 1)) = _
    rw [emb_add, emb_oddsum K y k, emb_pow]; rfl

theorem pw_neg {R : Type} (K : DetChain.CRing R) (u : R) (n : Nat) :
    Frobenius.pw K (K.neg u) n = K.mul (Frobenius.pw K (K.neg K.one) n) (Frobenius.pw K u n) := by
  rw [show K.neg u = K.mul (K.neg K.one) u by lib_ring, Frobenius.pw_mul]

theorem geo_neg {R : Type} (K : DetChain.CRing R) (u : R) : ∀ k,
    geo K (K.neg u) (2 * k + 1) = K.add K.one (K.mul (K.add u (K.neg K.one)) (oddsumR K u k))
  | 0 => by show K.add K.zero K.one = K.add K.one (K.mul (K.add u (K.neg K.one)) K.zero); lib_ring
  | k + 1 => by
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by lib_nat]
    show K.add (K.add (geo K (K.neg u) (2 * k + 1)) (Frobenius.pw K (K.neg u) (2 * k + 1))) (Frobenius.pw K (K.neg u) (2 * k + 1 + 1)) =
      K.add K.one (K.mul (K.add u (K.neg K.one)) (K.add (oddsumR K u k) (Frobenius.pw K u (2 * k + 1))))
    rw [geo_neg K u k, pw_neg K u (2 * k + 1), pw_neg K u (2 * k + 1 + 1)]
    show K.add (K.add _ (K.mul (Frobenius.pw K (K.neg K.one) (2 * k + 1)) (Frobenius.pw K u (2 * k + 1))))
      (K.mul (K.mul (Frobenius.pw K (K.neg K.one) (2 * k + 1)) (K.neg K.one)) (K.mul (Frobenius.pw K u (2 * k + 1)) u)) = _
    rw [pw_m1]
    lib_ring

theorem dv_oddsum (x y : Nat) (h : Dv x y) : ∀ k, Dv x (oddsum y k)
  | 0 => ⟨0, by show 0 = 0 * x; rw [Nat.zero_mul]⟩
  | k + 1 => by
    obtain ⟨r, hr⟩ := dv_oddsum x y h k
    obtain ⟨s, hs⟩ := h
    exact ⟨r + y ^ (2 * k) * s, by show oddsum y k + y ^ (2 * k) * y = _; rw [hr, hs]; generalize y ^ (2 * k) = Y; lib_nat⟩

variable (m : Nat)

theorem ferm1 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (z : Zp (2 * m + 1 + 1)) (hz : z ≠ (ring (2 * m + 1 + 1)).zero) : Frobenius.pw (ring (2 * m + 1 + 1)) z (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := by
  have hF := ZMod.fermat (2 * m + 1) hpr z
  have hzz : (ring (2 * m + 1 + 1)).mul z ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) z (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) = (ring (2 * m + 1 + 1)).zero := by
    calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) z (2 * m + 1 + 1)) z) ((ring (2 * m + 1 + 1)).neg z) := by lib_ring
      _ = (ring (2 * m + 1 + 1)).zero := by rw [show (ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) z (2 * m + 1 + 1)) z = z from hF]; lib_ring
  rcases mul_eq_zero m hpr _ _ hzz with e | e
  · exact absurd e hz
  · calc _ = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (Frobenius.pw (ring (2 * m + 1 + 1)) z (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one := by lib_ring
      _ = (ring (2 * m + 1 + 1)).one := by rw [e]; lib_ring

/-- **Primes p ≡ 1 (mod 2^(a+1)) and ≡ 1 (mod ℓ^(b+1)) beyond every bound** (ℓ = 2d + 3 prime). -/
theorem inf_2l (d a b B : Nat) (hl : ∀ k, Dv k (2 * d + 1 + 1 + 1) → k = 1 ∨ k = 2 * d + 1 + 1 + 1) :
    ∃ p, (∀ k, Dv k (p + 1) → k = 1 ∨ k = p + 1) ∧ B < p + 1 ∧ Dv (2 ^ (a + 1)) p ∧ Dv ((2 * d + 1 + 1 + 1) ^ (b + 1)) p := by
  obtain ⟨f, hf⟩ := fac_pos (B + 2)
  -- x = ℓ·(B+2)!
  have hx2 : Dv 2 ((2 * d + 1 + 1 + 1) * (f + 1)) := by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) 2 (Nat.le_add_left 1 1) (Nat.le_add_left 2 B)
    exact ⟨(2 * d + 1 + 1 + 1) * r, by rw [← hf, hr]; lib_nat⟩
  have hxL : Dv (2 * d + 1 + 1 + 1) ((2 * d + 1 + 1 + 1) * (f + 1)) := ⟨f + 1, Nat.mul_comm _ _⟩
  have hxB : ∀ q, 1 ≤ q → q ≤ B → Dv q ((2 * d + 1 + 1 + 1) * (f + 1)) := fun q h1 h2 => by
    obtain ⟨r, hr⟩ := dv_fac (B + 2) q h1 (Nat.le_trans h2 (Nat.le_add_right B 2))
    exact ⟨(2 * d + 1 + 1 + 1) * r, by rw [← hf, hr]; lib_nat⟩
  generalize hxdef : (2 * d + 1 + 1 + 1) * (f + 1) = x at hx2 hxL hxB
  have hx3 : 3 ≤ x := by
    rw [← hxdef]; exact Nat.le_trans (Nat.le_add_left 3 (2 * d)) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul (Nat.le_refl _) (Nat.le_add_left 1 f)))
  -- y = x^E, E = 2^a ℓ^b
  have hE : 1 ≤ 2 ^ a * (2 * d + 1 + 1 + 1) ^ b :=
    Nat.mul_le_mul (Cheb.pow_pos' 2 (Nat.le_add_left 1 1) a) (Cheb.pow_pos' _ (Nat.le_add_left 1 _) b)
  obtain ⟨E', hE'⟩ := le_dest2 _ _ hE
  have hxy : Dv x (x ^ (2 ^ a * (2 * d + 1 + 1 + 1) ^ b)) := by rw [← hE']; exact ⟨x ^ E', rfl⟩
  have hy2 : 2 ≤ x ^ (2 ^ a * (2 * d + 1 + 1 + 1) ^ b) := by
    rw [← hE']; exact Nat.le_trans (Nat.le_trans (Nat.le_add_left 2 1) hx3)
      (Nat.le_trans (Nat.le_of_eq (Nat.one_mul x).symm) (Nat.mul_le_mul (Cheb.pow_pos' x (Nat.le_trans (Nat.le_add_left 1 2) hx3) E') (Nat.le_refl x)))
  obtain ⟨y', hy'⟩ := le_dest2 1 _ (Nat.le_trans (Nat.le_add_left 1 1) hy2)
  rw [← hy'] at hxy hy2
  -- N₀ = 1 + y'·S, S = y + y³ + … + y^(2d+1)
  obtain ⟨r, hr⟩ := dv_oddsum x _ hxy (d + 1)
  have hN0x : 1 + y' * oddsum (y' + 1) (d + 1) = 1 + (y' * r) * x := by rw [hr]; lib_nat
  have hS1 : 1 ≤ oddsum (y' + 1) (d + 1) :=
    Nat.le_trans (Cheb.pow_pos' _ (Nat.le_add_left 1 y') _) (Nat.le_add_left _ (oddsum (y' + 1) d))
  have hy'1 : 1 ≤ y' := Nat.le_of_succ_le_succ hy2
  have hN2 : 2 ≤ 1 + y' * oddsum (y' + 1) (d + 1) :=
    Nat.add_le_add_left (Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul hy'1 hS1)) 1
  generalize hNdef : 1 + y' * oddsum (y' + 1) (d + 1) = N0 at hN0x hN2
  -- q | N₀, q | x ⟹ q | 1
  have hcop : ∀ q', Dv (q' + 1 + 1) N0 → Dv (q' + 1 + 1) x → False := fun q' h1 h2 => by
    obtain ⟨s, hs⟩ := h2
    have h3 : Dv (q' + 1 + 1) ((y' * r) * x) := ⟨y' * r * s, by rw [hs]; lib_nat⟩
    have h4 : Dv (q' + 1 + 1) ((y' * r) * x + 1) := by rw [show (y' * r) * x + 1 = N0 by rw [hN0x]; lib_nat]; exact h1
    exact dv_one_absurd q' (dv_sub (q' + 1) _ 1 h3 h4)
  obtain ⟨n', hn'⟩ := le_dest2 2 N0 hN2
  obtain ⟨l, hl', hmin⟩ := lp_exists n'
  have hq := lp_prime _ l hl' hmin
  have hqN : Dv (l + 1 + 1) N0 := by rw [← hn']; exact hl'
  rcases EveryPrime.nat_even_odd l with ⟨i, hi⟩ | ⟨m, hm⟩
  · exfalso
    have h2 : l + 1 + 1 = 2 := by
      cases hq 2 ⟨i + 1, by rw [hi]; lib_nat⟩ with
      | inl e => exact absurd e (fun e' => Nat.noConfusion (Nat.succ.inj e'))
      | inr e => exact e.symm
    rw [h2] at hqN
    exact hcop 0 hqN hx2
  · subst hm
    have hN0 : emb (ring (2 * m + 1 + 1)) N0 = (ring (2 * m + 1 + 1)).zero := emb_dv _ _ hqN
    have hX0 : emb (ring (2 * m + 1 + 1)) x ≠ (ring (2 * m + 1 + 1)).zero := fun e => hcop (2 * m + 1) hqN (dv_of_emb _ _ e)
    have hXq := ferm1 m hq _ hX0
    -- z = −x^(2^a)
    obtain ⟨c, hc⟩ := pow_odd d b
    have hgeo : geo (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) (2 ^ a))) ((2 * d + 1 + 1 + 1) ^ b)) (2 * d + 1 + 1 + 1) = (ring (2 * m + 1 + 1)).zero := by
      rw [pw_neg, hc, pw_m1, ← hc, TwoPower.pwpow, ← emb_pow, ← hy', show 2 * d + 1 + 1 + 1 = 2 * (d + 1) + 1 by lib_nat]
      have e1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (emb (ring (2 * m + 1 + 1)) (y' + 1)) = (ring (2 * m + 1 + 1)).neg (emb (ring (2 * m + 1 + 1)) (y' + 1)) := by lib_ring
      rw [e1, geo_neg, ← emb_oddsum, ← hN0, ← hNdef, emb_add (ring (2 * m + 1 + 1)) 1 (y' * oddsum (y' + 1) (d + 1)), emb_mul (ring (2 * m + 1 + 1)) y', emb_add (ring (2 * m + 1 + 1)) y' 1]
      show (ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (emb (ring (2 * m + 1 + 1)) y') ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) _) =
        (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero (ring (2 * m + 1 + 1)).one) _
      lib_ring
    have hz1 : Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) (2 ^ a))) (2 * m + 1 + 1) = (ring (2 * m + 1 + 1)).one := by
      rw [pw_neg, TwoPower.pwpow, Nat.mul_comm (2 ^ a) (2 * m + 1 + 1), ← TwoPower.pwpow, hXq, TwoPower.pwone]
      show (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (Frobenius.pw (ring (2 * m + 1 + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (2 * m + 1)) ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one = _
      rw [pw_m1]; lib_ring
    have hLpart : Dv ((2 * d + 1 + 1 + 1) ^ (b + 1)) (2 * m + 1 + 1) := by
      rcases ordpow (ring (2 * m + 1 + 1)) (2 * d + 1) hl b _ _ hgeo hz1 with h | h
      · exact h
      · exfalso
        rw [geo_one_emb] at h
        have hdl := dv_of_emb _ _ h
        cases hl _ hdl with
        | inl e => exact Nat.noConfusion (Nat.succ.inj e)
        | inr e =>
          rw [e] at hqN
          exact hcop (2 * d + 1) hqN hxL
    have h2part : Dv (2 ^ (a + 1)) (2 * m + 1 + 1) := by
      have hl1 := ellth (ring (2 * m + 1 + 1)) _ _ hgeo
      rw [TwoPower.pwpow, show (2 * d + 1 + 1 + 1) ^ b * (2 * d + 1 + 1 + 1) = 2 * (c * (2 * d + 1 + 1 + 1) + d + 1) + 1 by
        rw [hc]; lib_nat, pw_neg, pw_m1, TwoPower.pwpow] at hl1
      have hw : Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) (2 * (c * (2 * d + 1 + 1 + 1) + d + 1) + 1)) (2 ^ a) = (ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one := by
        rw [TwoPower.pwpow, Nat.mul_comm (2 * (c * (2 * d + 1 + 1 + 1) + d + 1) + 1) (2 ^ a)]
        calc _ = (ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) (Frobenius.pw (ring (2 * m + 1 + 1)) (emb (ring (2 * m + 1 + 1)) x) (2 ^ a * (2 * (c * (2 * d + 1 + 1 + 1) + d + 1) + 1)))) := by lib_ring
          _ = _ := by rw [hl1]
      refine Two2.ord2 (ring (2 * m + 1 + 1)) (Fp2Sqrt.two_ne m) a _ _ hw ?_
      rw [TwoPower.pwpow, Nat.mul_comm (2 * (c * (2 * d + 1 + 1 + 1) + d + 1) + 1) (2 * m + 1 + 1), ← TwoPower.pwpow, hXq, TwoPower.pwone]
    refine ⟨2 * m + 1 + 1, hq, ?_, h2part, hLpart⟩
    cases Nat.lt_or_ge B (2 * m + 1 + 1 + 1) with
    | inl h => exact h
    | inr h => exact absurd (hxB _ (Nat.le_add_left 1 _) h) (fun hd => hcop (2 * m + 1) hqN hd)

end Cyclo2l

#print axioms Cyclo2l.emb_pow
#print axioms Cyclo2l.emb_oddsum
#print axioms Cyclo2l.pw_neg
#print axioms Cyclo2l.geo_neg
#print axioms Cyclo2l.dv_oddsum
#print axioms Cyclo2l.ferm1
#print axioms Cyclo2l.inf_2l
