/-
  lang/G4b1c — G4 (b1) for the curve 11a: y² + y = x³ − x². **The L-series coefficients a(n) of 11a satisfy a(n) ≡ σ(n) (mod 5)
  for every n ≥ 1 prime to 11.**
    cnt2_val      #E_aff(𝔽₂) = 4 (direct count), so a(2) = 2 − 4 = −2 ≡ 1 + 2 (mod 5)
    eleven_ne     11 ≠ 0 in 𝔽_p for every odd prime p ≠ 11 (p = 3, 5, 7, 9 by computation, p > 11 since 11 < p)
    hap_11a       a(p) = p − #E_aff(𝔽_p) ≡ 1 + p (mod 5) at every prime p ≠ 11 (G4Count.g4 for odd p)
    g4b1_11a      with the Euler-product structure of the L-series (a multiplicative on p^(k+1)·m, p ∤ m; a(p^(k+2)) = a(p)a(p^(k+1)) − p a(p^k)
                  for p ≠ 11; a(1) = 1) and σ (s multiplicative, s(p^k) = 1 + … + p^k): 5 | a(n) − σ(n) whenever 11 ∤ n   (G4b1.g4b1)
  The identification of a(n) with the q-expansion coefficients of η(z)²η(11z)² (modularity of 11a at every n) is G4 (b2), left open.
  Lean 4 core only, proofs by hand (lib_int, lib_nat), no axioms.
-/
import lang.G4b1
import lang.Quint16

namespace G4b1c

open FTAChain ZMod Frobenius YMChain
open LibRing (castZ castN)

/-- #{(x, y) ∈ 𝔽₂² : y² + y = x³ − x²} (in 𝔽₂: y² + y + x³ + x² = 0). -/
def cnt2 : Nat := (([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Nat × Nat)).filter (fun q => (q.2 * q.2 + q.2 + q.1 * q.1 * q.1 + q.1 * q.1) % 2 == 0)).length

theorem cnt2_val : cnt2 = 4 := rfl

theorem mk_val' (q a : Nat) : (ZMod.mk q a).val = md q a := rfl
theorem zero_val' (q : Nat) : (ring q).zero.val = 0 := rfl

theorem eleven_ne (m : Nat) (h : 2 * m + 1 + 1 + 1 = 11 → False) : G4Fix.eleven m ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  have e0 : castN (ring (2 * m + 1 + 1)) 11 = G4Fix.eleven m := by
    show ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one (ring (2 * m + 1 + 1)).zero))))))))))) = _; unfold G4Fix.eleven; lib_ring
  have e1 : castN (ring (2 * m + 1 + 1)) 11 = (ring (2 * m + 1 + 1)).zero := e0.trans e
  rw [IntCast.castN_mk] at e1
  have hv := congrArg Subtype.val e1
  match m with
  | 0 => exact Nat.noConfusion hv
  | 1 => exact Nat.noConfusion hv
  | 2 => exact Nat.noConfusion hv
  | 3 => exact Nat.noConfusion hv
  | 4 => exact h rfl
  | m' + 5 =>
    have : md (2 * (m' + 5) + 1 + 1) 11 = 11 := md_small _ 11 (by
      show 11 < 2 * (m' + 5) + 1 + 1 + 1
      rw [show 2 * (m' + 5) + 1 + 1 + 1 = 11 + (2 * m' + 1) + 1 by lib_nat]
      exact Nat.lt_succ_of_le (Nat.le_add_right 11 _))
    rw [mk_val', this, zero_val'] at hv
    exact Nat.noConfusion hv

/-- **a_p ≡ 1 + p (mod 5) at every prime p ≠ 11** for 11a, with a(p) = p − #E_aff(𝔽_p). -/
theorem hap_11a (a : Nat → Int) (ha2 : a 2 = 2 - Int.ofNat cnt2)
    (hodd : ∀ m, a (2 * m + 1 + 1 + 1) = Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G4Count.cnt m) (Pairs.pL m)) :
    ∀ l, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) → ∃ t, a (l + 2) - (1 + Int.ofNat (l + 2)) = 5 * t
  | 0, _, _ => ⟨-1, by rw [ha2, cnt2_val]; rfl⟩
  | l' + 1, hp, h11 => by
    match Quint16.par l' with
    | ⟨t, Or.inr ht⟩ =>
      exfalso
      cases hp 2 ⟨t + 2, by rw [ht]; lib_nat⟩ with
      | inl e => exact Nat.noConfusion (Nat.succ.inj e)
      | inr e =>
        rw [ht] at e
        exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e)).symm
    | ⟨t, Or.inl ht⟩ =>
      subst ht
      have hp' : ∀ d, Dv d (2 * t + 1 + 1 + 1) → d = 1 ∨ d = 2 * t + 1 + 1 + 1 := hp
      match G4Count.g4 t hp' (eleven_ne t h11) with
      | ⟨k, hk⟩ =>
        refine ⟨-k, ?_⟩
        show a (2 * t + 1 + 1 + 1) - (1 + Int.ofNat (2 * t + 1 + 1 + 1)) = 5 * -k
        rw [hodd t]
        have e : sumK LibInt.intR (G4Count.cnt t) (Pairs.pL t) = 5 * k - 1 := by rw [← hk]; lib_int
        rw [e]; lib_int

/-- **G4 (b1)**: for 11a, a(n) ≡ σ(n) (mod 5) at every n ≥ 1 with 11 ∤ n. -/
theorem g4b1_11a (a s : Nat → Int) (ha1 : a 1 = 1) (hs1 : s 1 = 1)
    (hmA : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      a ((l + 2) ^ (k + 1) * (m + 1)) = a ((l + 2) ^ (k + 1)) * a (m + 1))
    (hmS : ∀ l k m, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (Dv (l + 2) (m + 1) → False) →
      s ((l + 2) ^ (k + 1) * (m + 1)) = s ((l + 2) ^ (k + 1)) * s (m + 1))
    (hrec : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → (l + 2 = 11 → False) →
      a ((l + 2) ^ (k + 2)) = a (l + 2) * a ((l + 2) ^ (k + 1)) - Int.ofNat (l + 2) * a ((l + 2) ^ k))
    (ha2 : a 2 = 2 - Int.ofNat cnt2)
    (hodd : ∀ m, a (2 * m + 1 + 1 + 1) = Int.ofNat (2 * m + 1 + 1 + 1) - sumK LibInt.intR (G4Count.cnt m) (Pairs.pL m))
    (hsp : ∀ l k, (∀ e, Dv e (l + 2) → e = 1 ∨ e = l + 2) → s ((l + 2) ^ k) = G4b1.geo (Int.ofNat (l + 2)) k) :
    ∀ i, (Dv 11 (i + 1) → False) → ∃ t, a (i + 1) - s (i + 1) = 5 * t :=
  G4b1.g4b1 a s ha1 hs1 hmA hmS hrec (hap_11a a ha2 hodd) hsp

end G4b1c

#print axioms G4b1c.cnt2_val
#print axioms G4b1c.mk_val'
#print axioms G4b1c.zero_val'
#print axioms G4b1c.eleven_ne
#print axioms G4b1c.hap_11a
#print axioms G4b1c.g4b1_11a
