/-
  lang/LocFirst — an ℓ-adically irreducible factor at any precision (LGL P2d-0, T4, Tr23f-3g, K6d-4: the local
  layer of a global splitting field is cut out by one irreducible factor of H over ℚ_ℓ, all completions of a Galois
  number field being alike). Let ℓ = l′ + 2 be prime, d = ℓ^δ w with ℓ ∤ w, and h ∈ ℤ[x] monic of degree e + 1 with
      A h + B h′ = d + ℓ^(2δ+1) E      (in polRing over ℤ; HB).
  Then for every n there are a monic integer G with GalRepW.CoefIrr ℓ G and polynomials b, e′ with
      h = G b + M_n e′,     M_n = ℓ^δ (ℓ^n (ℓ^δ ℓ))                                              (loc_first)
  by recursion on the degree: lang/LocDichE either certifies h itself, or lifts a factor G1 of smaller degree to
  precision M_n; G1 inherits a Bézout identity modulo ℓ^(2δ+1) with the same d (lang/FacDerBez), and the factor
  found for G1 divides h to the same precision.
    Mn, HB, Concl, mn_eq, loc_first
  Lean 4 core plus lang/LocDichE, lang/FacDerBez, lang/KronIrr, lang/CompHom; proofs by hand (lib_ring), no axioms.
-/
import lang.LocDichE
import lang.FacDerBez
import lang.KronIrr
import lang.CompHom
import lib.RingTac

namespace LocFirst

open DetChain LibRing
open LibInt (intR)
open Found.Mot60 (ZTest PolT mk polRing mk_eq mk_val)
open HenselPoly (derivP)
open NumField (Monic degZ)
open LocDich (intZT pow_add')

/-- the modulus ℓ^δ ((1 · ℓ^n) (ℓ^δ ℓ)) of the n-th lifting step, as HenselIter.Inv writes it. -/
abbrev Mn (l' δ n : Nat) : Int :=
  intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (intR.mul (intR.mul intR.one (pw intR (Int.ofNat (l' + 1 + 1)) n))
    (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1))))

/-- the Bézout identity modulo ℓ^(2δ+1). -/
abbrev HB (l' δ w : Nat) (h A B E : List Int) : Prop :=
  (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT A) (mk intR intZT h))
      ((polRing intR intZT).mul (mk intR intZT B) (mk intR intZT (derivP intR h)))
    = (polRing intR intZT).add (mk intR intZT [Int.ofNat ((l' + 1 + 1) ^ δ * w)])
      ((polRing intR intZT).mul (mk intR intZT [Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1))]) (mk intR intZT E))

/-- the conclusion: a CoefIrr factor of h modulo M_n. -/
abbrev Concl (l' δ : Nat) (h : List Int) (n : Nat) : Prop :=
  Exists fun G : List Int => Exists fun b : PolT intR intZT => Exists fun e' : PolT intR intZT =>
    GalRepW.CoefIrr (l' + 1 + 1) G ∧
      mk intR intZT h = (polRing intR intZT).add ((polRing intR intZT).mul (mk intR intZT G) b)
        ((polRing intR intZT).mul (mk intR intZT [Mn l' δ n]) e')

/-- ℓ^(2δ+1) · ℓ^n = M_n. -/
theorem mn_eq (l' δ n : Nat) :
    intR.mul (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1))) (pw intR (Int.ofNat (l' + 1 + 1)) n) = Mn l' δ n := by
  have h1 : (l' + 1 + 1) ^ (δ + δ + 1) = (l' + 1 + 1) ^ δ * ((l' + 1 + 1) ^ δ * (l' + 1 + 1)) :=
    pow_add' (l' + 1 + 1) δ (δ + 1)
  rw [h1]
  show intR.mul (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1))))
      (pw intR (Int.ofNat (l' + 1 + 1)) n) = Mn l' δ n
  show _ = intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (intR.mul (intR.mul intR.one (pw intR (Int.ofNat (l' + 1 + 1)) n))
    (intR.mul (Int.ofNat ((l' + 1 + 1) ^ δ)) (Int.ofNat (l' + 1 + 1))))
  lib_ring

/-- **an ℓ-adically irreducible factor of h at every precision.** -/
theorem loc_first (l' : Nat) (hp : ∀ d, d ∣ (l' + 1 + 1) → d = 1 ∨ d = l' + 1 + 1) (δ w : Nat)
    (hnd : FTAChain.Dv (l' + 1 + 1) w → False) :
    ∀ (N e : Nat), e ≤ N → ∀ h A B E : List Int, Monic h → degZ h = e + 1 → HB l' δ w h A B E →
      ∀ n, Concl l' δ h n
  | 0, e, hN, h, A, B, E, hm, hd, hB, n => by
    cases LocDichE.loc_dich_e l' hp h e hm hd A B E δ w hnd hB with
    | inl hc =>
      exact ⟨h, (polRing intR intZT).one, (polRing intR intZT).zero, hc, by lib_ring⟩
    | inr hx =>
      obtain ⟨r, _, _, _, hr1, hre, _⟩ := hx
      exact absurd (Nat.le_trans hr1 (Nat.le_trans hre hN)) (Nat.not_succ_le_zero 0)
  | N + 1, e, hN, h, A, B, E, hm, hd, hB, n => by
    cases LocDichE.loc_dich_e l' hp h e hm hd A B E δ w hnd hB with
    | inl hc =>
      exact ⟨h, (polRing intR intZT).one, (polRing intR intZT).zero, hc, by lib_ring⟩
    | inr hx =>
      obtain ⟨r, a, b, S, hr1, hre, hS⟩ := hx
      obtain ⟨h1, _, hlen⟩ := hS n
      cases r with
      | zero => exact absurd hr1 (Nat.not_succ_le_zero 0)
      | succ k =>
        have hma := KronIrr.monic_app (S n).1
        have hh' : mk intR intZT h = (polRing intR intZT).add
            ((polRing intR intZT).mul (mk intR intZT ((S n).1 ++ [intR.one])) (mk intR intZT (S n).2.1.1))
            ((polRing intR intZT).mul
              (mk intR intZT [intR.mul (Int.ofNat ((l' + 1 + 1) ^ (δ + δ + 1))) (pw intR (Int.ofNat (l' + 1 + 1)) n)])
              (mk intR intZT (S n).2.2.1.1)) := by
          rw [mk_val, mk_val, mn_eq l' δ n, h1, CompHom.zero_single]
          delta Mn
          lib_ring
        obtain ⟨A1, B1, E1, hB1⟩ := FacDerBez.fac_der_bez intR intZT h _ _ _ A B E _ _ _ hh' hB
        have hk : k ≤ N := Nat.le_of_succ_le_succ (Nat.le_trans hre hN)
        obtain ⟨G, b', e'', hG, hGe⟩ := loc_first l' hp δ w hnd N k hk ((S n).1 ++ [intR.one]) A1 B1 E1
          hma.1 (hma.2.trans hlen) hB1 n
        refine ⟨G, (polRing intR intZT).mul b' (S n).2.1,
          (polRing intR intZT).add ((polRing intR intZT).mul e'' (S n).2.1) (S n).2.2.1, hG, ?_⟩
        rw [h1, hGe, CompHom.zero_single]
        delta Mn
        lib_ring

end LocFirst

#print axioms LocFirst.Mn
#print axioms LocFirst.HB
#print axioms LocFirst.Concl
#print axioms LocFirst.mn_eq
#print axioms LocFirst.loc_first
