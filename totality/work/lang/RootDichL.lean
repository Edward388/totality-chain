/-
  lang/RootDichL — the dichotomy hypothesis of the consistent choice of roots, at every level (LGL P2d-0, T4, K7c,
  MG9d-3c-3h, toward the roots of the layer polynomial in Tower.galois). At level N the moduli of the two root
  tests are ℓ^(cG+N+1) for the factor G and ℓ^(cB+N+1) for the cofactor B; their exponents add up to
      M N = (cG + N + 1) + (cB + N + 1).
  If s is an approximate root of H = G·B to precision M N + a (hH), lang/RootDich.root_dich at precision M N and
  lang/RootDichM.dich_mult give: G(s) is a multiple of pm2 j (cG+N) + 2 = ℓ^(cG+N+1), or B(s) a multiple of
  pm2 j (cB+N) + 2 = ℓ^(cB+N+1) (dich_level); over the root sequences s i N this is the hypothesis hdich of
  lang/RootIdx.pick_idx_int with P N = pm2 j (cG+N), Q N = pm2 j (cB+N) (dich_idx), the moduli of lang/RootShift.
    exp_swap, dich_level, dich_idx
  Lean 4 core plus lang/RootDich, lang/RootDichM, lib/Semi (lib_nat); proofs by hand, no axioms.
-/
import lang.RootDich
import lang.RootDichM
import lib.Semi

namespace RootDichL

open DetChain LibRing
open LibInt (intR)
open LibPoly (ev)
open Found.Mot60 (mk)
open PolQuotZ (QT qRing qred)
open AdjRootZ (iota)
open LocDich (intZT)
open MonicD (MonicD)
open RootDichM (pm2)

theorem exp_swap (cG cB N : Nat) : cG + N + 1 + (cB + N) + 1 = cB + N + 1 + (cG + N + 1) := by
  lib_nat

/-- **the dichotomy at one level.** -/
theorem dich_level (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (cG cB N a c : Nat) (x β e h : QT intR intZT g)
    (hH : (qRing intR intZT g).add ((qRing intR intZT g).mul x β)
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + c)) e)
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + a)) h) :
    Or (Exists fun w : QT intR intZT g =>
        x = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cG + N) + 1 + 1))) w)
      (Exists fun w : QT intR intZT g =>
        β = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cB + N) + 1 + 1))) w) :=
  RootDichM.dich_mult g j (cG + N + 1 + (cB + N)) (cG + N) (cB + N) (cB + N + 1) (cG + N + 1) rfl
    (exp_swap cG cB N) x β
    (RootDich.root_dich j hpr g p hI f' hφ e' hdeg F U V W hG hB (cG + N + 1 + (cB + N))
      (cG + N + 1 + (cB + N + 1)) 0 a c rfl (cG + N + 1) (cB + N + 1) rfl x β e h hH)

/-- **the hypothesis hdich of RootIdx.pick_idx_int along root sequences.** -/
theorem dich_idx (j : Nat) (hpr : ∀ d, FTAChain.Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (g p : List Int)
    (hI : ResField.Irr (ZMod.ring (j + 1)) (ZpField.zpField j hpr) (p.map (IntRed.rho (j + 1)).f))
    (f' : Nat) (hφ : MonicD intR (p ++ [intR.one]) (f' + 1)) (e' : Nat) (hdeg : (e' + 1) * (f' + 1) ≤ g.length)
    (F U V W : QT intR intZT g)
    (hG : (qRing intR intZT g).add
      (pw (qRing intR intZT g) (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) (e' + 1))
      ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) F) = (qRing intR intZT g).zero)
    (hB : (qRing intR intZT g).add ((qRing intR intZT g).mul F U)
      ((qRing intR intZT g).mul (qred intR intZT g (mk intR intZT (p ++ [intR.one]))) V)
      = (qRing intR intZT g).add (qRing intR intZT g).one
        ((qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) W))
    (cG cB : Nat) (G B : List (QT intR intZT g)) (s : Nat → Nat → QT intR intZT g) (l : List Nat)
    (a c : Nat → Nat → Nat) (e h : Nat → Nat → QT intR intZT g)
    (hH : ∀ N i, i ∈ l → (qRing intR intZT g).add
        ((qRing intR intZT g).mul (ev (qRing intR intZT g) G (s i N)) (ev (qRing intR intZT g) B (s i N)))
        ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + c N i)) (e N i))
      = (qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1)))
          (cG + N + 1 + (cB + N + 1) + a N i)) (h N i)) :
    ∀ N i, i ∈ l →
      Or (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) G (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cG + N) + 1 + 1))) w)
        (Exists fun w : QT intR intZT g => ev (qRing intR intZT g) B (s i N)
          = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j (cB + N) + 1 + 1))) w) :=
  fun N i hi => dich_level j hpr g p hI f' hφ e' hdeg F U V W hG hB cG cB N (a N i) (c N i)
    (ev (qRing intR intZT g) G (s i N)) (ev (qRing intR intZT g) B (s i N)) (e N i) (h N i) (hH N i hi)

end RootDichL

#print axioms RootDichL.exp_swap
#print axioms RootDichL.dich_level
#print axioms RootDichL.dich_idx
