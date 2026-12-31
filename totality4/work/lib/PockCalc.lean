/-
  lib/PockCalc.lean — T46 shared library, cycle 683 (G524, G525): binary-exponent computational version of the Pocklington test and chain examples.

    evB, pmB, pmB_val   take the exponent as a binary list (least significant first) and compute a^e mod N with core % (kernel GMP)
    pock_calc           computational Pocklington (with inverse witness v)
    n917519, n98784247763, n119903836479112085453
                        N = c·q + 1, q = 65537 (Pépin f4), 2³¹ − 1 (LLExample.m31), 2⁶¹ − 1 (LLBig.m61) — Pratt-style chains
  Lean 4 core only, no axioms.
-/
import lib.PockTest
import lib.LLBig

set_option maxRecDepth 100000

namespace LibPockCalc
open DetChain LibRing LibMod

def evB : List Bool → Nat
  | [] => 0
  | b :: bs => evB bs + evB bs + cond b 1 0

def pmB (N' a : Nat) : List Bool → Nat
  | [] => 1 % (N' + 1)
  | b :: bs => cond b (((pmB N' a bs * pmB N' a bs) % (N' + 1) * (a % (N' + 1))) % (N' + 1)) ((pmB N' a bs * pmB N' a bs) % (N' + 1))

theorem pmB_val (N' a : Nat) : ∀ bs, (pw (znR N') (mk N' a) (evB bs)).val = pmB N' a bs
  | [] => by show md (N' + 1) 1 = _; rw [← LibNatMod.mod_eq_md (pos N')]; rfl
  | b :: bs => by
    cases b with
    | false =>
      show (pw (znR N') (mk N' a) (evB bs + evB bs)).val = (pmB N' a bs * pmB N' a bs) % (N' + 1)
      rw [LibLucasDbl.pw_add']
      show md (N' + 1) ((pw (znR N') (mk N' a) (evB bs)).val * (pw (znR N') (mk N' a) (evB bs)).val) = _
      rw [pmB_val N' a bs, ← LibNatMod.mod_eq_md (pos N')]
    | true =>
      show (pw (znR N') (mk N' a) (evB bs + evB bs + 1)).val = ((pmB N' a bs * pmB N' a bs) % (N' + 1) * (a % (N' + 1))) % (N' + 1)
      show md (N' + 1) ((pw (znR N') (mk N' a) (evB bs + evB bs)).val * md (N' + 1) a) = _
      rw [LibLucasDbl.pw_add']
      show md (N' + 1) (md (N' + 1) ((pw (znR N') (mk N' a) (evB bs)).val * (pw (znR N') (mk N' a) (evB bs)).val) * md (N' + 1) a) = _
      rw [pmB_val N' a bs, ← LibNatMod.mod_eq_md (pos N'), ← LibNatMod.mod_eq_md (pos N'), ← LibNatMod.mod_eq_md (pos N')]

/-- **Computational Pocklington.** -/
theorem pock_calc (N' a q e R0 : Nat) (hq : LibPrimePow.Prime q) (hN : N' = q ^ (e + 1) * R0)
    (hF : N' + 1 < q ^ (e + 1) * q ^ (e + 1))
    (b1 : List Bool) (hb1 : evB b1 = N') (h1 : pmB N' a b1 = 1 % (N' + 1))
    (b2 : List Bool) (hb2 : evB b2 = q ^ e * R0) (v : Nat)
    (h2 : (((pmB N' a b2 + (N' * (1 % (N' + 1))) % (N' + 1)) % (N' + 1)) * (v % (N' + 1))) % (N' + 1) = 1 % (N' + 1)) :
    ∀ d, d ∣ N' + 1 → d = 1 ∨ d = N' + 1 := by
  apply LibPockTest.pock_test N' a q e R0 hq hN hF
  · apply ext N'
    have v1 := pmB_val N' a b1
    rw [hb1] at v1
    rw [v1, h1]; show _ = md (N' + 1) 1; rw [← LibNatMod.mod_eq_md (pos N')]
  · refine ⟨mk N' v, ext N' ?_⟩
    show md (N' + 1) (md (N' + 1) ((pw (znR N') (mk N' a) (q ^ e * R0)).val + md (N' + 1) (N' * md (N' + 1) 1)) * md (N' + 1) v) = md (N' + 1) 1
    have v2 := pmB_val N' a b2
    rw [hb2] at v2
    rw [v2]
    rw [← LibNatMod.mod_eq_md (pos N') 1, ← LibNatMod.mod_eq_md (pos N') v, ← LibNatMod.mod_eq_md (pos N') (N' * _),
      ← LibNatMod.mod_eq_md (pos N') (_ + _), ← LibNatMod.mod_eq_md (pos N')]
    exact h2

theorem n917519 : ∀ d, d ∣ 917519 → d = 1 ∨ d = 917519 :=
  pock_calc 917518 2 65537 0 14 ⟨by decide, LibProth.f4⟩ rfl (by decide)
    [false, true, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, true] rfl rfl
    [false, true, true, true] rfl 865827 rfl

theorem n98784247763 : ∀ d, d ∣ 98784247763 → d = 1 ∨ d = 98784247763 :=
  pock_calc 98784247762 2 2147483647 0 46 ⟨by decide, LibLLExample.m31⟩ rfl (by decide)
    [false, true, false, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true] rfl rfl
    [false, true, true, true, false, true] rfl 10455823104 rfl

theorem n119903836479112085453 : ∀ d, d ∣ 119903836479112085453 → d = 1 ∨ d = 119903836479112085453 :=
  pock_calc 119903836479112085452 2 2305843009213693951 0 52 ⟨by decide, LibLLBig.m61⟩ rfl (by decide)
    [false, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true] rfl rfl
    [false, false, true, false, true, true] rfl 44495229425376294533 rfl

end LibPockCalc

#print axioms LibPockCalc.pmB_val
#print axioms LibPockCalc.pock_calc
#print axioms LibPockCalc.n119903836479112085453

#print axioms LibPockCalc.n917519
#print axioms LibPockCalc.n98784247763
