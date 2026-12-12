/-
  lang/Euc5Deg1 — T49 (ℓ = 5, symbols step 18, u4b): **primes above p ≡ 1 (mod 5) have degree 1**.
  𝔽_p has an element y of order 5 (lang/PrimRoot.cyclo_N), so Φ_5(y) = 0 and p | Φ_5(h) for h = y. If also
  p² | Φ_5(h), then h + p works: Φ_5(h + p) = Φ_5(h) + p·Φ_5'(h) + p²R, and p | Φ_5'(h) would give
  p | (h − 1)Φ_5'(h) + Φ_5(h) = 5h⁴, impossible as 5·y⁴ ≠ 0 in 𝔽_p. With lang/Euc5Phi.f_le1 and lang/Euc5Rat:
  every irreducible π above p ≡ 1 (mod 5) has N π = p.
    c1, cast_phi, cast_p, y_ord5, deg1_h, deg1
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import lang.Euc5Phi
import lang.PrimRoot
import lang.CubicTwo
import lang.Euc5Dvd
import lang.IntCancel
import lang.IntCast
import lang.HasseDavenport
import lib.RingTac
import lib.IntRing
import lib.Semi

namespace Euc5Deg1

open FTAChain ZMod DetChain Frobenius
open Euc5Form Euc5Bal Euc5Gcd Euc5Fact Euc5Prime Euc5Rat Euc5Phi
open LibRing (castZ castN)

variable (j : Nat)

theorem one_mul' : ∀ n : Nat, 1 * n = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (one_mul' n)

theorem pow1 (n : Nat) : n ^ 1 = n := one_mul' n

theorem sq_exp : (j + 1 + 1) * (j + 1 + 1) = (j * j + 4 * j + 3) + 1 := by lib_nat

theorem c1 : castZ (ring (j + 1)) 1 = (ring (j + 1)).one := by
  show (ring (j + 1)).add (ring (j + 1)).one (ring (j + 1)).zero = (ring (j + 1)).one
  lib_ring

theorem cast_phi (h : Int) : castZ (ring (j + 1)) (phi5 h)
    = (ring (j + 1)).add ((ring (j + 1)).add ((ring (j + 1)).add ((ring (j + 1)).add
        ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul (castZ (ring (j + 1)) h) (castZ (ring (j + 1)) h)) (castZ (ring (j + 1)) h)) (castZ (ring (j + 1)) h))
        ((ring (j + 1)).mul ((ring (j + 1)).mul (castZ (ring (j + 1)) h) (castZ (ring (j + 1)) h)) (castZ (ring (j + 1)) h)))
        ((ring (j + 1)).mul (castZ (ring (j + 1)) h) (castZ (ring (j + 1)) h))) (castZ (ring (j + 1)) h)) (ring (j + 1)).one := by
  unfold phi5
  rw [IntCast.castZ_add, IntCast.castZ_add, IntCast.castZ_add, IntCast.castZ_add, HasseDavenport.castZ_mul,
    HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, c1]

theorem cast_p : castZ (ring (j + 1)) (Int.ofNat (j + 1 + 1)) = (ring (j + 1)).zero := by
  show castN (ring (j + 1)) (j + 1 + 1) = _
  rw [IntCast.castN_mk]
  exact Subtype.ext ((nsm_one_val (j + 1) (j + 1 + 1)).symm.trans (congrArg Subtype.val (char_p (j + 1))))

theorem cast_y (y : Zp (j + 1)) : castZ (ring (j + 1)) (Int.ofNat y.val) = y := by
  show castN (ring (j + 1)) y.val = y
  rw [IntCast.castN_mk]
  exact mk_val (j + 1) y

theorem pw5 (y : Zp (j + 1)) : pw (ring (j + 1)) y 5
    = (ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul y y) y) y) y := by
  show (ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul (ring (j + 1)).one y) y) y) y) y = _
  lib_ring

/-- **an element of order 5 is a root of Φ_5, and it is nonzero.** -/
theorem y_ord5 (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (y : Zp (j + 1))
    (hy : OrdMul.Ord (ring (j + 1)) y 5) :
    castZ (ring (j + 1)) (phi5 (Int.ofNat y.val)) = (ring (j + 1)).zero ∧ y ≠ (ring (j + 1)).zero := by
  have h5 : pw (ring (j + 1)) y 5 = (ring (j + 1)).one := hy.1
  have hy1 : y ≠ (ring (j + 1)).one := fun e => by
    have h1 : pw (ring (j + 1)) y 1 = (ring (j + 1)).one := by
      rw [e]; show (ring (j + 1)).mul (ring (j + 1)).one (ring (j + 1)).one = _; lib_ring
    match hy.2 1 h1 with
    | ⟨0, hc⟩ => exact Nat.noConfusion hc
    | ⟨c + 1, hc⟩ => exact Nat.noConfusion (hc.trans (show 5 * (c + 1) = (5 * c + 4) + 1 by lib_nat)) (fun h' => Nat.noConfusion h')
  rw [pw5] at h5
  refine ⟨?_, fun e => ?_⟩
  · rw [cast_phi, cast_y]
    have hm : (ring (j + 1)).mul ((ring (j + 1)).add y ((ring (j + 1)).neg (ring (j + 1)).one))
        ((ring (j + 1)).add ((ring (j + 1)).add ((ring (j + 1)).add ((ring (j + 1)).add
          ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul y y) y) y) ((ring (j + 1)).mul ((ring (j + 1)).mul y y) y))
          ((ring (j + 1)).mul y y)) y) (ring (j + 1)).one) = (ring (j + 1)).zero := by
      calc _ = (ring (j + 1)).add ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul y y) y) y) y)
              ((ring (j + 1)).neg (ring (j + 1)).one) := by lib_ring
        _ = (ring (j + 1)).zero := by rw [h5]; lib_ring
    match ZMod.nozd j hpr _ _ hm with
    | Or.inr h0 => exact h0
    | Or.inl h0 => exact absurd (by
        calc y = (ring (j + 1)).add ((ring (j + 1)).add y ((ring (j + 1)).neg (ring (j + 1)).one)) (ring (j + 1)).one := by lib_ring
          _ = (ring (j + 1)).one := by rw [h0]; lib_ring) hy1
  · rw [e] at h5
    exact PowerSum.one_ne_zero' j (h5.symm.trans (by lib_ring))

theorem phi_shift (h p : Int) : phi5 (h + p) = phi5 h + p * (4 * (h * h * h) + 3 * (h * h) + 2 * h + 1)
    + (p * p) * (6 * (h * h) + 4 * (h * p) + p * p + 3 * h + p + 1) := by
  unfold phi5; lib_int

theorem phi_der (h : Int) : (h + -1) * (4 * (h * h * h) + 3 * (h * h) + 2 * h + 1) + phi5 h = 5 * (h * h * h * h) := by
  unfold phi5; lib_int

/-- **some h has p | Φ_5(h) and p² ∤ Φ_5(h)** (p ≡ 1 mod 5). -/
theorem deg1_h (k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h5 : j + 1 = 5 * (k + 1)) :
    ∃ h c, phi5 h = Int.ofNat (j + 1 + 1) * c ∧ ¬ ∃ e, phi5 h = (Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1)) * e := by
  match (PrimRoot.cyclo_N j hpr 4).mpr ⟨k + 1, h5⟩ with
  | ⟨y, hy⟩ =>
    have ⟨hc0, hy0⟩ := y_ord5 j hpr y hy
    have hpp : Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) = Int.ofNat ((j * j + 4 * j + 3) + 1) := by
      show Int.ofNat ((j + 1 + 1) * (j + 1 + 1)) = _
      rw [sq_exp]
    have hp0 : Int.ofNat (j + 1 + 1) ≠ 0 := fun e => Int.noConfusion e (fun h' => Nat.noConfusion h')
    match CubicTwo.cast_zero_gen (j + 1) _ hc0 with
    | ⟨c, hc⟩ =>
      match Euc5Dvd.zdec (j * j + 4 * j + 3) (phi5 (Int.ofNat y.val)) with
      | Or.inr hn => exact ⟨_, c, hc, by rw [hpp]; exact hn⟩
      | Or.inl ⟨e0, he0⟩ =>
        refine ⟨Int.ofNat y.val + Int.ofNat (j + 1 + 1),
          c + (4 * (Int.ofNat y.val * Int.ofNat y.val * Int.ofNat y.val) + 3 * (Int.ofNat y.val * Int.ofNat y.val) + 2 * Int.ofNat y.val + 1)
            + Int.ofNat (j + 1 + 1) * (6 * (Int.ofNat y.val * Int.ofNat y.val) + 4 * (Int.ofNat y.val * Int.ofNat (j + 1 + 1))
              + Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) + 3 * Int.ofNat y.val + Int.ofNat (j + 1 + 1) + 1), ?_, ?_⟩
        · rw [phi_shift, hc]; lib_int
        · intro ⟨e1, he1⟩
          rw [← hpp] at he0
          -- p·D = p²(e1 − e0 − R)
          have hD : Int.ofNat (j + 1 + 1) * (4 * (Int.ofNat y.val * Int.ofNat y.val * Int.ofNat y.val) + 3 * (Int.ofNat y.val * Int.ofNat y.val) + 2 * Int.ofNat y.val + 1)
              = Int.ofNat (j + 1 + 1) * (Int.ofNat (j + 1 + 1) * (e1 + -e0 + -(6 * (Int.ofNat y.val * Int.ofNat y.val) + 4 * (Int.ofNat y.val * Int.ofNat (j + 1 + 1))
                + Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) + 3 * Int.ofNat y.val + Int.ofNat (j + 1 + 1) + 1))) := by
            have hs := phi_shift (Int.ofNat y.val) (Int.ofNat (j + 1 + 1))
            rw [he1, he0] at hs
            calc _ = (Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1)) * e1 + -((Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1)) * e0)
                  + -((Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1)) * (6 * (Int.ofNat y.val * Int.ofNat y.val) + 4 * (Int.ofNat y.val * Int.ofNat (j + 1 + 1))
                    + Int.ofNat (j + 1 + 1) * Int.ofNat (j + 1 + 1) + 3 * Int.ofNat y.val + Int.ofNat (j + 1 + 1) + 1)) := by
                  rw [hs]; lib_int
              _ = _ := by lib_int
          have hD' := IntCancel.int_cancel _ _ _ hp0 hD
          have h5y := phi_der (Int.ofNat y.val)
          rw [hD', hc] at h5y
          have hz := congrArg (castZ (ring (j + 1))) h5y
          rw [IntCast.castZ_add, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, cast_p,
            HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, HasseDavenport.castZ_mul, cast_y] at hz
          have h50 : castZ (ring (j + 1)) 5 ≠ (ring (j + 1)).zero := fun e => by
            have e' : castN (ring (j + 1)) 5 = (ring (j + 1)).zero := e
            rw [IntCast.castN_mk] at e'
            have e2 : md (j + 1) 5 = md (j + 1) 0 := congrArg Subtype.val e'
            rw [md_small (j + 1) 5 (by rw [h5]; exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4)
              (show 5 ≤ 5 * (k + 1) by rw [show 5 * (k + 1) = 5 + 5 * k by lib_nat]; exact Nat.le_add_right 5 (5 * k)))),
              md_small (j + 1) 0 (Nat.zero_lt_succ _)] at e2
            exact Nat.noConfusion e2
          have hz' : (ring (j + 1)).mul (castZ (ring (j + 1)) 5) ((ring (j + 1)).mul ((ring (j + 1)).mul ((ring (j + 1)).mul y y) y) y)
              = (ring (j + 1)).zero := by
            rw [← hz]; lib_ring
          match ZMod.nozd j hpr _ _ hz' with
          | Or.inl h0 => exact h50 h0
          | Or.inr h0 => match ZMod.nozd j hpr _ _ h0 with
            | Or.inr h1 => exact hy0 h1
            | Or.inl h1 => match ZMod.nozd j hpr _ _ h1 with
              | Or.inr h2 => exact hy0 h2
              | Or.inl h2 => match ZMod.nozd j hpr _ _ h2 with
                | Or.inl h3 => exact hy0 h3
                | Or.inr h3 => exact hy0 h3

/-- **u4b: an irreducible π above p ≡ 1 (mod 5) has N π = p.** -/
theorem deg1 (k : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (h5 : j + 1 = 5 * (k + 1))
    (π : Int × Int × Int × Int) (hI : Irr π) (hdp : Dvd' π (zI (Int.ofNat (j + 1 + 1)))) (f : Nat) (hf : 1 ≤ f)
    (hN : Nq π = Int.ofNat ((j + 1 + 1) ^ f)) : Nq π = Int.ofNat (j + 1 + 1) := by
  match deg1_h j k hpr h5 with
  | ⟨h, c, hc, hn⟩ =>
    have hle := f_le1 π hI (j + 1 + 1) f hN hdp h c hc hn
    match f, hf, hle, hN with
    | 0, hf, _, _ => exact absurd hf (Nat.not_succ_le_zero 0)
    | 1, _, _, hN => rw [hN, pow1]
    | k' + 2, _, hle, _ => exact absurd hle (fun h' => Nat.not_succ_le_zero k' (Nat.le_of_succ_le_succ h'))

end Euc5Deg1

#print axioms Euc5Deg1.one_mul'
#print axioms Euc5Deg1.pow1
#print axioms Euc5Deg1.sq_exp
#print axioms Euc5Deg1.c1
#print axioms Euc5Deg1.cast_phi
#print axioms Euc5Deg1.cast_p
#print axioms Euc5Deg1.cast_y
#print axioms Euc5Deg1.pw5
#print axioms Euc5Deg1.y_ord5
#print axioms Euc5Deg1.phi_shift
#print axioms Euc5Deg1.phi_der
#print axioms Euc5Deg1.deg1_h
#print axioms Euc5Deg1.deg1
