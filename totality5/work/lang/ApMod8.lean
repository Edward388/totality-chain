/-
  lang/ApMod8 — T43, cycle 152: a_p mod 8 for y² = x³ − x at p ≡ 1 (mod 4).

  π = c + di primary of norm p: d = 2e, c + d ≡ 1 (mod 4).
    prim_mod8     e even ⇒ 2c ≡ 2 (8) and p ≡ 1 (8);  e odd ⇒ 2c ≡ −2 (8) and p ≡ 5 (8)
    ap_mod8       p = 8l + 1 ⇒ a_p ≡ 2 (mod 8);  p = 8l + 5 ⇒ a_p ≡ −2 (mod 8)
    count_mod8    8 | #E(𝔽_p) = p + 1 − a_p at every p ≡ 1 (mod 4)
  The 2-adic shadow of the CM form: a_p ≡ 2 (mod 4) at every split p, and its class mod 8 is the class of p mod 8.

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.GaussAp
import lang.EveryPrime

namespace ApMod8

open FTAChain ZMod YMChain FiniteRecChain LibGcd GaussInt

theorem prim_mod8 (c d : Int) (hP : Primary ⟨c, d⟩) :
    ((∃ k, 2 * c - 2 = 8 * k) ∧ ∃ l, c * c + d * d = 8 * l + 1) ∨
    ((∃ k, 2 * c + 2 = 8 * k) ∧ ∃ l, c * c + d * d = 8 * l + 5) := by
  match hP with
  | ⟨⟨e, hd⟩, ⟨t, hcd⟩⟩ =>
    have hd' : d = 2 * e := hd
    have hcd' : c + d - 1 = 4 * t := hcd
    have hc : c = 1 - d + 4 * t := by rw [← hcd']; lib_int
    cases int_even_odd e with
    | inl h =>
      match h with
      | ⟨g, hg⟩ =>
        left
        rw [hc, hd', hg]
        exact ⟨⟨t - g, by lib_int⟩, ⟨(t - g) + 2 * (t - g) * (t - g) + 2 * g * g, by lib_int⟩⟩
    | inr h =>
      match h with
      | ⟨g, hg⟩ =>
        right
        rw [hc, hd', hg]
        exact ⟨⟨t - g, by lib_int⟩, ⟨-(t - g) + 2 * (t - g) * (t - g) + 2 * g * g + 2 * g, by lib_int⟩⟩

theorem one_ne_five (l l' : Int) (h : 8 * l + 1 = 8 * l' + 5) : False :=
  two_ne_one (l - l') (CubicTrace.cancel_N 4 (fun e => Nat.noConfusion e) (2 * (l - l')) 1
    (show (4 : Int) * (2 * (l - l')) = 4 * 1 by
      rw [show (4 : Int) * (2 * (l - l')) = 8 * l + 1 - (8 * l' + 5) + 4 by lib_int, h]; lib_int))

/-- **a_p mod 8.** -/
theorem ap_mod8 (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1) :
    ((∃ l, Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) = 8 * l + 1) → ∃ k,
      -sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x))
        (FinField.ffp (2 * j + 1) hpr).els - 2 = 8 * k) ∧
    ((∃ l, Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) = 8 * l + 5) → ∃ k,
      -sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x))
        (FinField.ffp (2 * j + 1) hpr).els + 2 = 8 * k) := by
  match GaussAp.exists_i j hpr with
  | ⟨i, hi⟩ =>
    match FinPrimary.fin_ap_primary (FinField.ffp (2 * j + 1) hpr) (fun x => x.val) (GaussAp.val_inj (2 * j + 1)) i hi with
    | ⟨a, b, hab, hPa, hS⟩ =>
      have hab' : a * a + b * b = Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) := by
        rw [hab]; exact congrArg Int.ofNat (show 2 * (2 * j + 1 + 1) + 1 = 2 * (2 * j + 1) + 1 + 1 + 1 by lib_nat)
      rw [hS]
      cases prim_mod8 a b hPa with
      | inl h =>
        match h with
        | ⟨hk, ⟨l, hl⟩⟩ =>
          exact ⟨fun _ => hk, fun ⟨l', hl'⟩ => absurd (hl.symm.trans (hab'.trans hl')) (fun e => one_ne_five l l' e)⟩
      | inr h =>
        match h with
        | ⟨hk, ⟨l, hl⟩⟩ =>
          exact ⟨fun ⟨l', hl'⟩ => absurd (hl'.symm.trans (hab'.symm.trans hl)) (fun e => one_ne_five l' l e), fun _ => hk⟩

/-- **8 | #E(𝔽_p) = p + 1 − a_p** for y² = x³ − x at every p ≡ 1 (mod 4). -/
theorem count_mod8 (j : Nat) (hpr : ∀ d, Dv d (2 * (2 * j + 1) + 1 + 1 + 1) → d = 1 ∨ d = 2 * (2 * j + 1) + 1 + 1 + 1) :
    ∃ k, Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) + 1 - (-sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x)) (FinField.ffp (2 * j + 1) hpr).els) = 8 * k := by
  have h := ap_mod8 j hpr
  generalize -sumK LibInt.intR (fun x => FinField.chi (FinField.ffp (2 * j + 1) hpr) (FinSign.f (FinField.ffp (2 * j + 1) hpr) x)) (FinField.ffp (2 * j + 1) hpr).els = A at h ⊢
  cases EveryPrime.nat_even_odd j with
  | inl hj =>
    match hj with
    | ⟨g, hg⟩ =>
      have hp : Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) = 8 * Int.ofNat g + 5 := by
        rw [hg]; show Int.ofNat (2 * (2 * (2 * g) + 1) + 1 + 1 + 1) = Int.ofNat (8 * g + 5)
        exact congrArg Int.ofNat (by lib_nat)
      match h.2 ⟨Int.ofNat g, hp⟩ with
      | ⟨k, hk⟩ => exact ⟨Int.ofNat g + 1 - k, by rw [hp, show A = 8 * k - 2 by rw [← hk]; lib_int]; lib_int⟩
  | inr hj =>
    match hj with
    | ⟨g, hg⟩ =>
      have hp : Int.ofNat (2 * (2 * j + 1) + 1 + 1 + 1) = 8 * Int.ofNat (g + 1) + 1 := by
        rw [hg]; show Int.ofNat (2 * (2 * (2 * g + 1) + 1) + 1 + 1 + 1) = Int.ofNat (8 * (g + 1) + 1)
        exact congrArg Int.ofNat (by lib_nat)
      match h.1 ⟨Int.ofNat (g + 1), hp⟩ with
      | ⟨k, hk⟩ => exact ⟨Int.ofNat (g + 1) - k, by rw [hp, show A = 8 * k + 2 by rw [← hk]; lib_int]; lib_int⟩

end ApMod8

#print axioms ApMod8.prim_mod8
#print axioms ApMod8.one_ne_five
#print axioms ApMod8.ap_mod8
#print axioms ApMod8.count_mod8
