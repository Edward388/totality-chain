/-
  lang/LucRank — T43, cycle 495: U_n(s) is a divisibility sequence modulo a prime (in ℕ, no ring).

  U_k = (lu t k).1, s = t + 2.
    lu_addf     U_{a+b+1} + U_a·U_b = U_{a+1}·U_{b+1}
    cassini     U_{a+1}² = U_a·U_{a+2} + 1
    ndv_succ    r prime, r | U_a ⇒ r ∤ U_{a+1}
    dv_addU     r prime, r | U_a:  r | U_b ⇔ r | U_{a+b}
  These replace the group law behind the order: the r-rank of apparition will be the least n with r | U_n.
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.LucMul

namespace Cheb

open FTAChain

theorem dvA (d x y : Nat) (hx : Dv d x) (hy : Dv d y) : Dv d (x + y) := by
  obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy
  exact ⟨a + b, by rw [ha, hb]; lib_nat⟩

theorem lu_addf2 (t a : Nat) : ∀ b, (lu t (a + b + 1)).1 + (lu t a).1 * (lu t b).1 = (lu t (a + 1)).1 * (lu t (b + 1)).1 ∧
    (lu t (a + (b + 1) + 1)).1 + (lu t a).1 * (lu t (b + 1)).1 = (lu t (a + 1)).1 * (lu t (b + 1 + 1)).1
  | 0 => by
    refine ⟨?_, ?_⟩
    · show (lu t (a + 1)).1 + (lu t a).1 * 0 = (lu t (a + 1)).1 * (0 + 1)
      generalize (lu t (a + 1)).1 = u; generalize (lu t a).1 = v; lib_nat
    · have R := lu_rec t a
      show (lu t (a + 2)).1 + (lu t a).1 * (0 + 1) = (lu t (a + 1)).1 * ((0 + 1) + (t * (0 + 1) + 1))
      rw [show (lu t (a + 2)).1 + (lu t a).1 * (0 + 1) = (lu t (a + 2)).1 + (lu t a).1 by lib_nat, R]
      generalize (lu t (a + 1)).1 = u; lib_nat
  | b + 1 => by
    obtain ⟨h0, h1⟩ := lu_addf2 t a b
    refine ⟨h1, ?_⟩
    have R1 := lu_rec t (a + b + 1)
    have R2 := lu_rec t b
    have R3 := lu_rec t (b + 1)
    rw [show a + b + 1 + 2 = a + b + 3 by lib_nat, show a + b + 1 + 1 = a + b + 2 by lib_nat] at R1
    rw [show a + (b + 1) + 1 = a + b + 2 by lib_nat] at h1
    rw [show a + (b + 1 + 1) + 1 = a + b + 3 by lib_nat, show b + 1 + 1 + 1 = b + 1 + 2 by lib_nat]
    rw [show b + 1 + 1 = b + 2 by lib_nat] at h1 ⊢
    generalize (lu t (a + b + 3)).1 = x3 at R1 ⊢
    generalize (lu t (a + b + 2)).1 = x2 at R1 h1
    generalize (lu t (a + b + 1)).1 = x1 at R1 h0
    generalize (lu t (b + 1 + 2)).1 = y3 at R3 ⊢
    generalize (lu t (b + 2)).1 = y2 at R2 R3 h1 ⊢
    generalize (lu t (b + 1)).1 = y1 at R2 R3 h0 h1
    generalize (lu t b).1 = y0 at R2 h0
    generalize (lu t a).1 = ua at h0 h1 ⊢
    generalize (lu t (a + 1)).1 = ub at h0 h1 ⊢
    apply add_rc (x1 + ua * y0)
    calc x3 + ua * y2 + (x1 + ua * y0) = (x3 + x1) + ua * (y2 + y0) := by lib_nat
      _ = (t + 2) * x2 + ua * ((t + 2) * y1) := by rw [R1, R2]
      _ = (t + 2) * (x2 + ua * y1) := by lib_nat
      _ = (t + 2) * (ub * y2) := by rw [h1]
      _ = ub * ((t + 2) * y2) := by lib_nat
      _ = ub * (y3 + y1) := by rw [R3]
      _ = ub * y3 + ub * y1 := by lib_nat
      _ = ub * y3 + (x1 + ua * y0) := by rw [h0]

theorem lu_addf (t a b : Nat) : (lu t (a + b + 1)).1 + (lu t a).1 * (lu t b).1 = (lu t (a + 1)).1 * (lu t (b + 1)).1 :=
  (lu_addf2 t a b).1

theorem cassini (t : Nat) : ∀ a, (lu t (a + 1)).1 * (lu t (a + 1)).1 = (lu t a).1 * (lu t (a + 2)).1 + 1
  | 0 => by
    show (0 + 1) * (0 + 1) = 0 * (lu t 2).1 + 1
    generalize (lu t 2).1 = u; lib_nat
  | a + 1 => by
    have ih := cassini t a
    have R1 := lu_rec t a
    have R2 := lu_rec t (a + 1)
    rw [show a + 1 + 2 = a + 3 by lib_nat, show a + 1 + 1 = a + 2 by lib_nat] at R2
    rw [show a + 1 + 1 = a + 2 by lib_nat, show a + 1 + 2 = a + 3 by lib_nat]
    generalize (lu t (a + 3)).1 = u3 at R2 ⊢
    generalize (lu t (a + 2)).1 = u2 at R1 R2 ih ⊢
    generalize (lu t (a + 1)).1 = u1 at R1 R2 ih ⊢
    generalize (lu t a).1 = u0 at R1 ih
    apply add_rc (u0 * u2)
    calc u2 * u2 + u0 * u2 = u2 * (u2 + u0) := by lib_nat
      _ = u2 * ((t + 2) * u1) := by rw [R1]
      _ = u1 * ((t + 2) * u2) := by lib_nat
      _ = u1 * (u3 + u1) := by rw [R2]
      _ = u1 * u3 + u1 * u1 := by lib_nat
      _ = u1 * u3 + (u0 * u2 + 1) := by rw [ih]
      _ = u1 * u3 + 1 + u0 * u2 := by lib_nat

theorem ndv_succ (t l a : Nat) (ha : Dv (l + 1 + 1) (lu t a).1) (hb : Dv (l + 1 + 1) (lu t (a + 1)).1) : False := by
  have hc := cassini t a
  have h1 : Dv (l + 1 + 1) ((lu t a).1 * (lu t (a + 2)).1) := by
    obtain ⟨c, hc'⟩ := ha; exact ⟨c * (lu t (a + 2)).1, by rw [hc']; lib_nat⟩
  have h2 : Dv (l + 1 + 1) ((lu t a).1 * (lu t (a + 2)).1 + 1) := by
    rw [← hc]; obtain ⟨c, hc'⟩ := hb; exact ⟨c * (lu t (a + 1)).1, by rw [hc']; lib_nat⟩
  exact dv_one_absurd l (dv_sub (l + 1) _ 1 h1 h2)

theorem dv_addU (t l a : Nat) (hl : ∀ d, Dv d (l + 1 + 1) → d = 1 ∨ d = l + 1 + 1) (ha : Dv (l + 1 + 1) (lu t a).1) :
    ∀ b, Dv (l + 1 + 1) (lu t b).1 ↔ Dv (l + 1 + 1) (lu t (a + b)).1
  | 0 => ⟨fun _ => ha, fun _ => ⟨0, (Nat.zero_mul _).symm⟩⟩
  | b + 1 => by
    have hf := lu_addf t a b
    have hab : Dv (l + 1 + 1) ((lu t a).1 * (lu t b).1) := by
      obtain ⟨c, hc⟩ := ha; exact ⟨c * (lu t b).1, by rw [hc]; lib_nat⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 : Dv (l + 1 + 1) ((lu t a).1 * (lu t b).1 + (lu t (a + b + 1)).1) := by
        rw [Nat.add_comm ((lu t a).1 * (lu t b).1), hf]; obtain ⟨c, hc⟩ := h; exact ⟨(lu t (a + 1)).1 * c, by rw [hc]; lib_nat⟩
      exact dv_sub (l + 1) _ _ hab h2
    · have h2 : Dv (l + 1 + 1) ((lu t (a + 1)).1 * (lu t (b + 1)).1) := by
        rw [← hf]; exact dvA _ _ _ h hab
      match hU : (lu t (a + 1)).1, h2 with
      | 0, _ => exact absurd (show Dv (l + 1 + 1) (lu t (a + 1)).1 from ⟨0, hU.trans (Nat.zero_mul _).symm⟩) (ndv_succ t l a ha)
      | u + 1, h2 =>
        rcases euclid_core l u _ hl h2 with e | e
        · exact absurd (show Dv (l + 1 + 1) (lu t (a + 1)).1 by rw [hU]; exact e) (ndv_succ t l a ha)
        · exact e

end Cheb

#print axioms Cheb.dvA
#print axioms Cheb.lu_addf2
#print axioms Cheb.lu_addf
#print axioms Cheb.cassini
#print axioms Cheb.ndv_succ
#print axioms Cheb.dv_addU
