/-
  lang/RootDichM — the dichotomy of lang/RootDich in the multiple form used by lang/RootFix (LGL P2d-0, T4, K7c,
  MG9d-3c-3f, toward the roots of the layer polynomial in Tower.galois). The moduli ℓ^(K+1), ℓ = j + 2, are written
  as pm2 j K + 2 by a structural recursion without subtraction (pm2_eq), and consecutive ones divide each other
  (pm2_step, the hypothesis hP of RootFix.pick). In the layer ℤ[y]/(g), ι(ℓ)^K = ι(ℓ^K) (pw_layer), and
      x = ι(ℓ)^K w + ι(ℓ)^(K+s) y   ⇒   x = ι(ℓ^K) (w + ι(ℓ)^s y)                                 (mult_of_split)
  so the two alternatives of RootDich.root_dich, with K1 = K′ + 1, L1 = L′ + 1 and N + 1 = K1 + s1 = L1 + s2, give
      G(s) = ι(pm2 j K′ + 2) a   or   b(s) = ι(pm2 j L′ + 2) a                                       (dich_mult)
  the hypothesis hdich of RootFix.pick at one precision.
    pm2, pm2_eq, pm2_step, pw_layer, split_pw, mult_of_split, mult_pm2, dich_mult
  Lean 4 core plus lang/HSplitE, lib/Semi (lib_nat); proofs by hand (lib_ring), no axioms.
-/
import lang.HSplitE
import lib.Semi
import lib.RingTac

namespace RootDichM

open DetChain LibRing
open LibInt (intR)
open PolQuotZ (QT qRing)
open AdjRootZ (iota)
open LocDich (intZT)

/-- pm2 j K + 2 = (j + 2)^(K+1), without subtraction. -/
def pm2 (j : Nat) : Nat → Nat
  | 0 => j
  | K + 1 => pm2 j K * (j + 2) + 2 * j + 2

theorem pm2_eq (j : Nat) : ∀ K : Nat, pm2 j K + 1 + 1 = (j + 1 + 1) ^ (K + 1)
  | 0 => by
    show j + 1 + 1 = 1 * (j + 1 + 1)
    lib_nat
  | K + 1 => by
    show pm2 j K * (j + 2) + 2 * j + 2 + 1 + 1 = (j + 1 + 1) ^ (K + 1) * (j + 1 + 1)
    rw [← pm2_eq j K]
    lib_nat

/-- **consecutive moduli divide each other.** -/
theorem pm2_step (j K : Nat) : Exists fun c : Nat => pm2 j (K + 1) + 1 + 1 = (pm2 j K + 1 + 1) * c :=
  ⟨j + 1 + 1, by
    show pm2 j K * (j + 2) + 2 * j + 2 + 1 + 1 = (pm2 j K + 1 + 1) * (j + 1 + 1)
    lib_nat⟩

/-- ι(ℓ)^K = ι(ℓ^K) in the layer. -/
theorem pw_layer (g : List Int) (a K : Nat) :
    pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat a)) K = (iota intR intZT g).f (Int.ofNat (a ^ K)) := by
  rw [← HSplitE.pw_iota intR intZT g (Int.ofNat a) K, HSplitE.pw_ofNat a K]

section
variable {R : Type} (K : CRing R)

theorem split_pw (l w y : R) (k s : Nat) :
    K.add (K.mul (pw K l k) w) (K.mul (pw K l (k + s)) y) = K.mul (pw K l k) (K.add w (K.mul (pw K l s) y)) := by
  rw [HSplitC.pw_add K l k s]
  lib_ring

end

/-- **a split with a higher power is a multiple of the lower one.** -/
theorem mult_of_split (g : List Int) (a k s : Nat) (x w y : QT intR intZT g)
    (hx : x = (qRing intR intZT g).add
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat a)) k) w)
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat a)) (k + s)) y)) :
    Exists fun b : QT intR intZT g => x = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (a ^ k))) b :=
  ⟨(qRing intR intZT g).add w
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat a)) s) y), by
    rw [hx, split_pw (qRing intR intZT g), pw_layer g a k]⟩

/-- the same with the modulus written as pm2 j K′ + 2. -/
theorem mult_pm2 (g : List Int) (j k' s : Nat) (x w y : QT intR intZT g)
    (hx : x = (qRing intR intZT g).add
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (k' + 1)) w)
      ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (k' + 1 + s)) y)) :
    Exists fun b : QT intR intZT g =>
      x = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j k' + 1 + 1))) b := by
  rw [pm2_eq j k']
  exact mult_of_split g (j + 1 + 1) (k' + 1) s x w y hx

/-- **the dichotomy of RootDich as multiples of the moduli pm2 + 2.** -/
theorem dich_mult (g : List Int) (j N k' l' s1 s2 : Nat) (hK : N + 1 = k' + 1 + s1) (hL : N + 1 = l' + 1 + s2)
    (x β : QT intR intZT g)
    (h : Or (Exists fun w : QT intR intZT g => Exists fun y : QT intR intZT g =>
        x = (qRing intR intZT g).add
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (k' + 1)) w)
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y))
      (Exists fun w : QT intR intZT g => Exists fun y : QT intR intZT g =>
        β = (qRing intR intZT g).add
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (l' + 1)) w)
          ((qRing intR intZT g).mul (pw (qRing intR intZT g) ((iota intR intZT g).f (Int.ofNat (j + 1 + 1))) (N + 1)) y))) :
    Or (Exists fun b : QT intR intZT g =>
        x = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j k' + 1 + 1))) b)
      (Exists fun b : QT intR intZT g =>
        β = (qRing intR intZT g).mul ((iota intR intZT g).f (Int.ofNat (pm2 j l' + 1 + 1))) b) :=
  match h with
  | Or.inl ⟨w, y, hx⟩ => Or.inl (mult_pm2 g j k' s1 x w y (by rw [← hK]; exact hx))
  | Or.inr ⟨w, y, hb⟩ => Or.inr (mult_pm2 g j l' s2 β w y (by rw [← hL]; exact hb))

end RootDichM

#print axioms RootDichM.pm2
#print axioms RootDichM.pm2_eq
#print axioms RootDichM.pm2_step
#print axioms RootDichM.pw_layer
#print axioms RootDichM.split_pw
#print axioms RootDichM.mult_of_split
#print axioms RootDichM.mult_pm2
#print axioms RootDichM.dich_mult
