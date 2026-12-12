/-
  lang/UnitCirc4 — T49 (O3') (iii), step 4: **u·ū = 1 + t·N in ℤ[C_ℓ] ⇒ u = c·N ± σ^k** (ℓ = p + 2 prime).
  ū = σ_(−1)(u) (CycGal.gsig with d = −1). Reading two coefficients of u·ū:
    coef0      (u ū)(0) = Σ_a u(a)²
    aug        Σ_b (u ū)(b) = (Σ_a u(a))·(Σ_b ū(b)) = (Σ u)²
    list forms sq, sm, ln of the coefficient list (UnitCirc1)
    unit_circ  (u ū)(b) = [b = 0] + t for all b ⇒ ∃ c ε k-form: the list (u(a) − c)_a has sum ε = ±1 and is a signed
               unit vector (UnitCirc2.OneHot) — i.e. u = c·N + ε σ^k: every u with u ū ≡ 1 (mod N) is ±ζ^k in ℤ[ζ_ℓ].
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.UnitCirc3
import lang.CycGal

namespace UnitCirc4

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing UnitCirc1 UnitCirc2
open FiniteRecChain (ite_pos')

variable (m : Nat)

/-- −1 in 𝔽_ℓ. -/
def e : Zp m := (ring m).neg (ring m).one

theorem e_sq : (ring m).mul (e m) (e m) = (ring m).one := by
  show (ring m).mul ((ring m).neg (ring m).one) ((ring m).neg (ring m).one) = (ring m).one
  lib_ring

def ubar (u : V Int (m + 1)) : V Int (m + 1) := CycGal.gsig LibInt.intR m (e m) u

theorem sq_map (f : Zp m → Int) : ∀ l : List (Zp m), sumK LibInt.intR (fun a => f a * f a) l = sq (l.map f)
  | [] => rfl
  | a :: l => by
    show f a * f a + sumK LibInt.intR (fun a => f a * f a) l = f a * f a + sq (l.map f)
    rw [sq_map f l]

theorem sm_map (f : Zp m → Int) : ∀ l : List (Zp m), sumK LibInt.intR f l = sm (l.map f)
  | [] => rfl
  | a :: l => by
    show f a + sumK LibInt.intR f l = f a + sm (l.map f)
    rw [sm_map f l]

theorem ln_app (f : Zp m → Int) (x : Zp m) : ∀ l : List (Zp m), ln ((l ++ [x]).map f) = ln (l.map f) + 1
  | [] => by show (1 : Int) + 0 = 0 + 1; lib_int
  | a :: l => by
    show 1 + ln ((l ++ [x]).map f) = 1 + ln (l.map f) + 1
    rw [ln_app f x l]; lib_int

theorem ln_allZ (f : Zp m → Int) : ∀ n, ln ((CMInert.allZ m n).map f) = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show ln ((CMInert.allZ m n ++ [mk m n]).map f) = Int.ofNat (n + 1)
    rw [ln_app, ln_allZ f n] <;> rfl

theorem ln_L (f : Zp m → Int) : ln ((L m).map f) = Int.ofNat (m + 1) := ln_allZ m f (m + 1)

theorem sum_const (t : Int) : ∀ l : List (Zp m), sumK LibInt.intR (fun _ => t) l = ln (l.map (fun _ => t)) * t
  | [] => by show (0 : Int) = 0 * t; lib_int
  | a :: l => by
    show t + sumK LibInt.intR (fun _ => t) l = (1 + ln (l.map (fun _ => t))) * t
    rw [sum_const t l]; lib_int

/-- (u ū)(0) = Σ_a u(a)². -/
theorem coef0 (u : V Int (m + 1)) :
    gt LibInt.intR m (gmul LibInt.intR m u (ubar m u)) (ring m).zero
      = sumK LibInt.intR (fun a => gt LibInt.intR m u a * gt LibInt.intR m u a) (L m) := by
  rw [gt_mul]
  apply sumK_ext
  intro a
  show gt LibInt.intR m u a * gt LibInt.intR m (CycGal.gsig LibInt.intR m (e m) u) ((ring m).add (ring m).zero ((ring m).neg a))
    = gt LibInt.intR m u a * gt LibInt.intR m u a
  rw [CycGal.gt_gsig]
  have h : (ring m).mul ((ring m).add (ring m).zero ((ring m).neg a)) (e m) = a := by
    show (ring m).mul ((ring m).add (ring m).zero ((ring m).neg a)) ((ring m).neg (ring m).one) = a
    lib_ring
  rw [h]

/-- Σ_b (u v)(b) = (Σ u)(Σ v). -/
theorem aug_mul (u v : V Int (m + 1)) :
    sumK LibInt.intR (gt LibInt.intR m (gmul LibInt.intR m u v)) (L m)
      = sumK LibInt.intR (gt LibInt.intR m u) (L m) * sumK LibInt.intR (gt LibInt.intR m v) (L m) := by
  rw [sumK_ext LibInt.intR _ _ (gt_mul LibInt.intR m u v), sumK_swap]
  show _ = LibInt.intR.mul (sumK LibInt.intR (gt LibInt.intR m u) (L m)) (sumK LibInt.intR (gt LibInt.intR m v) (L m))
  rw [sumK_mul]
  apply sumK_ext
  intro a
  exact (shift LibInt.intR m (fun b => LibInt.intR.mul (gt LibInt.intR m u a) (gt LibInt.intR m v b)) ((ring m).neg a)).trans
    (mul_sumK LibInt.intR _ _ _).symm

/-- Σ ū = Σ u. -/
theorem aug_bar (u : V Int (m + 1)) :
    sumK LibInt.intR (gt LibInt.intR m (ubar m u)) (L m) = sumK LibInt.intR (gt LibInt.intR m u) (L m) := by
  show sumK LibInt.intR (gt LibInt.intR m (CycGal.gsig LibInt.intR m (e m) u)) (L m) = _
  rw [sumK_ext LibInt.intR _ _ (CycGal.gt_gsig LibInt.intR m (e m) u)]
  exact CycGal.scale_sum LibInt.intR m (e m) (e m) (e_sq m) (gt LibInt.intR m u)

theorem sum_delta : sumK LibInt.intR (fun b => delta LibInt.intR b (ring m).zero) (L m) = 1 := by
  show sumK LibInt.intR (fun b => delta LibInt.intR b (ring m).zero) (CMInert.allZ m (m + 1)) = 1
  rw [CMInert.count_allZ m LibInt.intR (ring m).zero (m + 1) (Nat.le_refl _)]
  exact ite_pos' _ _ (md_lt m 0)

/-- **u ū = 1 + tN ⇒ u = c·N ± σ^k** (ℓ = p + 2 prime). -/
theorem unit_circ (p : Nat) (hp : ∀ d, Dv d (p + 1 + 1) → d = 1 ∨ d = p + 1 + 1) (u : V Int (p + 1 + 1)) (t : Int)
    (hu : ∀ b, gt LibInt.intR (p + 1) (gmul LibInt.intR (p + 1) u (ubar (p + 1) u)) b
      = LibInt.intR.add (delta LibInt.intR b (ring (p + 1)).zero) t) :
    ∃ c ε, (ε = 1 ∨ ε = -1) ∧ sm (((L (p + 1)).map (gt LibInt.intR (p + 1) u)).map (fun a => a - c)) = ε ∧
      OneHot (((L (p + 1)).map (gt LibInt.intR (p + 1) u)).map (fun a => a - c)) := by
  have hn : ln ((L (p + 1)).map (gt LibInt.intR (p + 1) u)) = Int.ofNat (p + 1 + 1) := ln_L (p + 1) _
  have hq : sq ((L (p + 1)).map (gt LibInt.intR (p + 1) u)) = 1 + t := by
    rw [← sq_map, ← coef0, hu]
    show (if (ring (p + 1)).zero = (ring (p + 1)).zero then (1 : Int) else 0) + t = 1 + t
    rw [ite_pos' _ _ rfl]
  have hs : sm ((L (p + 1)).map (gt LibInt.intR (p + 1) u)) * sm ((L (p + 1)).map (gt LibInt.intR (p + 1) u))
      = 1 + Int.ofNat (p + 1 + 1) * t := by
    rw [← sm_map]
    have h1 := aug_mul (p + 1) u (ubar (p + 1) u)
    rw [aug_bar, sumK_ext LibInt.intR _ _ hu, sumK_add, sum_delta, sum_const, ln_L] at h1
    exact h1.symm
  exact UnitCirc3.unit_vec p hp _ t hn hq hs

end UnitCirc4

#print axioms UnitCirc4.e_sq
#print axioms UnitCirc4.sq_map
#print axioms UnitCirc4.sm_map
#print axioms UnitCirc4.ln_app
#print axioms UnitCirc4.ln_allZ
#print axioms UnitCirc4.ln_L
#print axioms UnitCirc4.sum_const
#print axioms UnitCirc4.coef0
#print axioms UnitCirc4.aug_mul
#print axioms UnitCirc4.aug_bar
#print axioms UnitCirc4.sum_delta
#print axioms UnitCirc4.unit_circ
