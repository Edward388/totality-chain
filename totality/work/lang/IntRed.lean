/-
  lang/IntRed — reduction ℤ → ℤ/p and divisibility (LGL P2d-0, T4, Tr20a: Gauss's lemma for monic polynomials).
  For p = m + 1, the cast z ↦ z · 1 into ℤ/p (lang/ZMod.ring) is a ring map, and
      z ↦ 0  ⇒  z = p w for some integer w,     p w ↦ 0;                                       (red_zero, red_mul)
  for integer coefficient lists, if every coefficient reduces to 0 then G = p G′ coefficientwise.  (red_list)
    rho, red_zero, red_mul, red_list
  Lean 4 core plus lang/IntCast and lang/HasseDavenport; proofs by hand (lib_ring, lib_int), no axioms.
-/
import lang.IntCast
import lang.HasseDavenport
import lang.SplitLast

namespace IntRed

open DetChain LibRing LibInt
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (scal cons_congr)

/-- **the reduction ℤ → ℤ/(m + 1) as a ring map.** -/
def rho (m : Nat) : RHom intR (ZMod.ring m) where
  f := castZ (ZMod.ring m)
  add a b := IntCast.castZ_add (ZMod.ring m) a b
  mul a b := HasseDavenport.castZ_mul (ZMod.ring m) a b
  neg a := HasseDavenport.castZ_neg (ZMod.ring m) a
  zero := rfl
  one := by
    show (ZMod.ring m).add (ZMod.ring m).one (ZMod.ring m).zero = (ZMod.ring m).one
    lib_ring

/-- **z ↦ 0 in ℤ/(m + 1) ⇒ z = (m + 1) w.** -/
theorem red_zero (m : Nat) : ∀ z : Int, castZ (ZMod.ring m) z = (ZMod.ring m).zero →
    Exists fun w : Int => z = Int.ofNat (m + 1) * w
  | Int.ofNat n, h => by
    have h1 : ZMod.mk m n = ZMod.mk m 0 := (IntCast.castN_mk m n).symm.trans h
    have h2 : ZMod.md m n = 0 := congrArg Subtype.val h1
    obtain ⟨q, hq⟩ := ZMod.md_zero_dv m n h2
    refine ⟨Int.ofNat q, ?_⟩
    rw [hq, FTAChain.nmul_comm q (m + 1)]
    rfl
  | Int.negSucc n, h => by
    have h0 : castN (ZMod.ring m) (n + 1) = (ZMod.ring m).zero := by
      have e : (ZMod.ring m).neg (castN (ZMod.ring m) (n + 1)) = (ZMod.ring m).zero := h
      have e2 : castN (ZMod.ring m) (n + 1)
          = (ZMod.ring m).neg ((ZMod.ring m).neg (castN (ZMod.ring m) (n + 1))) := by lib_ring
      rw [e2, e]
      lib_ring
    have h1 : ZMod.mk m (n + 1) = ZMod.mk m 0 := (IntCast.castN_mk m (n + 1)).symm.trans h0
    have h2 : ZMod.md m (n + 1) = 0 := congrArg Subtype.val h1
    obtain ⟨q, hq⟩ := ZMod.md_zero_dv m (n + 1) h2
    refine ⟨-(Int.ofNat q), ?_⟩
    have e : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
    rw [e, hq]
    show -(Int.ofNat q * Int.ofNat (m + 1)) = Int.ofNat (m + 1) * -(Int.ofNat q)
    lib_int

/-- **(m + 1) w ↦ 0.** -/
theorem red_mul (m : Nat) (w : Int) : castZ (ZMod.ring m) (Int.ofNat (m + 1) * w) = (ZMod.ring m).zero := by
  rw [HasseDavenport.castZ_mul]
  have e : castZ (ZMod.ring m) (Int.ofNat (m + 1)) = (ZMod.ring m).zero := by
    show castN (ZMod.ring m) (m + 1) = ZMod.mk m 0
    rw [IntCast.castN_mk]
    exact Subtype.ext (ZMod.md_self m)
  rw [e]
  lib_ring

/-- **every coefficient reduces to 0 ⇒ G = (m + 1) G′.** -/
theorem red_list (m : Nat) : ∀ G : List Int, (∀ i, castZ (ZMod.ring m) (coef intR G i) = (ZMod.ring m).zero) →
    Exists fun G' : List Int => Ext intR G (scal intR (Int.ofNat (m + 1)) G')
  | [], _ => ⟨[], fun _ => rfl⟩
  | a :: G, h => by
    obtain ⟨w, hw⟩ := red_zero m a (h 0)
    obtain ⟨G', hG'⟩ := red_list m G (fun i => h (i + 1))
    exact ⟨w :: G', cons_congr intR _ _ _ _ hw hG'⟩

end IntRed

#print axioms IntRed.rho
#print axioms IntRed.red_zero
#print axioms IntRed.red_mul
#print axioms IntRed.red_list
