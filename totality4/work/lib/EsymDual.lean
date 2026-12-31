/-
  lib/EsymDual.lean — T46 shared library: duality of elementary symmetric sums (lib/Newton.esym) for two lists
  paired entry by entry with a constant product. This is the general form behind the functional equation of the
  Sym^m Euler factors (lib/TlatSym4, lib/TlatSym5, lib/TlatSymDual).
    paired c L M    x_t y_t = c entry by entry (four explicit cases, no overlapping wildcards)
    paired_len      paired lists have the same length
    pr_paired       (product of L)(product of M) = c^{length L}
    esym_dual       for length L = k + r:  e_k(M) · (product of L) = c^k · e_r(L)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymEsym

namespace LibEsymDual
open DetChain LibRing LibNewton

section
variable {V : Type} (K : CRing V)

theorem zero_ne_succ_add (a : Nat) : ∀ b : Nat, 0 = a + 1 + b → False
  | 0, h => nomatch h
  | _ + 1, h => nomatch h

/-- `x_t y_t = c` entry by entry. -/
def paired (c : V) : List V → List V → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | x :: L, y :: M => And (K.mul x y = c) (paired c L M)

theorem paired_len (c : V) : ∀ (L M : List V), paired K c L M → L.length = M.length
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: L, _ :: M, h => by
    show L.length + 1 = M.length + 1
    rw [paired_len c L M h.2]

/-- **The two products multiply to c^{length}.** -/
theorem pr_paired (c : V) : ∀ (L M : List V), paired K c L M →
    K.mul (LibNewtonLast.pr K L) (LibNewtonLast.pr K M) = LibTlatUpPow.pw K c L.length
  | [], [], _ => by show K.mul K.one K.one = K.one; lib_ring
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: L, y :: M, h => by
    show K.mul (K.mul x (LibNewtonLast.pr K L)) (K.mul y (LibNewtonLast.pr K M))
      = K.mul (LibTlatUpPow.pw K c L.length) c
    rw [← pr_paired c L M h.2, ← h.1]
    lib_ring

/-- **Duality of the elementary symmetric sums.** -/
theorem esym_dual (c : V) : ∀ (k r : Nat) (L M : List V), paired K c L M → L.length = k + r →
    K.mul (esym K M k) (LibNewtonLast.pr K L) = K.mul (LibTlatUpPow.pw K c k) (esym K L r)
  | 0, r, L, M, hp, hl => by
    have hr : L.length = r := hl.trans (by lib_nat : 0 + r = r)
    have h1 : esym K M 0 = K.one := by cases M <;> rfl
    have h2 : esym K L r = LibNewtonLast.pr K L := by
      rw [← hr]; exact LibTlatSymEsym.esym_top K L
    rw [h1, h2]
    show K.mul K.one (LibNewtonLast.pr K L) = K.mul K.one (LibNewtonLast.pr K L)
    rfl
  | k + 1, r, [], M, hp, hl => absurd hl (fun h => zero_ne_succ_add k r h)
  | k + 1, 0, x :: L, [], hp, _ => nomatch hp
  | k + 1, 0, x :: L, y :: M, hp, hl => by
    have hlen : L.length = k := by
      have : L.length + 1 = k + 1 := hl.trans (by lib_nat : k + 1 + 0 = k + 1)
      exact Nat.succ.inj this
    have hM : esym K (y :: M) (k + 1) = LibNewtonLast.pr K (y :: M) := by
      have e : (y :: M).length = k + 1 := by
        rw [← paired_len K c (x :: L) (y :: M) hp]
        show L.length + 1 = k + 1
        rw [hlen]
      rw [← e]; exact LibTlatSymEsym.esym_top K (y :: M)
    have hp2 : K.mul (LibNewtonLast.pr K (x :: L)) (LibNewtonLast.pr K (y :: M))
        = LibTlatUpPow.pw K c (x :: L).length := pr_paired K c (x :: L) (y :: M) hp
    have hlen2 : (x :: L).length = k + 1 := by show L.length + 1 = k + 1; rw [hlen]
    rw [hM, show esym K (x :: L) 0 = K.one from rfl]
    rw [show K.mul (LibNewtonLast.pr K (y :: M)) (LibNewtonLast.pr K (x :: L))
      = K.mul (LibNewtonLast.pr K (x :: L)) (LibNewtonLast.pr K (y :: M)) from by lib_ring,
      hp2, hlen2]
    show _ = K.mul (LibTlatUpPow.pw K c (k + 1)) K.one
    lib_ring
  | k + 1, r + 1, x :: L, [], hp, _ => nomatch hp
  | k + 1, r + 1, x :: L, y :: M, hp, hl => by
    have hlen : L.length = k + 1 + r := by
      have : L.length + 1 = k + 1 + r + 1 := hl.trans (by lib_nat : k + 1 + (r + 1) = k + 1 + r + 1)
      exact Nat.succ.inj this
    have ih1 := esym_dual c (k + 1) r L M hp.2 hlen
    have ih2 := esym_dual c k (r + 1) L M hp.2
      (hlen.trans (by lib_nat : k + 1 + r = k + (r + 1)))
    show K.mul (K.add (esym K M (k + 1)) (K.mul y (esym K M k))) (K.mul x (LibNewtonLast.pr K L))
      = K.mul (LibTlatUpPow.pw K c (k + 1)) (K.add (esym K L (r + 1)) (K.mul x (esym K L r)))
    have hc : K.mul x y = c := hp.1
    have hpw : LibTlatUpPow.pw K c (k + 1) = K.mul (LibTlatUpPow.pw K c k) c := rfl
    rw [show K.mul (K.add (esym K M (k + 1)) (K.mul y (esym K M k))) (K.mul x (LibNewtonLast.pr K L))
        = K.add (K.mul x (K.mul (esym K M (k + 1)) (LibNewtonLast.pr K L)))
          (K.mul (K.mul x y) (K.mul (esym K M k) (LibNewtonLast.pr K L))) from by lib_ring,
      ih1, ih2, hc, hpw]
    lib_ring
end

end LibEsymDual

#print axioms LibEsymDual.paired_len
#print axioms LibEsymDual.pr_paired
#print axioms LibEsymDual.esym_dual

#print axioms LibEsymDual.zero_ne_succ_add
