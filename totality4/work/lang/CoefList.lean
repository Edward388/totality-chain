/-
  lang/CoefList — T49 (O3') (i') (b), bridge: **Σ_b f(b) z^b as a RootBound polynomial value**.
  For f : 𝔽_ℓ → S (the coefficients of x ∈ ℤ[C_ℓ] in a ring S), cl f n = [f(n−1), …, f(0)] (leading first):
    len_cl      |cl f n| = n
    ev_cl       evH z (cl f n) = Σ_(b ∈ allZ n) f(b)·z^b         (n ≤ ℓ)
  so φ_z(x) = evH z (cl x ℓ) and UnitRoots applies to the evaluations at the points z^c.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.UnitRoots
import lang.CMInert

namespace CoefList

open FTAChain ZMod YMChain FiniteRecChain Frobenius RootBound

variable {S : Type} (E : DetChain.CRing S) (m : Nat)

def cl (f : Zp m → S) : Nat → List S
  | 0 => []
  | k + 1 => f (mk m k) :: cl f k

theorem len_cl (f : Zp m → S) : ∀ n, (cl m f n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_cl f n)

theorem ev_cl (f : Zp m → S) (z : S) : ∀ n, n ≤ m + 1 →
    evH E z (cl m f n) = sumK E (fun b => E.mul (f b) (pw E z b.val)) (CMInert.allZ m n)
  | 0, _ => rfl
  | n + 1, h => by
    have ih := ev_cl f z n (Nat.le_trans (Nat.le_succ n) h)
    have hv : (mk m n).val = n := md_small m n h
    show E.add (E.mul (f (mk m n)) (pw E z (cl m f n).length)) (evH E z (cl m f n))
      = sumK E (fun b => E.mul (f b) (pw E z b.val)) (CMInert.allZ m n ++ [mk m n])
    rw [CMInert.sumK_app', ih, len_cl]
    show E.add (E.mul (f (mk m n)) (pw E z n)) (sumK E (fun b => E.mul (f b) (pw E z b.val)) (CMInert.allZ m n))
      = E.add (sumK E (fun b => E.mul (f b) (pw E z b.val)) (CMInert.allZ m n))
          (E.add (E.mul (f (mk m n)) (pw E z (mk m n).val)) E.zero)
    rw [hv]
    generalize sumK E (fun b => E.mul (f b) (pw E z b.val)) (CMInert.allZ m n) = X
    lib_ring

end CoefList

#print axioms CoefList.len_cl
#print axioms CoefList.ev_cl
