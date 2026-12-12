/-
  lang/TeichRoot — T54, cycle 828 (step 6): **the Teichmüller root exists**, abstractly: A a ring with P = p·1, P² = 0,
  red : A → F multiplicative with kernel P·A, F with y^p = y (Fermat). If red(R)^ℓ = 1 then z = R^p has
    z^ℓ = 1 in A    and    red(z) = red(R).
  For A = ℤ/p², F = 𝔽_p (RedP2) this is the root ι₂(ζ) of StickVal.
    map_pw, teich_root
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.Teich
import lang.RedP2
import lang.RootAll
import lib.RingTac

namespace TeichRoot

open Frobenius

variable {A F : Type} (K : DetChain.CRing A) (Kf : DetChain.CRing F) (red : A → F)

theorem map_pw (hmul : ∀ a b, red (K.mul a b) = Kf.mul (red a) (red b)) (hone : red K.one = Kf.one) (a : A) :
    ∀ n : Nat, red (pw K a n) = pw Kf (red a) n
  | 0 => hone
  | n + 1 => by
    show red (K.mul (pw K a n) a) = Kf.mul (pw Kf (red a) n) (red a)
    rw [hmul, map_pw hmul hone a n]

/-- **z = R^p is an ℓ-th root of unity in A lifting red(R).** -/
theorem teich_root (hmul : ∀ a b, red (K.mul a b) = Kf.mul (red a) (red b)) (hone : red K.one = Kf.one)
    (hadd : ∀ a b, red (K.add a b) = Kf.add (red a) (red b)) (hneg : ∀ a, red (K.neg a) = Kf.neg (red a))
    (p l : Nat) (hP : K.mul (nsm K p K.one) (nsm K p K.one) = K.zero)
    (hker : ∀ x, red x = Kf.zero → ∃ t, x = K.mul (nsm K p K.one) t)
    (hfer : ∀ y : F, pw Kf y p = y) (R : A) (hR : pw Kf (red R) l = Kf.one) :
    pw K (pw K R p) l = K.one ∧ red (pw K R p) = red R := by
  have hk : red (K.add (pw K R l) (K.neg K.one)) = Kf.zero := by
    rw [hadd, hneg, map_pw K Kf red hmul hone, hR, hone]; lib_ring
  obtain ⟨t, ht⟩ := hker _ hk
  have hRl : pw K R l = K.add K.one (K.mul (nsm K p K.one) t) := by
    calc pw K R l = K.add (K.add (pw K R l) (K.neg K.one)) K.one := by lib_ring
      _ = K.add (K.mul (nsm K p K.one) t) K.one := by rw [ht]
      _ = _ := by lib_ring
  refine ⟨?_, ?_⟩
  · rw [RootAll.pw_comm K R l p, hRl]
    exact Teich.teich K p t hP
  · rw [map_pw K Kf red hmul hone, hfer]

end TeichRoot

#print axioms TeichRoot.map_pw
#print axioms TeichRoot.teich_root
