/-
  lang/LocRes — LGL Shimura step, piece E2 (restriction maps of the structure sheaf between basic opens). For
  D(f g) ⊆ D(f), the restriction R_f → R_(fg) sends x / f^n to (x g^n) / (f g)^n (res). It respects the equality
  of fractions of lang/LocEqv:
      x/f^n = y/f^m in R_f  ⇒  res(x/f^n) = res(y/f^m) in R_(fg)                    (res_wd)
  with witness k when f^k (x f^m − y f^n) = 0, via the identity res_key (powers as atoms):
      (fg)^k (x g^n (fg)^m − y g^m (fg)^n) = g^k g^n g^m · f^k (x f^m − y f^n).
  and it is multiplicative (res_mul): res(x/f^n) res(y/f^m) = res((x y)/f^(n+m)) on the nose.
    res_key, res_wd, res_mul
  Lean 4 core plus lang/LocEqv; proofs by hand (lib_ring), no axioms.
-/
import lang.LocEqv

namespace LocRes

open DetChain LibRing FrobTrace2 FrobBase LocEqv

section
variable {R : Type} (K : CRing R)

theorem res_key (fk gk fn gn fm gm x y : R) :
    K.mul (K.mul fk gk) (K.add (K.mul (K.mul x gn) (K.mul fm gm)) (K.neg (K.mul (K.mul y gm) (K.mul fn gn))))
      = K.mul (K.mul gk (K.mul gn gm)) (K.mul fk (K.add (K.mul x fm) (K.neg (K.mul y fn)))) := by
  lib_ring

/-- **restriction to D(fg) is well defined on fractions.** -/
theorem res_wd (f g x y : R) (n m : Nat) (h : LocEq K f x y n m) :
    LocEq K (K.mul f g) (K.mul x (powR K g n)) (K.mul y (powR K g m)) n m := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [pow_mulB K f g k, pow_mulB K f g m, pow_mulB K f g n,
    res_key K (powR K f k) (powR K g k) (powR K f n) (powR K g n) (powR K f m) (powR K g m) x y, hk]
  lib_ring

/-- **restriction is multiplicative.** -/
theorem res_mul (g x y : R) (n m : Nat) :
    K.mul (K.mul x (powR K g n)) (K.mul y (powR K g m)) = K.mul (K.mul x y) (powR K g (n + m)) := by
  rw [pow_addR K g n m]
  lib_ring

end

end LocRes

#print axioms LocRes.res_key
#print axioms LocRes.res_wd
#print axioms LocRes.res_mul
