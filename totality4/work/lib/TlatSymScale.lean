/-
  lib/TlatSymScale.lean — T46 shared library: scaling the Satake parameters multiplies every coefficient of the
  Sym^m Euler factor by a power of c. This extends lib/TlatSymTrace.st_twist (the trace, k = 1) to all k.
    esym_map_scale   e_k(map (c·) L) = c^k e_k(L)
    rts_scale        rts (c al) (c be) i j = map (c^{i+j} ·) (rts al be i j)
    esym_rts_scale   e_k(rts (c al) (c be) m 0) = (c^m)^k e_k(rts al be m 0)
    esym_rts_scale1  k = 1 agrees with the trace: e_1 picks up c^m
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatSymE1

namespace LibTlatSymScale
open DetChain LibRing LibNewton LibTlatSymEsym LibTlatUpPowMix

section
variable {V : Type} (K : CRing V)

/-- **Scaling every entry of a list.** -/
theorem esym_map_scale (c : V) : ∀ (L : List V) (k : Nat),
    esym K (L.map (K.mul c)) k = K.mul (LibTlatUpPow.pw K c k) (esym K L k)
  | [], 0 => by show K.one = K.mul K.one K.one; lib_ring
  | [], k + 1 => by show K.zero = K.mul (LibTlatUpPow.pw K c (k + 1)) K.zero; lib_ring
  | _ :: _, 0 => by show K.one = K.mul K.one K.one; lib_ring
  | x :: L, k + 1 => by
    show K.add (esym K (L.map (K.mul c)) (k + 1)) (K.mul (K.mul c x) (esym K (L.map (K.mul c)) k))
      = K.mul (LibTlatUpPow.pw K c (k + 1)) (K.add (esym K L (k + 1)) (K.mul x (esym K L k)))
    rw [esym_map_scale c L (k + 1), esym_map_scale c L k]
    show K.add (K.mul (K.mul (LibTlatUpPow.pw K c k) c) (esym K L (k + 1)))
        (K.mul (K.mul c x) (K.mul (LibTlatUpPow.pw K c k) (esym K L k)))
      = K.mul (K.mul (LibTlatUpPow.pw K c k) c) (K.add (esym K L (k + 1)) (K.mul x (esym K L k)))
    lib_ring

/-- **Scaling the parameters scales every root by c^{i+j}.** -/
theorem rts_scale (al be c : V) : ∀ (i j : Nat),
    rts K (K.mul c al) (K.mul c be) i j
      = (rts K al be i j).map (K.mul (LibTlatUpPow.pw K c (i + j)))
  | 0, j => by
    show [LibTlatUpPow.pw K (K.mul c be) j]
      = [K.mul (LibTlatUpPow.pw K c (0 + j)) (LibTlatUpPow.pw K be j)]
    rw [show 0 + j = j from by lib_nat, pw_mul K c be j]
  | i + 1, j => by
    show K.mul (LibTlatUpPow.pw K (K.mul c al) (i + 1)) (LibTlatUpPow.pw K (K.mul c be) j)
        :: rts K (K.mul c al) (K.mul c be) i (j + 1)
      = K.mul (LibTlatUpPow.pw K c (i + 1 + j))
          (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j))
        :: (rts K al be i (j + 1)).map (K.mul (LibTlatUpPow.pw K c (i + 1 + j)))
    rw [rts_scale al be c i (j + 1), show i + (j + 1) = i + 1 + j from by lib_nat,
      pw_mul K c al (i + 1), pw_mul K c be j,
      show i + 1 + j = (i + 1) + j from rfl, pw_add K c (i + 1) j]
    show K.mul (K.mul (LibTlatUpPow.pw K c (i + 1)) (LibTlatUpPow.pw K al (i + 1)))
          (K.mul (LibTlatUpPow.pw K c j) (LibTlatUpPow.pw K be j)) :: _
      = K.mul (K.mul (LibTlatUpPow.pw K c (i + 1)) (LibTlatUpPow.pw K c j))
          (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) :: _
    rw [show K.mul (K.mul (LibTlatUpPow.pw K c (i + 1)) (LibTlatUpPow.pw K al (i + 1)))
          (K.mul (LibTlatUpPow.pw K c j) (LibTlatUpPow.pw K be j))
        = K.mul (K.mul (LibTlatUpPow.pw K c (i + 1)) (LibTlatUpPow.pw K c j))
          (K.mul (LibTlatUpPow.pw K al (i + 1)) (LibTlatUpPow.pw K be j)) from by lib_ring]

/-- **Every coefficient of the Sym^m factor under the twist.** -/
theorem esym_rts_scale (al be c : V) (m k : Nat) :
    esym K (rts K (K.mul c al) (K.mul c be) m 0) k
      = K.mul (LibTlatUpPow.pw K (LibTlatUpPow.pw K c m) k) (esym K (rts K al be m 0) k) := by
  rw [rts_scale K al be c m 0, esym_map_scale K (LibTlatUpPow.pw K c (m + 0)) (rts K al be m 0) k,
    show m + 0 = m from rfl]

/-- **The case k = 1: the trace picks up c^m.** -/
theorem esym_rts_scale1 (al be c : V) (m : Nat) :
    esym K (rts K (K.mul c al) (K.mul c be) m 0) 1
      = K.mul (LibTlatUpPow.pw K c m) (esym K (rts K al be m 0) 1) := by
  rw [esym_rts_scale K al be c m 1]
  show K.mul (K.mul K.one (LibTlatUpPow.pw K c m)) _ = _
  lib_ring
end

end LibTlatSymScale

#print axioms LibTlatSymScale.esym_map_scale
#print axioms LibTlatSymScale.rts_scale
#print axioms LibTlatSymScale.esym_rts_scale
#print axioms LibTlatSymScale.esym_rts_scale1
