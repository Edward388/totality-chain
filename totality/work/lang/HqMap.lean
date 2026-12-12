/-
  lang/HqMap — transporting a homogenised integrality relation along a ring map (LGL P2d-0, T4, Tr23f-3g, K7c,
  MG9c-2). For a ring map φ : K → L (found/Mot55.RHom):
      φ(z^k-power) = φ(z)^k                                                                      (pw_map)
      φ(hq z l k cs acc) = hq φ(z) φ(l) k φ(cs) φ(acc)                                            (hq_map)
  and if d^n H(z/d) = H₀·Q in K (the relation hq z d 0 (c0 :: cs) 1 = H₀ Q, e.g. in ℤ[w] for a conjugate
  z/d of a root w of a monic H₀), φ(d) = u ℓ^k and φ(H₀) = ℓ^(kn + r) E (H₀ vanishes modulo ℓ^N at the image of w),
  then in L
      hq φ(z) (u ℓ^k) 0 φ(c0 :: cs) 1 = (ℓ^k)^n (ℓ^r E φ(Q))                                     (rel_transfer)
  which is the hypothesis of lang/DenomIC.denom_ic.
    pw_map, hq_map, rel_transfer
  Lean 4 core plus lang/HomVal, lang/KronMap, found/Mot55; proofs by hand (lib_ring), no axioms.
-/
import lang.HomVal
import found.Mot55
import lang.KronMap

namespace HqMap

open DetChain LibRing HomVal
open Found.Mot55 (RHom)

section
variable {S T : Type} (K : CRing S) (L : CRing T) (φ : RHom K L)

theorem pw_map (x : S) : ∀ n, φ.f (pw K x n) = pw L (φ.f x) n
  | 0 => φ.one
  | n + 1 => by
    show φ.f (K.mul (pw K x n) x) = L.mul (pw L (φ.f x) n) (φ.f x)
    rw [φ.mul, pw_map x n]

/-- **ring maps commute with the homogenised Horner scheme.** -/
theorem hq_map (z l : S) : ∀ (cs : List S) (k : Nat) (acc : S),
    φ.f (hq K z l k cs acc) = hq L (φ.f z) (φ.f l) k (cs.map φ.f) (φ.f acc)
  | [], _, _ => rfl
  | c :: cs, k, acc => by
    show φ.f (hq K z l (k + 1) cs (K.add (K.mul acc z) (K.mul c (pw K l (k + 1)))))
      = hq L (φ.f z) (φ.f l) (k + 1) (cs.map φ.f) (L.add (L.mul (φ.f acc) (φ.f z)) (L.mul (φ.f c) (pw L (φ.f l) (k + 1))))
    rw [hq_map z l cs (k + 1), φ.add, φ.mul, φ.mul, pw_map]

/-- **the transported relation has the form required by lang/DenomIC.** -/
theorem rel_transfer (z d H0 Q c0 : S) (cs : List S) (u l E : T) (k r : Nat)
    (hrel : hq K z d 0 (c0 :: cs) K.one = K.mul H0 Q)
    (hd : φ.f d = L.mul u (pw L l k)) (hH : φ.f H0 = L.mul (pw L l (k * (cs.length + 1) + r)) E) :
    hq L (φ.f z) (L.mul u (pw L l k)) 0 (φ.f c0 :: cs.map φ.f) L.one
      = L.mul (pw L (pw L l k) ((cs.map φ.f).length + 1)) (L.mul (pw L l r) (L.mul E (φ.f Q))) := by
  have e := congrArg φ.f hrel
  rw [hq_map, φ.mul, hH, hd, φ.one, pw_add', ← pw_pw] at e
  rw [KronMap.len_map]
  refine e.trans ?_
  lib_ring

end

end HqMap

#print axioms HqMap.pw_map
#print axioms HqMap.hq_map
#print axioms HqMap.rel_transfer
