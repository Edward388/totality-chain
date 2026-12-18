/-
  ym/VAlt8 — T45, W-pos e10 region IIa (w ≤ 2/5, no Boole): splitting an alternating sum after its first
  b terms,
      alt_shift   Alt_{b+n}(G) = Alt_b(G) + (−1)^b · Alt_n(G(b + ·)),
  and the even case b = 8 with the sign removed (alt_shift8). The region IIa tail bracket is then
  2·Alt_8(G) + bd plus the tail 2·Alt_n(G(8 + ·)), which is bounded by Σ_{j ≥ 8} 2|G_j|.
  Lean 4 core only, no axioms.
-/
import ym.BooleAlt
import ym.ThetaDup4

namespace VAlt8

open YMChain LinkIntegral SU2Char

variable {R : Type} (K : DetChain.CRing R)

theorem shiftS (G : Nat → R) (b : Nat) : ∀ n,
    QBinom.sumN K (fun i => K.mul (AltSplit.sgn K (b + i)) (G (b + i))) n
      = K.mul (AltSplit.sgn K b) (QBinom.sumN K (fun i => K.mul (AltSplit.sgn K i) (G (b + i))) n)
  | 0 => by
    show K.zero = K.mul (AltSplit.sgn K b) K.zero
    lib_ring
  | n + 1 => by
    show K.add (QBinom.sumN K (fun i => K.mul (AltSplit.sgn K (b + i)) (G (b + i))) n)
        (K.mul (AltSplit.sgn K (b + n)) (G (b + n)))
      = K.mul (AltSplit.sgn K b) (K.add (QBinom.sumN K (fun i => K.mul (AltSplit.sgn K i) (G (b + i))) n)
        (K.mul (AltSplit.sgn K n) (G (b + n))))
    rw [shiftS G b n, AltSplit.sgn_add K b n]
    lib_ring

/-- **split of an alternating sum** -/
theorem alt_shift (G : Nat → R) (b n : Nat) :
    BooleAlt.alt K G (b + n)
      = K.add (BooleAlt.alt K G b) (K.mul (AltSplit.sgn K b) (BooleAlt.alt K (fun k => G (b + k)) n)) := by
  unfold BooleAlt.alt
  rw [ThetaDup4.sumN_split K _ b n]
  exact congrArg (K.add _) (shiftS K G b n)

theorem sgn8 : AltSplit.sgn K 8 = K.one := by
  show AltSplit.sgn K (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = K.one
  rw [AltSplit.sgn_succ, AltSplit.sgn_succ, AltSplit.sgn_succ, AltSplit.sgn_succ,
    AltSplit.sgn_succ, AltSplit.sgn_succ, AltSplit.sgn_succ, AltSplit.sgn_succ]
  show K.neg (K.neg (K.neg (K.neg (K.neg (K.neg (K.neg (K.neg K.one))))))) = K.one
  lib_ring

/-- **the even split at 8** -/
theorem alt_shift8 (G : Nat → R) (n : Nat) :
    BooleAlt.alt K G (8 + n) = K.add (BooleAlt.alt K G 8) (BooleAlt.alt K (fun k => G (8 + k)) n) := by
  rw [alt_shift K G 8 n, sgn8 K]
  lib_ring

end VAlt8

#print axioms VAlt8.shiftS
#print axioms VAlt8.alt_shift
#print axioms VAlt8.sgn8
#print axioms VAlt8.alt_shift8
