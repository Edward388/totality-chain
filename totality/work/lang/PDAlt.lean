/-
  lang/PDAlt — SC_MAP step S4d (base case H_n(Δ, ∂Δ), graded model): antisymmetric cochains form a subcomplex. If a
  cochain changes sign under every adjacent transposition, ψ(p c e r) = −ψ(p e c r), then so does its coboundary:
      cob n ψ (u a b v) + cob n ψ (u b a v) = 0          (n + 1 = |u| + 2 + |v|)                     (cob_alt)
  the faces through u and through v cancel in pairs by antisymmetry, and the four faces deleting a or b give
  (−1)^|u| (ψ(u b v) − ψ(u a v) + ψ(u a v) − ψ(u b v)) = 0. With lang/PDNorm (normalized cochains) this gives the
  alternating cochain complex, on which the top class of (Δ, ∂Δ) is the sign character of the vertex order.
    sum_u, sum_v, cob_alt
  Lean 4 core plus lang/PDNorm; proofs by hand (lib_ring), no axioms.
-/
import lang.PDNorm

namespace PDAlt

open DetChain LibRing LibSum SimpCob PDSwap PDSwapAlt PDNorm

section
variable {R : Type} (K : CRing R)

/-- **the faces through u cancel in pairs.** -/
theorem sum_u (u v : List Nat) (a b : Nat) (ψ : List Nat → R) (hψ : ∀ (p r : List Nat) (c e : Nat), ψ (p ++ c :: e :: r) = K.neg (ψ (p ++ e :: c :: r))) : K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (rng u.length)) (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng u.length)) = K.zero := by
  refine (sum_add (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng u.length)).symm.trans ?_
  refine (sum_ext_lt K _ (fun _ => K.zero) u.length (fun i hi => by
    show K.add (K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) = K.zero
    rw [del_app_lt u _ i hi, del_app_lt u _ i hi, hψ (del u i) v a b]
    lib_ring)).trans (sum_zero (toSemi K) _)

/-- **the faces through v cancel in pairs.** -/
theorem sum_v (u v : List Nat) (a b : Nat) (ψ : List Nat → R) (hψ : ∀ (p r : List Nat) (c e : Nat), ψ (p ++ c :: e :: r) = K.neg (ψ (p ++ e :: c :: r))) : K.add (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (rng v.length)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) (rng v.length)) = K.zero := by
  refine (sum_add (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) (rng v.length)).symm.trans ?_
  refine (sum_ext_lt K _ (fun _ => K.zero) v.length (fun i _ => by
    show K.add (K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) = K.zero
    rw [del_app u (a :: b :: v) (2 + i), del_app u (b :: a :: v) (2 + i), del_two, del_two, hψ u (del v i) a b]
    lib_ring)).trans (sum_zero (toSemi K) _)

/-- **the coboundary of an antisymmetric cochain is antisymmetric.** -/
theorem cob_alt (u v : List Nat) (a b n : Nat) (hn : n + 1 = u.length + (2 + v.length)) (ψ : List Nat → R) (hψ : ∀ (p r : List Nat) (c e : Nat), ψ (p ++ c :: e :: r) = K.neg (ψ (p ++ e :: c :: r))) :
    K.add (cob K n ψ (u ++ a :: b :: v)) (cob K n ψ (u ++ b :: a :: v)) = K.zero := by
  have c1 : cob K n ψ (u ++ a :: b :: v) = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K (u.length + 0)) (ψ (del (u ++ a :: b :: v) (u.length + 0)))) (K.add (K.mul (sg K (u.length + 1)) (ψ (del (u ++ a :: b :: v) (u.length + 1)))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (rng v.length))) := by
    show sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (rng (n + 1)) = _
    rw [hn, sum_rng_add, sum_rng_add]
    rfl
  have c2 : cob K n ψ (u ++ b :: a :: v) = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K (u.length + 0)) (ψ (del (u ++ b :: a :: v) (u.length + 0)))) (K.add (K.mul (sg K (u.length + 1)) (ψ (del (u ++ b :: a :: v) (u.length + 1)))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) (rng v.length))) := by
    show sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng (n + 1)) = _
    rw [hn, sum_rng_add, sum_rng_add]
    rfl
  rw [c1, c2, del_app u (a :: b :: v) 0, del_app u (a :: b :: v) 1, del_app u (b :: a :: v) 0, del_app u (b :: a :: v) 1]
  show K.add (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ b :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ a :: v))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (rng v.length)))) (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ a :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ b :: v))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) (rng v.length)))) = K.zero
  have e : K.add (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ b :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ a :: v))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (rng v.length)))) (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ a :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ b :: v))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) (rng v.length))))
      = K.add (K.add (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: v) i))) (rng u.length)) (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ b :: a :: v) i))) (rng u.length))) (K.add (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: b :: v) (u.length + (2 + i))))) (rng v.length)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ b :: a :: v) (u.length + (2 + i))))) (rng v.length)))) (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ b :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ a :: v))) K.zero)) (K.add (K.mul (sg K u.length) (ψ (u ++ a :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ b :: v))) K.zero))) := by lib_ring
  rw [e, sum_u K u v a b ψ hψ, sum_v K u v a b ψ hψ]
  lib_ring

end

end PDAlt

#print axioms PDAlt.sum_u
#print axioms PDAlt.sum_v
#print axioms PDAlt.cob_alt
