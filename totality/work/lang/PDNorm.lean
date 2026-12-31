/-
  lang/PDNorm — SC_MAP step S4d (base case H_n(Δ, ∂Δ), graded model): normalized cochains form a subcomplex. If a cochain
  ψ vanishes on every word with two equal adjacent letters (a degenerate simplex), ψ(p a a r) = 0, then so does its
  coboundary:
      cob n ψ (u a a v) = 0          (n + 1 = |u| + 2 + |v|)                                          (cob_norm)
  the faces through u and v keep the repeat a a, and the two faces deleting one a give the same word u a v with
  opposite signs (−1)^|u| and (−1)^(|u|+1).
    del_two, faces_u, faces_v, cob_norm
  Lean 4 core plus lang/PDSwapAlt; proofs by hand (lib_ring), no axioms.
-/
import lang.PDSwapAlt

namespace PDNorm

open DetChain LibRing LibSum SimpCob PDSwap PDSwapAlt

theorem two_add : ∀ i : Nat, 2 + i = i + 1 + 1
  | 0 => rfl
  | i + 1 => congrArg (fun x => x + 1) (two_add i)

theorem del_two {α : Type} (a b : α) (l : List α) (i : Nat) : del (a :: b :: l) (2 + i) = a :: b :: del l i := by
  rw [two_add]
  rfl

section
variable {R : Type} (K : CRing R)

/-- **the faces of u a a v through u vanish.** -/
theorem faces_u (u v : List Nat) (a : Nat) (ψ : List Nat → R)
    (hψ : ∀ (p r : List Nat) (c : Nat), ψ (p ++ c :: c :: r) = K.zero) :
    sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: a :: v) i))) (rng u.length) = K.zero := by
  rw [sum_ext_lt K (fun i => K.mul (sg K i) (ψ (del (u ++ a :: a :: v) i))) (fun _ => K.zero) u.length (fun i hi => by
    show K.mul (sg K i) (ψ (del (u ++ a :: a :: v) i)) = K.zero
    rw [del_app_lt u _ i hi]
    have h0 : ψ (del u i ++ a :: a :: v) = K.zero := hψ (del u i) v a
    rw [h0]
    lib_ring)]
  exact sum_zero (toSemi K) _

/-- **the faces of u a a v through v vanish.** -/
theorem faces_v (u v : List Nat) (a : Nat) (ψ : List Nat → R)
    (hψ : ∀ (p r : List Nat) (c : Nat), ψ (p ++ c :: c :: r) = K.zero) :
    sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: a :: v) (u.length + (2 + i))))) (rng v.length) = K.zero := by
  rw [sum_ext_lt K (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: a :: v) (u.length + (2 + i))))) (fun _ => K.zero) v.length (fun i _ => by
    show K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: a :: v) (u.length + (2 + i)))) = K.zero
    rw [del_app u (a :: a :: v) (2 + i), del_two]
    have h0 : ψ (u ++ a :: a :: del v i) = K.zero := hψ u (del v i) a
    rw [h0]
    lib_ring)]
  exact sum_zero (toSemi K) _

/-- **the coboundary of a normalized cochain is normalized.** -/
theorem cob_norm (u v : List Nat) (a n : Nat) (hn : n + 1 = u.length + (2 + v.length)) (ψ : List Nat → R)
    (hψ : ∀ (p r : List Nat) (c : Nat), ψ (p ++ c :: c :: r) = K.zero) : cob K n ψ (u ++ a :: a :: v) = K.zero := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: a :: v) i))) (rng (n + 1)) = _
  rw [hn, sum_rng_add, sum_rng_add]
  show K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: a :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K (u.length + 0)) (ψ (del (u ++ a :: a :: v) (u.length + 0))))
      (K.add (K.mul (sg K (u.length + 1)) (ψ (del (u ++ a :: a :: v) (u.length + 1)))) K.zero)) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (2 + i))) (ψ (del (u ++ a :: a :: v) (u.length + (2 + i))))) (rng v.length))) = _
  rw [faces_u K u v a ψ hψ, faces_v K u v a ψ hψ, del_app u (a :: a :: v) 0, del_app u (a :: a :: v) 1]
  show K.add K.zero (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ a :: v))) (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ a :: v))) K.zero)) K.zero) = K.zero
  lib_ring

end

end PDNorm

#print axioms PDNorm.two_add
#print axioms PDNorm.del_two
#print axioms PDNorm.faces_u
#print axioms PDNorm.faces_v
#print axioms PDNorm.cob_norm
