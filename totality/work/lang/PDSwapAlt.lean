/-
  lang/PDSwapAlt — SC_MAP step S4d (base case H_n(Δ, ∂Δ), graded model): the transposition relation of lang/PDSwap
  on cochains that vanish on words with a repeated letter. If ψ(p a q a r) = 0 for all p, q, r, then every face of
  w = u a b a v through u or through v, and the word u a a v, repeat the letter a, so
      ψ(u a b v) + ψ(u b a v) = (−1)^|u| cob n ψ (u a b a v)                                          (swap_alt)
  i.e. modulo coboundaries the value at a word changes sign under an adjacent transposition: the top class of
  (Δ, ∂Δ) is alternating in the order of the vertices.
    del_app_lt, three_add, del_three, faces_u, faces_v, swap_alt
  Lean 4 core plus lang/PDSwap; proofs by hand (lib_ring), no axioms.
-/
import lang.PDSwap

namespace PDSwapAlt

open DetChain LibRing LibSum SimpCob PDSwap

/-- deleting a letter inside the prefix u. -/
theorem del_app_lt {α : Type} : ∀ (u x : List α) (i : Nat), i < u.length → del (u ++ x) i = del u i ++ x
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | y :: u, x, i + 1, h => by
    show y :: del (u ++ x) i = y :: (del u i ++ x)
    rw [del_app_lt u x i (Nat.le_of_succ_le_succ h)]

theorem three_add : ∀ i : Nat, 3 + i = i + 1 + 1 + 1
  | 0 => rfl
  | i + 1 => congrArg (fun x => x + 1) (three_add i)

theorem del_three {α : Type} (a b c : α) (l : List α) (i : Nat) : del (a :: b :: c :: l) (3 + i) = a :: b :: c :: del l i := by
  rw [three_add]
  rfl

section
variable {R : Type} (K : CRing R)

/-- **the faces through u vanish.** -/
theorem faces_u (u v : List Nat) (a b : Nat) (ψ : List Nat → R)
    (hψ : ∀ p q r : List Nat, ψ (p ++ a :: (q ++ a :: r)) = K.zero) : sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length) = K.zero := by
  rw [sum_ext_lt K (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (fun _ => K.zero) u.length (fun i hi => by
    show K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i)) = K.zero
    rw [del_app_lt u _ i hi]
    have h0 : ψ (del u i ++ a :: b :: a :: v) = K.zero := hψ (del u i) [b] v
    rw [h0]
    lib_ring)]
  exact sum_zero (toSemi K) _

/-- **the faces through v vanish.** -/
theorem faces_v (u v : List Nat) (a b : Nat) (ψ : List Nat → R)
    (hψ : ∀ p q r : List Nat, ψ (p ++ a :: (q ++ a :: r)) = K.zero) : sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length) = K.zero := by
  rw [sum_ext_lt K (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (fun _ => K.zero) v.length (fun i _ => by
    show K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i)))) = K.zero
    rw [del_app u (a :: b :: a :: v) (3 + i), del_three]
    have h0 : ψ (u ++ a :: b :: a :: del v i) = K.zero := hψ u [b] (del v i)
    rw [h0]
    lib_ring)]
  exact sum_zero (toSemi K) _

/-- **ψ(u a b v) + ψ(u b a v) = (−1)^|u| cob n ψ (u a b a v) when ψ vanishes on words repeating a.** -/
theorem swap_alt (u v : List Nat) (a b n : Nat) (hn : n + 1 = u.length + (3 + v.length)) (ψ : List Nat → R)
    (hψ : ∀ p q r : List Nat, ψ (p ++ a :: (q ++ a :: r)) = K.zero) :
    K.add (ψ (u ++ a :: b :: v)) (ψ (u ++ b :: a :: v)) = K.mul (sg K u.length) (cob K n ψ (u ++ a :: b :: a :: v)) := by
  rw [swap K u v a b n hn ψ, faces_u K u v a b ψ hψ, faces_v K u v a b ψ hψ]
  have h0 : (ψ (u ++ a :: a :: v)) = K.zero := hψ u [] v
  rw [h0]
  lib_ring

end

end PDSwapAlt

#print axioms PDSwapAlt.del_app_lt
#print axioms PDSwapAlt.three_add
#print axioms PDSwapAlt.del_three
#print axioms PDSwapAlt.faces_u
#print axioms PDSwapAlt.faces_v
#print axioms PDSwapAlt.swap_alt
