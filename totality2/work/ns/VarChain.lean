/-
  ns/VarChain.lean — T37 (goal G859c2-s3b, third piece): the window chain for windows of variable lengths n_k ≤ n
  (window starts at good steps, ns/GoodStep): from ν^{n_k} d_{k+1} ≤ u^{n_k}(d_k + s₀) on every window,
      d_K ≤ c^K d_0 + c s₀ Σ_{j<K} c^j,   c = (u·ν⁻¹)^n   (u·ν⁻¹ ≥ 1),
  the same closed form as the fixed-length chain (ns/WindowShift.scale_chain), with the uniform factor of
  ns/PowOne.factor_le.
    mul_right_le   a ≤ b, x ≥ 0 ⇒ a·x ≤ b·x
    var_step       one window of length n_k ≤ n
    var_chain      the chain
  Lean 4 core plus ns/WindowShift, ns/PowOne.
-/
import ns.WindowShift
import ns.PowOne

namespace VarChain
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall BadCount PowOne WindowShift

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem mul_right_le (a b x : R) (h : Le K O.toCone a b) (hx : O.nn x) : Le K O.toCone (K.mul a x) (K.mul b x) := by
  have m := le_mul_nn K O.toCone x a b hx h
  refine le_trans' K O.toCone _ _ _ (le_of_eq'' K O.toCone _ _ ?_) (le_trans' K O.toCone _ _ _ m (le_of_eq'' K O.toCone _ _ ?_))
  · lib_ring
  · lib_ring

theorem var_step (ν iν u s0 x y : R) (n nk : Nat) (hνi : K.mul ν iν = K.one) (hiν : O.nn iν)
    (hc1 : Le K O.toCone K.one (K.mul u iν)) (hn : nk ≤ n) (hy : O.nn y) (hs0 : O.nn s0)
    (h : Le K O.toCone (K.mul (pwr K ν nk) x) (K.mul (pwr K u nk) (K.add y s0))) :
    Le K O.toCone x (K.add (K.mul (pwr K (K.mul u iν) n) y) (K.mul (pwr K (K.mul u iν) n) s0)) := by
  have s := scale_step K O ν iν (pwr K u nk) s0 x y nk hνi hiν h
  have f := factor_le K O u iν hc1 nk n hn
  exact le_trans' K O.toCone _ _ _ s
    (le_add' K O.toCone _ _ _ _ (mul_right_le K O _ _ y f hy) (mul_right_le K O _ _ s0 f hs0))

theorem var_chain (ν iν u s0 : R) (n : Nat) (nk : Nat → Nat) (d : Nat → R) (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν) (hc1 : Le K O.toCone K.one (K.mul u iν)) (hn : ∀ k, nk k ≤ n) (hd : ∀ k, O.nn (d k))
    (hs0 : O.nn s0)
    (hwin : ∀ k, Le K O.toCone (K.mul (pwr K ν (nk k)) (d (k + 1))) (K.mul (pwr K u (nk k)) (K.add (d k) s0))) :
    ∀ K' : Nat, Le K O.toCone (d K')
      (K.add (K.mul (pwr K (pwr K (K.mul u iν) n) K') (d 0))
        (K.mul (K.mul (pwr K (K.mul u iν) n) s0) (sumN K (pwr K (pwr K (K.mul u iν) n)) K'))) := by
  have hc : O.nn (pwr K (K.mul u iν) n) := by
    obtain ⟨e, he, ee⟩ := one_le_pwr K O (K.mul u iν) hc1 n
    rw [← ee]; exact O.nn_add _ _ (RatModel.nn_one' K O.toCone) he
  exact WindowChain.window_chain K O (pwr K (K.mul u iν) n) (K.mul (pwr K (K.mul u iν) n) s0) d hc
    (fun k => var_step K O ν iν u s0 (d (k + 1)) (d k) n (nk k) hνi hiν hc1 (hn k) (hd k) hs0 (hwin k))

end Ring

end VarChain

#print axioms VarChain.mul_right_le
#print axioms VarChain.var_step
#print axioms VarChain.var_chain
