/-
  ns/VarChainS.lean — T37 (goal G859c2-s3b, fourth piece): the variable-length window chain with the source term of
  ns/WindowAt.large_window_at, n_k·σ on a window of length n_k (σ = h·S): since n_k ≤ n, it is bounded by n·σ, and
  ns/VarChain.var_chain applies with s₀ = n·σ.
    castN_le       a ≤ b ⇒ a ≤ b in the ordered ring
    var_chain_s    ν^{n_k} d_{k+1} ≤ u^{n_k}(d_k + n_k σ) for all k  ⇒  d_K ≤ c^K d_0 + c n σ Σ_{j<K} c^j
  Lean 4 core plus ns/VarChain.
-/
import ns.VarChain

namespace VarChainS
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge EnstGronwall BadCount PowOne VarChain

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K)

theorem castN_le_add (a : Nat) : ∀ k, Le K O.toCone (castN K a) (castN K (a + k))
  | 0 => le_refl' K O.toCone _
  | k + 1 => by
    refine le_trans' K O.toCone _ _ _ (castN_le_add a k) ⟨K.one, RatModel.nn_one' K O.toCone, ?_⟩
    show K.add (castN K (a + k)) K.one = K.add K.one (castN K (a + k))
    lib_ring

theorem castN_le (a b : Nat) (h : a ≤ b) : Le K O.toCone (castN K a) (castN K b) := by
  obtain ⟨k, hk⟩ := BadRun.le_split h
  rw [hk]; exact castN_le_add K O a k

theorem var_chain_s (ν iν u σ : R) (n : Nat) (nk : Nat → Nat) (d : Nat → R) (hνi : K.mul ν iν = K.one)
    (hiν : O.nn iν) (hu : O.nn u) (hc1 : Le K O.toCone K.one (K.mul u iν)) (hn : ∀ k, nk k ≤ n)
    (hd : ∀ k, O.nn (d k)) (hσ : O.nn σ)
    (hwin : ∀ k, Le K O.toCone (K.mul (pwr K ν (nk k)) (d (k + 1)))
      (K.mul (pwr K u (nk k)) (K.add (d k) (K.mul (castN K (nk k)) σ)))) :
    ∀ K' : Nat, Le K O.toCone (d K')
      (K.add (K.mul (pwr K (pwr K (K.mul u iν) n) K') (d 0))
        (K.mul (K.mul (pwr K (K.mul u iν) n) (K.mul (castN K n) σ)) (sumN K (pwr K (pwr K (K.mul u iν) n)) K'))) := by
  have hcast : O.nn (castN K n) := RatModel.nn_cast K O.toCone n
  refine var_chain K O ν iν u (K.mul (castN K n) σ) n nk d hνi hiν hc1 hn hd (O.nn_mul _ _ hcast hσ) (fun k => ?_)
  have hs : Le K O.toCone (K.add (d k) (K.mul (castN K (nk k)) σ)) (K.add (d k) (K.mul (castN K n) σ)) :=
    le_add' K O.toCone _ _ _ _ (le_refl' K O.toCone _)
      (mul_right_le K O _ _ σ (castN_le K O (nk k) n (hn k)) hσ)
  exact le_trans' K O.toCone _ _ _ (hwin k) (le_mul_nn K O.toCone _ _ _ (Dyadic.pwr_nn K O u hu (nk k)) hs)

end Ring

end VarChainS

#print axioms VarChainS.castN_le_add
#print axioms VarChainS.castN_le
#print axioms VarChainS.var_chain_s
