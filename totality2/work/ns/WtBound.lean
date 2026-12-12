/-
  ns/WtBound.lean — T37 (goal G859c2-s3k, piece d4c1): the mode facts behind the Agmon cut, over an ordered ring.
  For an integer mode k with 1 ≤ |k|_∞ and w = |k|² (as ring elements):
    one_le_wt   1 ≤ w
    wt_le3      w ≤ 3·|k|_∞²
    z_le_a      Σ w|u|² ≤ Σ w²|u|²                          (Z ≤ A)
    a_le_z      Σ w²|u|² ≤ 3(M+1)²·Σ w|u|²   if |k_p|_∞ ≤ M + 1 on the list
  so the dyadic cut of ns/AgmonRadius exists between Kc = 0 and the truncation radius.
  Lean 4 core plus ns/NormCompare, ns/VarChainS (castN_le), ns/NS3DScheme (castN_nn), ns/AgmonChoice (sq_mono).
-/
import ns.NormCompare
import ns.VarChainS
import ns.NS3DScheme
import ns.AgmonChoice

namespace WtBound
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge AsumCubic FourierGalerkin ModeCount CubeCount NormCompare
  ForceBound

section Ring
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}

theorem one_le_wt (k : Mode) (h1 : 1 ≤ nrm k) : Le K O.toCone K.one (dot3 K (kvec K k) (kvec K k)) := by
  have c1 := VarChainS.castN_le K O 1 (nrm k) h1
  have hc := NS3DScheme.castN_nn K O (nrm k)
  have q := AgmonChoice.sq_mono K O _ _ (NS3DScheme.castN_nn K O 1) hc c1
  refine le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ ?_) (le_trans' K O.toCone _ _ _ q (nrm_le_dot K O.toCone k))
  show K.one = K.mul (K.add K.one K.zero) (K.add K.one K.zero)
  lib_ring

theorem comp_le (x : Int) (n : Nat) (h : x.natAbs ≤ n) :
    Le K O.toCone (K.mul (castZ K x) (castZ K x)) (K.mul (castN K n) (castN K n)) := by
  rw [sq_castZ K]
  exact AgmonChoice.sq_mono K O _ _ (NS3DScheme.castN_nn K O _) (NS3DScheme.castN_nn K O n) (VarChainS.castN_le K O _ _ h)

theorem wt_le3 (k : Mode) :
    Le K O.toCone (dot3 K (kvec K k) (kvec K k))
      (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (nrm k)) (castN K (nrm k)))) := by
  have a := comp_le K O k.1 (nrm k) (le_mx_left _ _)
  have b := comp_le K O k.2.1 (nrm k) (Nat.le_trans (le_mx_left _ _) (le_mx_right _ _))
  have c := comp_le K O k.2.2 (nrm k) (Nat.le_trans (le_mx_right _ _) (le_mx_right _ _))
  have s := le_add' K O.toCone _ _ _ _ (le_add' K O.toCone _ _ _ _ a b) c
  exact le_trans' K O.toCone _ _ _ s (le_of_eq3 K O _ _ (by lib_ring))

theorem lsum_le_mem (f g : I → R) : ∀ l : List I, (∀ i, i ∈ l → Le K O.toCone (f i) (g i)) →
    Le K O.toCone (lsum K f l) (lsum K g l)
  | [], _ => le_refl' K O.toCone _
  | x :: l, h => le_add' K O.toCone _ _ _ _ (h x (List.Mem.head l))
      (lsum_le_mem f g l (fun i hi => h i (List.Mem.tail x hi)))

/-- **Z ≤ A.** -/
theorem z_le_a (l : List I) (kz : I → Mode) (h1 : ∀ p, 1 ≤ nrm (kz p)) (u : I → V3 R) :
    Le K O.toCone (lsum K (fun p => K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (u p) (u p))) l)
      (lsum K (fun p => K.mul (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (kvec K (kz p)) (kvec K (kz p))))
        (dot3 K (u p) (u p))) l) := by
  refine lsum_le K O.toCone _ _ (fun p => ?_) l
  obtain ⟨e, he, hE⟩ := one_le_wt K O (kz p) (h1 p)
  refine ⟨K.mul (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) e) (dot3 K (u p) (u p)),
    O.nn_mul _ _ (O.nn_mul _ _ (dot3_nn K O.toCone _) he) (dot3_nn K O.toCone _), ?_⟩
  rw [← hE]
  lib_ring

/-- **A ≤ 3(M+1)²·Z.** -/
theorem a_le_z (l : List I) (kz : I → Mode) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1) (u : I → V3 R) :
    Le K O.toCone
      (lsum K (fun p => K.mul (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (kvec K (kz p)) (kvec K (kz p))))
        (dot3 K (u p) (u p))) l)
      (K.mul (K.mul (K.add (K.add K.one K.one) K.one) (K.mul (castN K (M + 1)) (castN K (M + 1))))
        (lsum K (fun p => K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (u p) (u p))) l)) := by
  rw [← lsum_mul_left]
  refine lsum_le_mem K O _ _ l (fun p hp => ?_)
  have hn := NS3DScheme.castN_nn K O (nrm (kz p))
  have q := AgmonChoice.sq_mono K O _ _ hn (NS3DScheme.castN_nn K O (M + 1)) (VarChainS.castN_le K O _ _ (hM p hp))
  have h3 : O.nn (K.add (K.add K.one K.one) K.one) :=
    O.nn_add _ _ (O.nn_add _ _ (RatModel.nn_one' K O.toCone) (RatModel.nn_one' K O.toCone)) (RatModel.nn_one' K O.toCone)
  have w3 := le_trans' K O.toCone _ _ _ (wt_le3 K O (kz p)) (le_mul_nn K O.toCone _ _ _ h3 q)
  have m := le_mul_nn K O.toCone (K.mul (dot3 K (kvec K (kz p)) (kvec K (kz p))) (dot3 K (u p) (u p))) _ _
    (O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) w3
  exact le_trans' K O.toCone _ _ _ (le_of_eq3 K O _ _ (by lib_ring)) (le_trans' K O.toCone _ _ _ m (le_of_eq3 K O _ _ (by lib_ring)))

end Ring

end WtBound

#print axioms WtBound.one_le_wt
#print axioms WtBound.comp_le
#print axioms WtBound.wt_le3
#print axioms WtBound.lsum_le_mem
#print axioms WtBound.z_le_a
#print axioms WtBound.a_le_z
