/-
  lib/PermProd.lean — T46 shared library, cycle 329 (G10-4): reindexing products along a permutation.

    prodI_rng      prodI A l k = Π_{i<|l|} A (k+i) l_i
    prodT A l      Π_i A l_i i  (= prodA Aᵀ l)
    prod_perm_inv  l a permutation ⇒ Π_i A l_i i = Π_j A j (l⁻¹)_j        (= prodA A l⁻¹)
  Lean 4 core only, no axioms.
-/
import lib.PermSign

namespace LibPermProd
open DetChain LibRing LibSum LibSemi LibDetExpand LibPermInv LibProdPerm LibGaussTwo2 LibPoly

variable {R : Type} (K : CRing R)

theorem prodI_rng (A : Nat → Nat → R) : ∀ (l : List Nat) (k : Nat),
    prodI K A l k = prodL (toSemi K) (fun i => A (k + i) (nth l i)) (rng l.length)
  | [], _ => rfl
  | a :: l, k => by
    show K.mul (A k a) (prodI K A l (k + 1)) = prodL (toSemi K) _ (rng (l.length + 1))
    rw [show l.length + 1 = 1 + l.length by lib_nat, rng_add, prod_app, prodI_rng A l (k + 1), prod_map]
    show _ = K.mul (K.mul (A (k + 0) a) K.one) _
    rw [show k + 0 = k from rfl]
    have : prodL (toSemi K) (fun i => A (k + 1 + i) (nth l i)) (rng l.length)
        = prodL (toSemi K) (fun x => A (k + (1 + x)) (nth (a :: l) (1 + x))) (rng l.length) :=
      prod_ext K _ _ _ (fun i _ => by
        rw [show k + (1 + i) = k + 1 + i by lib_nat, show 1 + i = i + 1 by lib_nat]; rfl)
    rw [this]; lib_ring

theorem prodA_rng (A : Nat → Nat → R) (l : List Nat) :
    prodA K A l = prodL (toSemi K) (fun i => A i (nth l i)) (rng l.length) := by
  unfold prodA; rw [prodI_rng]
  exact prod_ext K _ _ _ (fun i _ => by rw [show 0 + i = i by lib_nat])

def prodT (A : Nat → Nat → R) (l : List Nat) : R := prodL (toSemi K) (fun i => A (nth l i) i) (rng l.length)

/-- **Π_i A l_i i = Π_j A j (l⁻¹)_j** (permutation). -/
theorem prod_perm_inv (A : Nat → Nat → R) {n : Nat} {l : List Nat} (hp : IsPerm n l) :
    prodT K A l = prodA K A (invL l n) := by
  unfold prodT
  rw [prodA_rng, len_invL, hp.1]
  have hq := invL_perm hp
  -- Π_{i ∈ rng n} f i = Π_{i ∈ invL l n} f i
  rw [prod_dist_eq (toSemi K) (fun i => A (nth l i) i) (rng n) (invL l n) (LibGaussTwo.dist_rng n) hq.2.2
    (fun x hx => by
      have hx' := LibBinom.mem_rng hx
      have := nth_invL_nth hp hx'
      rw [← this]; exact LibDetPermList.nth_mem _ _ (by rw [len_invL]; exact nth_lt hp hx'))
    (fun x hx => LibFFInst.mem_rng_of n x (hq.2.1 x hx))]
  unfold invL
  rw [prod_map]
  apply prod_ext; intro j hj
  have hj' := LibBinom.mem_rng hj
  rw [nth_idx (perm_full n l hp.1 hp.2.1 hp.2.2 j hj'), nth_map_rng _ n j hj']

end LibPermProd

#print axioms LibPermProd.prodA_rng
#print axioms LibPermProd.prod_perm_inv

#print axioms LibPermProd.prodI_rng
