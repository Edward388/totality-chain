/-
  T330 piece 2615. found/Pnp2615 -- chain 3 plug-in of window 4's block-pair bound (AccSymAndLite, B3 form).
  After the collapse step B3 of chain 3 the top of a SYM o AND circuit reads (sum_u c_u [AND_u]) mod M1 (CSA of
  window 4). If such a circuit computes the block inner product fkM B with blocks of B >= M1 bits and every AND
  touches at most F blocks, then it has at least (k^2 - k) / F^2 ANDs (many_ands). With window 4's strong form
  (AccSymAndManyLite, m 2^j < 2^B for j < D) the count grows by the factor D: k (k D) <= k D + U F^2 (many_andsD).
    * gsum_le, many_ands, many_andsD.
  CIC dependence: none.
-/
import lib.acc.AccSymAndManyLite
namespace Found.Pnp2615
set_option autoImplicit false
open LibAccSymAndLite (gsum ind touchL CSA fkM dep_symandB_fk gsum_const)

theorem gsum_le (f g : Nat -> Nat) : forall N, (forall u, u < N -> f u ≤ g u) -> gsum f N ≤ gsum g N
  | 0, _ => Nat.le_refl 0
  | N + 1, h => Nat.add_le_add (gsum_le f g N (fun u hu => h u (Nat.lt_succ_of_lt hu))) (h N (Nat.lt_succ_self N))

/-- **A B3-form SYM o AND circuit for fkM B whose ANDs touch at most F blocks has k^2 <= k + U F^2.** -/
theorem many_ands (m B : Nat) (hpos : 0 < m) (hmB : m ≤ B) (n U k F : Nat) (P Q : Nat -> Nat -> Bool) (cf : Nat -> Nat)
    (T : Nat -> Bool) (hC : forall x, CSA m n U P Q cf T x = fkM B x k)
    (hF : forall u, u < U -> gsum (fun b => ind (touchL B n (P u) (Q u) b)) k ≤ F) :
    k * k ≤ k + U * (F * F) := by
  have h := dep_symandB_fk m B hpos hmB n U k P Q cf T hC
  refine Nat.le_trans h (Nat.add_le_add_left ?_ k)
  rw [<- gsum_const (F * F) U]
  exact gsum_le _ _ U (fun u hu => Nat.mul_le_mul (hF u hu) (hF u hu))

/-- **Strong form: with m 2^j < 2^B for every j < D, k (k D) <= k D + U F^2.** -/
theorem many_andsD (m B : Nat) (hpos : 0 < m) (n U k D F : Nat) (P Q : Nat -> Nat -> Bool) (cf : Nat -> Nat)
    (T : Nat -> Bool) (hC : forall x, CSA m n U P Q cf T x = fkM B x k)
    (hD : forall j, j < D -> m * Nat.pow 2 j < Nat.pow 2 B)
    (hF : forall u, u < U -> gsum (fun b => ind (touchL B n (P u) (Q u) b)) k ≤ F) :
    k * (k * D) ≤ k * D + U * (F * F) := by
  have h := LibAccSymAndManyLite.dep_symand_many m B hpos n U k D P Q cf T hC hD
  refine Nat.le_trans h (Nat.add_le_add_left ?_ (k * D))
  rw [<- gsum_const (F * F) U]
  exact gsum_le _ _ U (fun u hu => Nat.mul_le_mul (hF u hu) (hF u hu))

end Found.Pnp2615

#print axioms Found.Pnp2615.gsum_le
#print axioms Found.Pnp2615.many_ands
#print axioms Found.Pnp2615.many_andsD
