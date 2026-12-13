/-
  T330 piece 1278. found/Pnp1278 -- the segregator with the growing parameter (route (a)-2, step
  (viii), part (b1): when qOf r N >= 4, every graph on the vertices below N made of at most r
  noncrossing pages has a set J with at most N / qOf r N vertices and at most N / qOf r N
  predecessors of every vertex in G - J (seg_q), by Pnp1233.ppst_segN with the threshold bounded by
  Pnp1276.thr_tw and met by Pnp1277.qOf_th).

  K8, seg_q.
    * seg_q.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1277

namespace Found.Pnp1278

open Found.Pnp1277 (qOf th qOf_th)

theorem K8 (q r : Nat) (h : 4 <= q) : 8 <= 2 * q * (r + 1) := by
  have k : 2 * q <= 2 * q * (r + 1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le r)))
  exact Nat.le_trans (Nat.mul_le_mul_left 2 h) k

/-- The segregator with q = qOf r N. -/
theorem seg_q (r N : Nat) (hq : 4 <= qOf r N)
    (G : List (Nat -> Option Nat)) (hG : G.length <= r) (hP : forall pg, pg ∈ G -> Found.Pnp762.Page pg) :
      Exists fun J : Nat -> Bool => qOf r N * Found.Pnp1223.cntB J N <= N /\
        forall v, v < N -> Exists fun L : List Nat => qOf r N * L.length <= N /\
          forall u, Found.Pnp1223.Pre G J u v -> u ∈ L :=
  Found.Pnp1233.ppst_segN r (qOf r N) N
    (Nat.le_trans (Found.Pnp1276.thr_tw (qOf r N) r (K8 _ r hq))
      (qOf_th r N (Nat.le_trans (Nat.le_add_right 1 3) hq)))
    G hG hP

end Found.Pnp1278

#print axioms Found.Pnp1278.K8
#print axioms Found.Pnp1278.seg_q
