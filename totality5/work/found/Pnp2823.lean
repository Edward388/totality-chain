/-
  T330 piece 2823. found/Pnp2823 -- H67 path (i), piece K6f-23f2: the counter circuits meet the round hypotheses.
  The counter question of k points of length P has length qlenF P k = 2k + 2 + k(4P + 8) (qof_lenF), whatever the
  table: each point and its bit cost 4P + 8 bits in the chain. This length grows with k (qlenF_mono). So with the
  bound QB = qlenF (n+1) t0 + 1, every question asked in the t0 rounds has length below QB, and the counter circuits
  of cf_fun (Pnp2814), with their output wires moved inside by fixO (Pnp2822), satisfy both round hypotheses: the
  counter spec hC (cf_hC) and the output-wire bound ho (cf_ho).
    * pchain_lenP, qlenF, qof_lenF, qlenF_mono, lspec_fixO, cf_hC, cf_ho.
  CIC dependence: none.
-/
import found.Pnp2822
namespace Found.Pnp2823
set_option autoImplicit false
open Found.Pnp679 (Circ)

theorem idP (P r : Nat) : P + P + 2 + 1 + (P + P + 2 + 1) + 2 + r = r + (4 * P + 8) := by lib_nat

theorem pchain_lenP (f : List Bool -> Bool) (P : Nat) : forall ys : List (List Bool), (forall z, List.Mem z ys -> z.length = P) ->
    (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ys)).length = ys.length * (4 * P + 8)
  | [], _ => (Nat.zero_mul _).symm
  | y :: ys, h => by
    show (Found.Pnp4.enc (Found.Pnp4.enc y [f y]) (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f ys))).length = (ys.length + 1) * (4 * P + 8)
    rw [Found.Owf140.enc_len, Found.Owf140.enc_len, h y (.head _), pchain_lenP f P ys (fun z hz => h z (.tail _ hz))]
    show P + P + 2 + 1 + (P + P + 2 + 1) + 2 + ys.length * (4 * P + 8) = (ys.length + 1) * (4 * P + 8)
    rw [Nat.succ_mul ys.length (4 * P + 8)]
    exact idP P _

/-- The question length for k points of length P. -/
def qlenF (P k : Nat) : Nat := 2 * k + 2 + k * (4 * P + 8)

theorem two_mul' (k : Nat) : k + k = 2 * k := by lib_nat

/-- **The question length depends only on the number of points.** -/
theorem qof_lenF (f : List Bool -> Bool) (P : Nat) (ps : List (List Bool)) (y : List Bool)
    (hp : forall z, List.Mem z ps -> z.length = P) (hy : y.length = P) :
    (Found.Pnp2679.Qof f (ps, y)).length = qlenF P (ps.length + 1) := by
  have hall : forall z, List.Mem z (ps ++ [y]) -> z.length = P := fun z hz => by
    cases Found.Pnp2643.mem_app_inv z ps [y] hz with
    | inl h => exact hp z h
    | inr h => cases h with
      | head => exact hy
      | tail _ h2 => exact nomatch h2
  have hl : (ps ++ [y]).length = ps.length + 1 := Found.Pnp650.len_app ps [y]
  show (Found.Pnp4.enc (Found.Pnp23.tr (Found.Pnp2673.pairsOf f (ps ++ [y])).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (ps ++ [y])))).length = _
  rw [Found.Owf140.enc_len, Found.Owf147.tr_len, pchain_lenP f P (ps ++ [y]) hall]
  show (List.map _ (ps ++ [y])).length + (List.map _ (ps ++ [y])).length + 2 + _ = _
  rw [Found.Pnp2665.len_map', hl, two_mul']
  rfl

theorem qlenF_mono (P a b : Nat) (h : a <= b) : qlenF P a <= qlenF P b :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h) 2) (Nat.mul_le_mul_right _ h)

theorem lspec_fixO (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (m : Nat)
    (q : Prod (List (List Bool)) (List Bool)) (h : Found.Pnp2727.LSpec n L l f Cf m q) :
    Found.Pnp2727.LSpec n L l f (fun m qd => Found.Pnp2822.fixO (Cf m qd)) m q := fun s t hs ht => by
  show (Found.Pnp679.rdW (Found.Pnp679.evalC _ (Found.Pnp2822.fixO (Cf m _)).1) (Found.Pnp2822.fixO (Cf m _)).2 = true <-> _)
  rw [Found.Pnp2822.fixO_val]
  exact h s t hs ht

/-- **The counter hypothesis of the rounds.** -/
theorem cf_hC (e : Found.Pnp3.PE) (n L l M t0 : Nat) (Cf : Nat -> Nat -> Prod Circ Nat)
    (hCf : forall m, m < M -> forall qd, qd < qlenF (n + 1) t0 + 1 -> Found.Pnp2814.CSp e n L l m qd (Cf m qd))
    (f : List Bool -> Bool) : forall (ps : List (List Bool)), ps.length < t0 -> (forall z, List.Mem z ps -> z.length = n + 1) ->
      forall (y : List Bool), y.length = n + 1 -> forall m, m < M ->
      Found.Pnp2727.LSpec n L l f (fun m qd => Found.Pnp2822.fixO (Cf m qd)) m (ps, y) :=
  fun ps hps hp y hy m hm =>
    lspec_fixO n L l f Cf m (ps, y) (Found.Pnp2814.cf_lspec e n L l M (qlenF (n + 1) t0 + 1) Cf hCf f (ps, y)
      (by rw [qof_lenF f (n + 1) ps y hp hy]; exact Nat.lt_succ_of_le (qlenF_mono (n + 1) _ _ hps)) m hm)

/-- **The output-wire hypothesis of the rounds.** -/
theorem cf_ho (Cf : Nat -> Nat -> Prod Circ Nat) (m qd : Nat) :
    (Found.Pnp2822.fixO (Cf m qd)).2 < (Found.Pnp2822.fixO (Cf m qd)).1.length := Found.Pnp2822.fixO_lt _

end Found.Pnp2823

#print axioms Found.Pnp2823.idP
#print axioms Found.Pnp2823.pchain_lenP
#print axioms Found.Pnp2823.two_mul'
#print axioms Found.Pnp2823.qof_lenF
#print axioms Found.Pnp2823.qlenF_mono
#print axioms Found.Pnp2823.lspec_fixO
#print axioms Found.Pnp2823.cf_hC
#print axioms Found.Pnp2823.cf_ho
