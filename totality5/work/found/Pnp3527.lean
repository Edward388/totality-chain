/-
  T330 piece 3527. found/Pnp3527 -- chain 3, step c5d-13p: the head-layer condition from a condition on every layer.
  tlN j L drops j layers: its elements are elements of L (mem_tlN) and, for j <= |L|, |tlN j L| + j = |L| (len_tlN).
  So for j < |L| the head layer hdL (tlN j L) is an element of L (hd_mem), and a bound on every layer of the list,
  forall x in L, x.2.1 + 1 <= P, gives the hypothesis hK of vb_msOfP (Pnp3525) (hK_of).
    * mem_tlN, len_tlN, hd_mem, hK_of.
  CIC dependence: none.
-/
import found.Pnp3516
namespace Found.Pnp3527
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3306 (glTy)
open Found.Pnp3514 (tlN)
open Found.Pnp3516 (hdL)

theorem mem_tlN {a : Type} (L : List a) : forall (j : Nat) (x : a), List.Mem x (tlN j L) -> List.Mem x L
  | 0, _, h => h
  | j + 1, x, h => by
    show List.Mem x L
    have e : tlN (j + 1) L = lcase [] (fun _ t => t) (tlN j L) := rfl
    revert h
    rw [e]
    cases hc : tlN j L with
    | nil => intro h; cases h
    | cons b t =>
      intro h
      exact mem_tlN L j x (by rw [hc]; exact List.Mem.tail b h)

theorem len_tlN {a : Type} (L : List a) : forall (j : Nat), j <= L.length -> (tlN j L).length + j = L.length
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := len_tlN L j (Nat.le_of_succ_le hj)
    have e : tlN (j + 1) L = lcase [] (fun _ t => t) (tlN j L) := rfl
    rw [e]
    revert ih
    cases tlN j L with
    | nil =>
      intro ih
      have h0 : j = L.length := (Nat.zero_add j).symm.trans ih
      exact absurd (Nat.le_trans hj (Nat.le_of_eq h0.symm)) (Nat.not_succ_le_self j)
    | cons b t =>
      intro ih
      show t.length + (j + 1) = L.length
      exact (Nat.succ_add t.length j).symm.trans ih

theorem hd_mem (L : List (Ty.D glTy)) (j : Nat) (hj : j < L.length) : List.Mem (hdL (tlN j L)) L := by
  have hl := len_tlN L j (Nat.le_of_lt hj)
  have hm := mem_tlN L j
  cases hc : tlN j L with
  | nil =>
    rw [hc] at hl
    have h0 : j = L.length := (Nat.zero_add j).symm.trans hl
    exact absurd (Nat.lt_of_lt_of_le hj (Nat.le_of_eq h0.symm)) (Nat.lt_irrefl j)
  | cons b t =>
    rw [hc] at hm
    exact hm b (List.Mem.head t)

/-- **the head-layer condition from a condition on every layer.** -/
theorem hK_of (L : List (Ty.D glTy)) (P : Nat) (h : forall x, List.Mem x L -> Nat.succ x.2.1 <= P) :
    forall j, j < L.length -> Nat.succ (hdL (tlN j L)).2.1 <= P :=
  fun j hj => h _ (hd_mem L j hj)

end Found.Pnp3527

#print axioms Found.Pnp3527.mem_tlN
#print axioms Found.Pnp3527.len_tlN
#print axioms Found.Pnp3527.hd_mem
#print axioms Found.Pnp3527.hK_of
