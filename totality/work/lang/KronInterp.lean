/-
  lang/KronInterp — Newton interpolation over a field with a zero test (Kronecker's factorisation, step K2): for
  distinct nodes x_0, …, x_d and values v_0, …, v_d there is a polynomial P of length ≤ d + 1 with P(x_i) = v_i:
      P = v_0 + (x − x_0) Q,   Q interpolating (v_i − v_0)/(x_i − x_0) at x_1, …, x_d.
  Used with RatFieldT.ratFT: a monic integer factor of f is the interpolant of its values (unique by lib/Poly
  allZ_of_roots), so the candidates are the interpolants of the divisor tuples.
    len_addP_le        addP stays within a length bound
    dd x0 v0 xs vs     the divided differences (v_i − v_0)/(x_i − x_0)
    interp xs vs       the interpolant
    len_interp         its length is at most the number of nodes
    mem_dd             (x, v) a node-value pair ⇒ (x, (v − v_0)/(x − x_0)) is one for the next stage
    interp_ev          P(x_i) = v_i
  Lean 4 core plus lib/Poly and lang/ResEuclid (FieldT); proofs by hand (lib_ring), no axioms.
-/
import lib.Poly
import lib.RingTac
import lang.ResEuclid
import lang.KronZero

namespace KronInterp

open DetChain (CRing)
open LibPoly (ev addP mulC ev_addP ev_mulC)
open ResEuclid (FieldT)
open KronZero (DistL sub_nz)

variable {R : Type} (K : CRing R) (F : FieldT K)

theorem len_addP_le : ∀ (n : Nat) (a b : List R), a.length ≤ n → b.length ≤ n → (addP K a b).length ≤ n
  | _, [], _, _, hb => hb
  | _, _ :: _, [], ha, _ => ha
  | 0, _ :: _, _ :: _, ha, _ => nomatch ha
  | n + 1, _ :: a, _ :: b, ha, hb =>
    Nat.succ_le_succ (len_addP_le n a b (Nat.le_of_succ_le_succ ha) (Nat.le_of_succ_le_succ hb))

theorem len_mulC (c : R) : ∀ p : List R, (mulC K c p).length = p.length
  | [] => rfl
  | _ :: p => congrArg Nat.succ (len_mulC c p)

/-- the divided differences (v_i − v_0)/(x_i − x_0). -/
def dd (x0 v0 : R) : List R → List R → List R
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, v :: vs => K.mul (K.add v (K.neg v0)) (F.inv (K.add x (K.neg x0))) :: dd x0 v0 xs vs

/-- the Newton interpolant. -/
def interp : List R → List R → List R
  | [], _ => []
  | _ :: _, [] => []
  | x0 :: xs, v0 :: vs =>
    addP K [v0] (addP K (K.zero :: interp xs (dd K F x0 v0 xs vs)) (mulC K (K.neg x0) (interp xs (dd K F x0 v0 xs vs))))

theorem len_interp : ∀ xs vs : List R, (interp K F xs vs).length ≤ xs.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | x0 :: xs, v0 :: vs => by
    have h := len_interp xs (dd K F x0 v0 xs vs)
    refine len_addP_le K (xs.length + 1) _ _ (Nat.succ_le_succ (Nat.zero_le _)) ?_
    refine len_addP_le K (xs.length + 1) _ _ (Nat.succ_le_succ h) ?_
    rw [len_mulC]
    exact Nat.le_trans h (Nat.le_succ _)

theorem mem_dd (x0 v0 : R) : ∀ (xs vs : List R) (x v : R), List.Mem (x, v) (xs.zip vs) →
    List.Mem x xs ∧ List.Mem (x, K.mul (K.add v (K.neg v0)) (F.inv (K.add x (K.neg x0)))) (xs.zip (dd K F x0 v0 xs vs))
  | [], _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | y :: xs, w :: vs, x, v, h => by
    have h' : List.Mem (x, v) ((y, w) :: xs.zip vs) := h
    cases h' with
    | head => exact ⟨List.Mem.head _, List.Mem.head _⟩
    | tail _ ht =>
      have r := mem_dd x0 v0 xs vs x v ht
      exact ⟨List.Mem.tail _ r.1, List.Mem.tail _ r.2⟩

theorem inv_ne (x x0 : R) (hne : x = x0 → False) : K.mul (F.inv (K.add x (K.neg x0))) (K.add x (K.neg x0)) = K.one :=
  match hz : F.Z.isZ (K.add x (K.neg x0)) with
  | false => F.inv_mul _ hz
  | true => False.elim (sub_nz K x x0 hne (F.Z.sound _ hz))

/-- **the interpolant takes the prescribed values**. -/
theorem interp_ev : ∀ (xs vs : List R), DistL xs → ∀ x v, List.Mem (x, v) (xs.zip vs) → ev K (interp K F xs vs) x = v
  | [], _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, h => nomatch h
  | x0 :: xs, v0 :: vs, hd, x, v, h => by
    show ev K (addP K [v0] (addP K (K.zero :: interp K F xs (dd K F x0 v0 xs vs))
      (mulC K (K.neg x0) (interp K F xs (dd K F x0 v0 xs vs))))) x = v
    rw [ev_addP, ev_addP, ev_mulC]
    show K.add (K.add v0 (K.mul x K.zero)) (K.add (K.add K.zero (K.mul x (ev K (interp K F xs (dd K F x0 v0 xs vs)) x)))
      (K.mul (K.neg x0) (ev K (interp K F xs (dd K F x0 v0 xs vs)) x))) = v
    have h' : List.Mem (x, v) ((x0, v0) :: xs.zip vs) := h
    cases h' with
    | head =>
      calc K.add (K.add v0 (K.mul x0 K.zero)) (K.add (K.add K.zero (K.mul x0 (ev K (interp K F xs (dd K F x0 v0 xs vs)) x0)))
            (K.mul (K.neg x0) (ev K (interp K F xs (dd K F x0 v0 xs vs)) x0))) = v0 := by lib_ring
    | tail _ ht =>
      have r := mem_dd K F x0 v0 xs vs x v ht
      have e := interp_ev xs (dd K F x0 v0 xs vs) hd.2 x _ r.2
      rw [e]
      have hi := inv_ne K F x x0 (hd.1 x r.1)
      calc K.add (K.add v0 (K.mul x K.zero)) (K.add (K.add K.zero (K.mul x (K.mul (K.add v (K.neg v0)) (F.inv (K.add x (K.neg x0))))))
            (K.mul (K.neg x0) (K.mul (K.add v (K.neg v0)) (F.inv (K.add x (K.neg x0))))))
          = K.add v0 (K.mul (K.add v (K.neg v0)) (K.mul (F.inv (K.add x (K.neg x0))) (K.add x (K.neg x0)))) := by lib_ring
        _ = v := by rw [hi]; lib_ring

end KronInterp

#print axioms KronInterp.len_addP_le
#print axioms KronInterp.len_mulC
#print axioms KronInterp.len_interp
#print axioms KronInterp.mem_dd
#print axioms KronInterp.inv_ne
#print axioms KronInterp.interp_ev
