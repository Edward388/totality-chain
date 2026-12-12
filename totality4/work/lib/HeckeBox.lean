/-
  lib/HeckeBox.lean — T46 shared library: sums over the box of triples {0..N−1}³ as nested sums, and the indicator of
  one triple sums to 1 (used for the Hecke sum of lib/HeckeSum).
    pairL, sum_pairL       the list of pairs and Σ over it = double sum
    ind_pair               [(a, b) = (u, v)] = [a = u] [b = v]
    box, sum_box           box N = {0..N−1}³ and Σ over it = triple sum
    onehot_box             u, v, w < N ⇒ Σ_{t ∈ box N} [t = (u, v, w)] = 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RelSum

namespace LibHeckeBox
open LibSum LibSemi LibLegSum

def pairL {α β : Type} : List α → List β → List (α × β)
  | [], _ => []
  | a :: as, lb => lb.map (fun b => (a, b)) ++ pairL as lb

def box (N : Nat) : List (Nat × Nat × Nat) := pairL (rng N) (pairL (rng N) (rng N))

section
variable {R : Type} (K : CSemi R)

theorem sum_pairL {α β : Type} (f : α × β → R) (lb : List β) :
    ∀ la : List α, sum K f (pairL la lb) = sum K (fun a => sum K (fun b => f (a, b)) lb) la
  | [] => rfl
  | a :: as => by
    show sum K f (lb.map (fun b => (a, b)) ++ pairL as lb) = K.add (sum K (fun b => f (a, b)) lb) _
    rw [sum_append, sum_map, sum_pairL f lb as]

theorem ind_pair {α β : Type} [DecidableEq α] [DecidableEq β] (a u : α) (b v : β) :
    indK K (decide ((a, b) = (u, v))) = K.mul (indK K (decide (a = u))) (indK K (decide (b = v))) := by
  cases h1 : decide (a = u) with
  | false =>
    have : decide ((a, b) = (u, v)) = false :=
      decide_eq_false (fun e => by rw [decide_eq_true (congrArg Prod.fst e)] at h1; exact Bool.noConfusion h1)
    rw [this]; show K.zero = K.mul K.zero _; rw [K.zero_mul]
  | true =>
    cases h2 : decide (b = v) with
    | false =>
      have : decide ((a, b) = (u, v)) = false :=
        decide_eq_false (fun e => by rw [decide_eq_true (congrArg Prod.snd e)] at h2; exact Bool.noConfusion h2)
      rw [this]; show K.zero = K.mul K.one K.zero; rw [K.one_mul]
    | true =>
      have e1 := of_decide_eq_true h1
      have e2 := of_decide_eq_true h2
      subst e1; subst e2
      rw [decide_eq_true rfl]; show K.one = K.mul K.one K.one; rw [K.one_mul]

theorem sum_box (N : Nat) (f : Nat × Nat × Nat → R) :
    sum K f (box N) = sum K (fun a => sum K (fun b => sum K (fun c => f (a, b, c)) (rng N)) (rng N)) (rng N) := by
  unfold box
  rw [sum_pairL]
  exact sum_ext K _ _ (fun a => sum_pairL K (fun p => f (a, p)) (rng N) (rng N)) (rng N)

theorem onehot_box (N u v w : Nat) (hu : u < N) (hv : v < N) (hw : w < N) :
    sum K (fun t => indK K (decide (t = (u, v, w)))) (box N) = K.one := by
  rw [sum_box]
  calc sum K (fun a => sum K (fun b => sum K (fun c => indK K (decide ((a, b, c) = (u, v, w)))) (rng N)) (rng N)) (rng N)
      = sum K (fun a => K.mul (indK K (decide (a = u)))
          (sum K (fun b => K.mul (indK K (decide (b = v))) (sum K (fun c => indK K (decide (c = w))) (rng N))) (rng N))) (rng N) := by
        apply sum_ext K; intro a; rw [mul_sum]; apply sum_ext K; intro b; rw [mul_sum, mul_sum]; apply sum_ext K; intro c
        rw [ind_pair, ind_pair]
    _ = K.one := by
        rw [sum_ext K _ _ (fun a => by rw [sum_ext K _ _ (fun b => by rw [onehot_rng K w N hw, mul_one' K]) (rng N),
          onehot_rng K v N hv, mul_one' K])]
        exact onehot_rng K u N hu
end

end LibHeckeBox

#print axioms LibHeckeBox.sum_pairL
#print axioms LibHeckeBox.ind_pair
#print axioms LibHeckeBox.sum_box
#print axioms LibHeckeBox.onehot_box
