/-
  lib/acc/AccYBasis3.lean — T46 shared library (round 1462): the +-1 basis over F_3 for Smolensky's bound. For a
  subset U of [n] (0/1 vector) yP U is the polynomial prod_{i in U} (1 + x_i) as a term list; its value at a 0/1
  point is yv U x = (-1)^{|U cap x|} in F_3 (tv_yP), it has degree |U| (yP_deg), yv^2 = 1 (yv_sq), and with the
  complement comp U: yv (full) x = yv U x * yv (comp U) x (yv_split), yv (full) x = 1 + parity(x) (yv_full), hence
  yv U x = (1 + parity x) * yv (comp U) x (yv_flip). This lets a high-degree basis element be replaced by a
  low-degree one times (1 + parity).
    yP, yv, tv_yP, yP_len, yP_deg, yv_sq, comp, yv_split, yv_full, yv_flip, ones_comp
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccPigeon3

namespace LibAccYBasis3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccOrApxPoly3

def yP : List Bool → List Tm
  | [] => [(.z1, [])]
  | false :: U => mapT false false (yP U)
  | true :: U => mapT false false (yP U) ++ mapT false true (yP U)

def yv : List Bool → List Bool → Z3
  | [], _ => .z1
  | _ :: _, [] => .z1
  | false :: U, _ :: x => yv U x
  | true :: U, b :: x => mul3 (add3 .z1 (b3 b)) (yv U x)

theorem tv_yP : ∀ (U x : List Bool), U.length = x.length → tv x (yP U) = yv U x
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: U, b :: x, h => by
    show tv (b :: x) (mapT false false (yP U)) = yv U x
    rw [tv_mapF, tv_yP U x (Nat.succ.inj h)]; rfl
  | true :: U, b :: x, h => by
    show tv (b :: x) (mapT false false (yP U) ++ mapT false true (yP U)) = mul3 (add3 .z1 (b3 b)) (yv U x)
    rw [tv_app, tv_mapF, tv_mapT, tv_yP U x (Nat.succ.inj h)]
    cases b <;> cases yv U x <;> rfl

theorem yP_len : ∀ (U : List Bool) (s : Tm), s ∈ yP U → s.2.length = U.length
  | [], s, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact absurd h' List.not_mem_nil
  | false :: U, s, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h
    rw [e]; exact congrArg Nat.succ (yP_len U u hu)
  | true :: U, s, h => by
    cases memT_app_inv s _ _ h with
    | inl h1 => obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h1; rw [e]; exact congrArg Nat.succ (yP_len U u hu)
    | inr h1 => obtain ⟨u, hu, e⟩ := mem_mapT_inv false true s _ h1; rw [e]; exact congrArg Nat.succ (yP_len U u hu)

theorem yP_deg : ∀ (U : List Bool) (s : Tm), s ∈ yP U → ones s.2 ≤ ones U
  | [], s, h => by
    cases h with
    | head => exact Nat.le_refl 0
    | tail _ h' => exact absurd h' List.not_mem_nil
  | false :: U, s, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h
    rw [e]; exact yP_deg U u hu
  | true :: U, s, h => by
    cases memT_app_inv s _ _ h with
    | inl h1 => obtain ⟨u, hu, e⟩ := mem_mapT_inv false false s _ h1; rw [e]; exact Nat.le_succ_of_le (yP_deg U u hu)
    | inr h1 => obtain ⟨u, hu, e⟩ := mem_mapT_inv false true s _ h1; rw [e]; exact Nat.succ_le_succ (yP_deg U u hu)

/-- the values are +-1, so they square to 1. -/
theorem yv_sq : ∀ (U x : List Bool), mul3 (yv U x) (yv U x) = .z1
  | [], _ => rfl
  | _ :: _, [] => rfl
  | false :: U, _ :: x => yv_sq U x
  | true :: U, b :: x => by
    show mul3 (mul3 (add3 .z1 (b3 b)) (yv U x)) (mul3 (add3 .z1 (b3 b)) (yv U x)) = .z1
    have h := yv_sq U x
    revert h
    cases b <;> cases yv U x <;> intro h <;> first | rfl | exact Z3.noConfusion h

def comp : List Bool → List Bool
  | [] => []
  | b :: U => (!b) :: comp U

theorem len_comp : ∀ U : List Bool, (comp U).length = U.length
  | [] => rfl
  | _ :: U => congrArg Nat.succ (len_comp U)

theorem ones_comp : ∀ U : List Bool, ones U + ones (comp U) = U.length
  | [] => rfl
  | false :: U => by
    show ones U + (ones (comp U) + 1) = U.length + 1
    rw [← ones_comp U, Nat.add_assoc]
  | true :: U => by
    show ones U + 1 + ones (comp U) = U.length + 1
    rw [← ones_comp U, Nat.add_right_comm]

/-- the all-ones set. -/
def fullU : Nat → List Bool := LibAccAnfDeg3.full

theorem yv_split : ∀ (U x : List Bool), U.length = x.length →
    yv (fullU U.length) x = mul3 (yv U x) (yv (comp U) x)
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | false :: U, b :: x, h => by
    show mul3 (add3 .z1 (b3 b)) (yv (fullU U.length) x) = mul3 (yv U x) (mul3 (add3 .z1 (b3 b)) (yv (comp U) x))
    rw [yv_split U x (Nat.succ.inj h)]
    cases b <;> cases yv U x <;> cases yv (comp U) x <;> rfl
  | true :: U, b :: x, h => by
    show mul3 (add3 .z1 (b3 b)) (yv (fullU U.length) x) = mul3 (mul3 (add3 .z1 (b3 b)) (yv U x)) (yv (comp U) x)
    rw [yv_split U x (Nat.succ.inj h)]
    cases b <;> cases yv U x <;> cases yv (comp U) x <;> rfl

theorem yv_full : ∀ x : List Bool, yv (fullU x.length) x = add3 .z1 (b3 (parL x))
  | [] => rfl
  | b :: x => by
    show mul3 (add3 .z1 (b3 b)) (yv (fullU x.length) x) = add3 .z1 (b3 (xb b (parL x)))
    rw [yv_full x]
    cases b <;> cases parL x <;> rfl

/-- **a basis element equals (1 + parity) times the complementary one.** -/
theorem yv_flip (U x : List Bool) (h : U.length = x.length) :
    yv U x = mul3 (add3 .z1 (b3 (parL x))) (yv (comp U) x) := by
  have e2 := yv_split U x h
  rw [h] at e2
  rw [← yv_full x, e2]
  have s := yv_sq (comp U) x
  revert s
  cases yv U x <;> cases yv (comp U) x <;> intro s <;> first | rfl | exact Z3.noConfusion s

end LibAccYBasis3

#print axioms LibAccYBasis3.tv_yP
#print axioms LibAccYBasis3.yP_len
#print axioms LibAccYBasis3.yP_deg
#print axioms LibAccYBasis3.yv_sq
#print axioms LibAccYBasis3.len_comp
#print axioms LibAccYBasis3.ones_comp
#print axioms LibAccYBasis3.yv_split
#print axioms LibAccYBasis3.yv_full
#print axioms LibAccYBasis3.yv_flip
