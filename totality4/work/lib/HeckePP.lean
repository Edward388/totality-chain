/-
  lib/HeckePP.lean — T46 shared library: the T_p sum over the Hecke representatives of a prime p = q + 2, written out:
    Σ_{x ∈ box} [x valid of determinant p] φ(x) = φ(p, 0, 1) + Σ_{b < p} φ(1, b, p).
    repsP            the explicit list (p, 0, 1) :: [(1, b, p) | b < p]
    onehot_repsP     each valid x of determinant p occurs in repsP exactly once (hecke_prime)
    sum_prime        the displayed identity, by reindexing along x = e (LibRelSum.rel_sum')
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeSum
import lib.HeckePrime
import lib.RelSumW

namespace LibHeckePP
open LibSum LibSemi LibLegSum LibRelSum LibHeckeBox LibHeckeSum

variable {R : Type} (K : CSemi R)

def repsP (q : Nat) : List Tri := (q + 2, 0, 1) :: (rng (q + 2)).map (fun b => (1, b, q + 2))

theorem ne_one (q : Nat) : (q + 2 = 1) → False := fun h => Nat.noConfusion (Nat.succ.inj h)

theorem onehot_repsP (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (x : Tri) (hx : validB (q + 1) x = true) :
    sum K (fun e => indK K (decide (x = e))) (repsP q) = K.one := by
  obtain ⟨A, B, D⟩ := x
  obtain ⟨hAD, hB⟩ := valid_spec hx
  dsimp only at hAD hB
  show K.add _ (sum K _ ((rng (q + 2)).map (fun b => (1, b, q + 2)))) = K.one
  rw [sum_map]
  cases LibHeckePrime.hecke_prime (q + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))) hP A B D hAD hB with
  | inl h =>
    obtain ⟨e1, e2, e3⟩ := h
    subst e1; subst e2; subst e3
    dsimp only
    rw [decide_eq_true rfl]
    rw [sum_ext K _ (fun _ => K.zero) (fun b => by
      rw [decide_eq_false (fun e => ne_one q (congrArg Prod.fst e))]; rfl), sum_zero]
    exact add_zero' K _
  | inr h =>
    obtain ⟨e1, e3, hb⟩ := h
    subst e1; subst e3
    dsimp only
    rw [decide_eq_false (fun e => ne_one q (congrArg Prod.fst e).symm)]
    rw [sum_ext K _ (fun b => indK K (decide (b = B))) (fun b => by
      cases hd : decide (b = B) with
      | true => rw [of_decide_eq_true hd]; exact congrArg (indK K) (decide_eq_true rfl)
      | false => exact congrArg (indK K) (decide_eq_false (fun e =>
          absurd (congrArg (fun t : Tri => t.2.1) e).symm (of_decide_eq_false hd)))),
      onehot_rng K B (q + 2) hb]
    exact K.zero_add _

theorem mem_map_rng (q : Nat) (e : Tri) : ∀ l : List Nat, e ∈ l.map (fun b => ((1 : Nat), b, q + 2)) →
    ∃ b, b ∈ l ∧ e = (1, b, q + 2)
  | [], h => nomatch h
  | a :: l, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head _, rfl⟩
    | tail _ hm =>
      obtain ⟨b, hb, eb⟩ := mem_map_rng q e l hm
      exact ⟨b, List.Mem.tail _ hb, eb⟩

theorem valid_repsP (q : Nat) (e : Tri) (he : e ∈ repsP q) : validB (q + 1) e = true := by
  cases he with
  | head => exact valid_mk (Nat.mul_one _) (Nat.succ_le_succ (Nat.zero_le 0))
  | tail _ hm =>
    obtain ⟨b, hb, eb⟩ := mem_map_rng q e _ hm
    subst eb
    exact valid_mk (Nat.one_mul _) (LibBinom.mem_rng hb)

/-- **The T_p sum for a prime p, written out.** -/
theorem sum_prime (q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (φ : Tri → R) :
    sum K (fun x => K.mul (indK K (validB (q + 1) x)) (φ x)) (box (q + 3))
      = K.add (φ (q + 2, 0, 1)) (sum K (fun b => φ (1, b, q + 2)) (rng (q + 2))) := by
  have e : K.add (φ (q + 2, 0, 1)) (sum K (fun b => φ (1, b, q + 2)) (rng (q + 2))) = sum K φ (repsP q) := by
    show _ = K.add _ (sum K φ ((rng (q + 2)).map (fun b => (1, b, q + 2)))); rw [sum_map]
  rw [e]
  refine LibRelSumW.rel_sum_mem K (fun x e => decide (x = e)) (box (q + 3)) (repsP q) _ _ (fun x => ?_) (fun e he => ?_)
    (fun x e he h => ?_)
  · cases hv : validB (q + 1) x with
    | false => show K.mul _ (K.mul K.zero _) = K.mul K.zero _; rw [K.zero_mul, mul_zero' K]
    | true => rw [onehot_repsP K q hP x hv]; exact K.one_mul _
  · obtain ⟨u, v, w⟩ := e
    have hb := in_box (valid_repsP q _ he)
    exact onehot_box K (q + 3) u v w hb.1 hb.2.1 hb.2.2
  · rw [of_decide_eq_true h, valid_repsP q e he]
    exact K.one_mul _

end LibHeckePP

#print axioms LibHeckePP.onehot_repsP
#print axioms LibHeckePP.mem_map_rng
#print axioms LibHeckePP.valid_repsP
#print axioms LibHeckePP.sum_prime

#print axioms LibHeckePP.ne_one
