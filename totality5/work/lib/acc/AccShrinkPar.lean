/-
  lib/acc/AccShrinkPar.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 115 (Sh2 of OPEN_LEMMAS
  "Shrink"): the shrinkage hypothesis fails above t for MOD-gate trees. P t k is the MOD_2 tree of depth k and fan-in t
  over shifted copies (P (k+1) = MOD_2 of t shifted copies of P k), with at most t^k leaves (lv_par). A formula with
  no leaves is constant (const0), so the root variable needs one leaf (lb_var). Hence if Shrink O F A holds for the
  family F k = P t k, then A^k ≤ t^k for every k (par_no_shrink): MOD gates do not shrink beyond the variable growth
  (Γ_ACC = 1, round 89, wall W12) — the exact place where Shrink with A > t must use something beyond the formulas
  themselves (a hard outer function).
    const0, const0L, lb_var, P, lv_par, par_no_shrink
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccKrwAvg
import lib.acc.AccDsTightMod
import lib.acc.AccSymSlice

namespace LibAccShrinkPar
open LibAccMagLocal LibAccMagDnf2 LibAccKrwIter LibAccKrwCond LibAccKrwShrink LibAccDsTight Found.Pnp815

mutual
theorem const0 (O : List Bool → Bool) : ∀ g : OF, lvO g = 0 → ∀ x y, evO O x g = evO O y g
  | .var _, h, _, _ => Nat.noConfusion h
  | .neg f, h, x, y => by
    show (!evO O x f) = (!evO O y f)
    rw [const0 O f h x y]
  | .andG l, h, x, y => (const0L O l h x y).1
  | .orG l, h, x, y => (const0L O l h x y).2.1
  | .modG m l, h, x, y => by
    show (match cntO O x m l with | 0 => false | _ + 1 => true) = (match cntO O y m l with | 0 => false | _ + 1 => true)
    rw [(const0L O l h x y).2.2.1 m]
  | .orc l, h, x, y => by
    show O (valO O x l) = O (valO O y l)
    rw [(const0L O l h x y).2.2.2]
theorem const0L (O : List Bool → Bool) : ∀ l : OFL, lvOL l = 0 → ∀ x y,
    allO O x l = allO O y l ∧ anyO O x l = anyO O y l ∧ (∀ m, cntO O x m l = cntO O y m l) ∧ valO O x l = valO O y l
  | .nil, _, _, _ => ⟨rfl, rfl, fun _ => rfl, rfl⟩
  | .cons f l, h, x, y => by
    have hz := LibAccSymSlice.az _ _ h
    have hf := const0 O f hz.1 x y
    have hl := const0L O l hz.2 x y
    refine ⟨?_, ?_, fun m => ?_, ?_⟩
    · show (evO O x f && allO O x l) = (evO O y f && allO O y l)
      rw [hf, hl.1]
    · show (evO O x f || anyO O x l) = (evO O y f || anyO O y l)
      rw [hf, hl.2.1]
    · show (match evO O x f with | true => wrapM m (cntO O x m l + 1) | false => cntO O x m l) =
        (match evO O y f with | true => wrapM m (cntO O y m l + 1) | false => cntO O y m l)
      rw [hf, hl.2.2.1 m]
    · show evO O x f :: valO O x l = evO O y f :: valO O y l
      rw [hf, hl.2.2.2]
end

/-- **The root variable needs one leaf.** -/
theorem lb_var (O : List Bool → Bool) : LB O (fun x => x 0) 1 := fun G hG =>
  match h : lvO G with
  | 0 => by
    have e := const0 O G h (fun _ => true) (fun _ => false)
    rw [hG, hG] at e
    exact Bool.noConfusion e
  | n + 1 => Nat.succ_le_succ (Nat.zero_le n)

/-- the MOD_2 tree of depth k and fan-in t. -/
def P (t : Nat) : Nat → OF
  | 0 => .var 0
  | k + 1 => .modG 2 (cps (P t k) (pw t k) t)

theorem lv_par (t : Nat) : ∀ k, lvO (P t k) ≤ pw t k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (lv_cps (P t k) (pw t k) t)
      (Nat.le_trans (Nat.mul_le_mul_left t (lv_par t k)) (Nat.le_of_eq (Nat.mul_comm t (pw t k))))

/-- **MOD_2 trees do not shrink beyond the variable growth.** -/
theorem par_no_shrink (O : List Bool → Bool) (t A : Nat) (h : Shrink O (fun k x => evO O x (P t k)) A) (k : Nat) :
    pw A k ≤ pw t k :=
  Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
    (Nat.le_trans (shrink_lb O _ A 1 h (lb_var O) k (P t k) (fun _ => rfl)) (lv_par t k))

end LibAccShrinkPar

#print axioms LibAccShrinkPar.const0
#print axioms LibAccShrinkPar.const0L
#print axioms LibAccShrinkPar.lb_var
#print axioms LibAccShrinkPar.lv_par
#print axioms LibAccShrinkPar.par_no_shrink
