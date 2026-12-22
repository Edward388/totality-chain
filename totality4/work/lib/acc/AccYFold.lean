import lib.acc.AccYMul
/-
  lib/acc/AccYFold.lean — T46 shared library, P vs NP cell 5' (round 439, Smolensky lemma part 3: folding large
  monomials). sz s n counts the positions < n in s; sz s n + sz (not s) n = n (sz_compl). If p ≡ y_all(x) mod 3 at an
  input x, every monomial y_S(x) with |S| > h equals p · y_{S^c}(x), and |S^c| + h + 1 ≤ n (fold_small). So at such
  inputs every expansion sum_S c(S) y_S(x) equals the folded sum where large monomials are replaced (fold_eq).
    allsum_mdc, sz_compl, ble_false, fold_small, term_fold, fold_eq
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccYFold
open LibMod
open LibAccOrApprox (allsum)
open LibAccYExp (yv ymon)
open LibAccYMul (ymon_congr ymon_compl)

def sz (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sz s n + cond (s n) 1 0

theorem allsum_mdc : ∀ (n : Nat) (F G : (Nat → Bool) → Nat), (∀ s, md 3 (F s) = md 3 (G s)) →
    md 3 (allsum n F) = md 3 (allsum n G)
  | 0, _, _, h => h _
  | n + 1, F, G, h => by
    show md 3 (allsum n (fun s => F (LibAccDeg3.upd s n false)) + allsum n (fun s => F (LibAccDeg3.upd s n true)))
      = md 3 (allsum n (fun s => G (LibAccDeg3.upd s n false)) + allsum n (fun s => G (LibAccDeg3.upd s n true)))
    rw [md_add (by decide : 0 < 3),
      allsum_mdc n _ (fun s => G (LibAccDeg3.upd s n false)) (fun s => h _),
      allsum_mdc n _ (fun s => G (LibAccDeg3.upd s n true)) (fun s => h _), ← md_add (by decide : 0 < 3)]

theorem sz_compl (s : Nat → Bool) : ∀ n, sz s n + sz (fun i => !s i) n = n
  | 0 => rfl
  | n + 1 => by
    have ih := sz_compl s n
    show sz s n + cond (s n) 1 0 + (sz (fun i => !s i) n + cond (!s n) 1 0) = n + 1
    have e : ∀ u v : Nat, u + v = 1 → sz s n + u + (sz (fun i => !s i) n + v) = n + 1 := fun u v huv => by
      have : sz s n + u + (sz (fun i => !s i) n + v) = (sz s n + sz (fun i => !s i) n) + (u + v) := by
        generalize sz s n = a
        generalize sz (fun i => !s i) n = b
        lib_nat
      rw [this, ih, huv]
    cases s n with
    | false => exact e 0 1 rfl
    | true => exact e 1 0 rfl

theorem ble_false (a h : Nat) (hb : Nat.ble a h = false) : h + 1 ≤ a :=
  match Nat.lt_or_ge h a with
  | .inl l => l
  | .inr g => by
    rw [Nat.ble_eq_true_of_le g] at hb
    exact Bool.noConfusion hb

/-- **A large set has a small complement.** -/
theorem fold_small (s : Nat → Bool) (n h : Nat) (hb : Nat.ble (sz s n) h = false) :
    sz (fun i => !s i) n + (h + 1) ≤ n :=
  Nat.le_trans (Nat.add_le_add_left (ble_false _ _ hb) _)
    (Nat.le_of_eq ((Nat.add_comm _ _).trans (sz_compl s n)))

theorem term_fold (p : Nat) (x s : Nat → Bool) (n h c : Nat) (hp : md 3 p = md 3 (ymon (fun _ => true) x n)) :
    md 3 (c * ymon s x n) = md 3 (c * cond (Nat.ble (sz s n) h) (ymon s x n) (p * ymon (fun i => !s i) x n)) := by
  cases Nat.ble (sz s n) h with
  | true => rfl
  | false =>
    show md 3 (c * ymon s x n) = md 3 (c * (p * ymon (fun i => !s i) x n))
    have k : md 3 (p * ymon (fun i => !s i) x n) = md 3 (ymon s x n) := by
      rw [md_mul (by decide : 0 < 3), hp, ← md_mul (by decide : 0 < 3), ymon_compl,
        ymon_congr _ s x n (fun i _ => by cases s i <;> rfl)]
    rw [← md_mul_r (by decide : 0 < 3) c (p * ymon (fun i => !s i) x n), k, md_mul_r (by decide : 0 < 3)]

/-- **Folding: where p agrees with the full monomial, large monomials become p times small ones.** -/
theorem fold_eq (p : Nat) (x : Nat → Bool) (n h : Nat) (c : (Nat → Bool) → Nat)
    (hp : md 3 p = md 3 (ymon (fun _ => true) x n)) :
    md 3 (allsum n (fun s => c s * ymon s x n))
      = md 3 (allsum n (fun s => c s * cond (Nat.ble (sz s n) h) (ymon s x n) (p * ymon (fun i => !s i) x n))) :=
  allsum_mdc n _ _ (fun s => term_fold p x s n h (c s) hp)

end LibAccYFold

#print axioms LibAccYFold.allsum_mdc
#print axioms LibAccYFold.sz_compl
#print axioms LibAccYFold.ble_false
#print axioms LibAccYFold.fold_small
#print axioms LibAccYFold.term_fold
#print axioms LibAccYFold.fold_eq
