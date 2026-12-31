/-
  T190 (Lindström), part 7. found/Lin7 — the list form of the preservation
  formula: presF holds iff for every element p and every list of pairs all
  G-related through p, the relation holds on the first components exactly
  when it holds on the second components.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lin6

namespace Found

namespace Lind

open FO FOCT NBGc

section Z

variable {D : Type}

def zipL : List D → List D → List (D × D)
  | x :: xs, y :: ys => (x, y) :: zipL xs ys
  | [], _ => []
  | _ :: _, [] => []

theorem fst_zip : (xs ys : List D) → lenB xs = lenB ys → fstL (zipL xs ys) = xs
  | [], [], _ => rfl
  | x :: xs, _ :: ys, e => congrArg (List.cons x) (fst_zip xs ys (Nat.succ.inj e))
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e

theorem snd_zip : (xs ys : List D) → lenB xs = lenB ys → sndL (zipL xs ys) = ys
  | [], [], _ => rfl
  | _ :: xs, y :: ys, e => congrArg (List.cons y) (snd_zip xs ys (Nat.succ.inj e))
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e

theorem len_zip : (xs ys : List D) → lenB xs = lenB ys → lenB (zipL xs ys) = lenB xs
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, e => congrArg (· + 1) (len_zip xs ys (Nat.succ.inj e))
  | [], _ :: _, e => Nat.noConfusion e
  | _ :: _, [], e => Nat.noConfusion e

theorem mem_zip_ix (u w : Nat → D) : (xs ys : List D) → lenB xs = lenB ys → ∀ q, q ∈ zipL xs ys →
    ∃ i, i < lenB xs ∧ q = (extL u xs i, extL w ys i)
  | [], [], _, _, m => nomatch m
  | x :: xs, y :: ys, e, q, m => by
    cases m with
    | head =>
      refine ⟨lenB xs, Nat.lt_succ_self _, ?_⟩
      show (x, y) = (extL (ext u x) xs (lenB xs), extL (ext w y) ys (lenB xs))
      have h1 := extL_off (ext u x) xs 0
      have h2 := extL_off (ext w y) ys 0
      rw [Nat.zero_add] at h1 h2
      have e' : lenB xs = lenB ys := Nat.succ.inj e
      rw [h1]
      rw [e', h2]
      rfl
    | tail _ m' => match mem_zip_ix (ext u x) (ext w y) xs ys (Nat.succ.inj e) q m' with
      | ⟨i, hi, eq⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, eq⟩
  | [], _ :: _, e, _, _ => Nat.noConfusion e
  | _ :: _, [], e, _, _ => Nat.noConfusion e

end Z

theorem sat_presL {D : Type} (R : Nat → List D → Prop) (gS c1 c2 m : Nat) (v : Nat → D) :
    Sat R (presF gS c1 c2 m) v ↔ ∀ (p : D) (l : List (D × D)), lenB l = m →
      (∀ q, q ∈ l → R gS [p, q.1, q.2]) → (R c1 (fstL l) ↔ R c2 (sndL l)) :=
  (sat_presF R gS c1 c2 m v).trans ⟨fun h p l el hl =>
      h p (fstL l) (sndL l) ((len_fst l).trans el) ((len_snd l).trans el) (fun i hi =>
        hl _ (pair_ix (ext v p) (ext v p) l i (by rw [el]; exact hi))),
    fun h p xs ys ex ey hp => by
      have e := ex.trans ey.symm
      have r := h p (zipL xs ys) ((len_zip xs ys e).trans ex) (fun q hq =>
        match mem_zip_ix (ext v p) (ext v p) xs ys e q hq with
        | ⟨i, hi, eq⟩ => by rw [eq]; exact hp i (by rw [← ex]; exact hi))
      rw [fst_zip xs ys e, snd_zip xs ys e] at r
      exact r⟩

end Lind

end Found

#print axioms Found.Lind.mem_zip_ix
#print axioms Found.Lind.sat_presL
#print axioms Found.Lind.fst_zip
#print axioms Found.Lind.snd_zip
#print axioms Found.Lind.len_zip
