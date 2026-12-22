/-
  lib/acc/AccEdSym1.lean — T46 shared library, P vs NP cell 5' (round 10, 10a of work/PNP_MAG.md): element distinctness
  is exponentially hard for SYM∘AND circuits whose terms read one variable each.
    ed_sym1   if ED on (K+1) blocks of w+u bits equals h(number of true terms) with every term of at most one variable,
              then 2^(w·K) ≤ (number of terms) + 1
  (AccNofTwo.sym1_lb on block i with the 2^(w·K) pairwise different subfunctions of AccNechED.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCompNo

namespace LibAccEdSym1
open LibAccMagNof LibAccNechAF LibAccNechCount LibAccNechED LibAccNechSep

/-- **Fan-in 1 SYM∘AND needs 2^(w·K) − 1 terms for ED.** -/
theorem ed_sym1 (K w u i : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1)
    (h : Nat → Bool) (Ts : List (List Nat)) (hk : AllLen 1 Ts)
    (hF : ∀ x, edB K (w + u) x = h (cntT x Ts)) : 2 ^ (w * K) ≤ Ts.length + 1 := by
  have hp := pw_map (fun a b : List Bool => a ≠ b ∧ a.length = w * K ∧ b.length = w * K)
    (LibAccNechCeil.Sub (inBi (w + u) i) (edB K (w + u)))
    (zOf w u i) (fun a b hab => sub_diff K w u i hw hu hi a b hab.2.1 hab.2.2 hab.1) (allB (w * K))
    (pw_imp _ _ _ (fun a b ha hb hab => ⟨hab, allB_len _ a ha, allB_len _ b hb⟩) (pw_allB (w * K)))
  have hc := LibAccNofTwo.sym1_lb (inBi (w + u) i) (edB K (w + u)) h Ts hk hF (fun _ => false) _ hp
  rw [len_map, len_allB] at hc
  exact hc

end LibAccEdSym1

#print axioms LibAccEdSym1.ed_sym1
