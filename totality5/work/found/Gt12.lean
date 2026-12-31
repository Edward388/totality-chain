/-
  T194 (classifying topos), part 12. found/Gt12 — free-variable bounds for
  geometric formulas and the agreement lemma: valuations that agree (up to
  the setoid) below the bound force the same formulas.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Gt11

namespace Found

namespace Gt

open Sh

def AllLtG (k : Nat) : List Nat → Prop
  | [] => True
  | a :: l => a < k ∧ AllLtG k l

/-- all free variables below k -/
def FVg : Nat → GFm → Prop
  | k, .atom _ l => AllLtG k l
  | k, .eq i j => i < k ∧ j < k
  | _, .top => True
  | k, .conj a b => FVg k a ∧ FVg k b
  | k, .sup φ => ∀ n, FVg k (φ n)
  | k, .ex φ => FVg (k + 1) φ

variable {C : ECat.{0, 0}} (J : GTop C) (M : @GStr C)

theorem leq_map_lt {c : C.Ob} {k : Nat} {ρ ρ' : Nat → (M.P.obj c).car} (h : ∀ n, n < k → (M.P.obj c).eqv (ρ n) (ρ' n)) :
    (l : List Nat) → AllLtG k l → LEq M.P c (lmapG ρ l) (lmapG ρ' l)
  | [], _ => trivial
  | n :: l, hl => ⟨h n hl.1, leq_map_lt h l hl.2⟩

theorem force_agree : (φ : GFm) → (k : Nat) → FVg k φ → ∀ {c : C.Ob} {ρ ρ' : Nat → (M.P.obj c).car},
    (∀ n, n < k → (M.P.obj c).eqv (ρ n) (ρ' n)) → force J M c ρ φ → force J M c ρ' φ
  | .atom R l, _, hf, c, _, _, h, f => M.rel_resp R c _ _ (leq_map_lt M h l hf) f
  | .eq i j, _, hf, c, _, _, h, f => (M.P.obj c).trans ((M.P.obj c).symm (h i hf.1)) ((M.P.obj c).trans f (h j hf.2))
  | .top, _, _, _, _, _, _, f => f
  | .conj a b, k, hf, _, _, _, h, f => ⟨force_agree a k hf.1 h f.1, force_agree b k hf.2 h f.2⟩
  | .sup φ, k, hf, _, _, _, h, ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf' => match g d f hf' with
      | ⟨i, fi⟩ => ⟨i, force_agree (φ i) k (hf i) (fun n hn => M.P.map_eqv f (h n hn)) fi⟩⟩
  | .ex φ, k, hf, _, _, _, h, ⟨S, hS, g⟩ => ⟨S, hS, fun d f hf' => match g d f hf' with
      | ⟨a, fa⟩ => ⟨a, force_agree φ (k + 1) hf (fun n hn => match n, hn with
          | 0, _ => (M.P.obj d).refl a
          | n + 1, hn => M.P.map_eqv f (h n (Nat.lt_of_succ_lt_succ hn))) fa⟩⟩

end Gt

end Found

#print axioms Found.Gt.force_agree
#print axioms Found.Gt.leq_map_lt
