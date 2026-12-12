/-
  lang/RepSplit — T21: **splitting a representation certificate into column chunks**.
    drop_nil, drop_drop, take_append_drop   list slicing facts, proved by structural recursion
    repC_app      RepC on A₁, G₁, U₁ and on A₂, G₂, U₂ gives RepC on the concatenations
    repC_cat      a chunk on the k rows after position s plus the rest after s + k gives the rows after s
  A certificate e_c = Σ_k a_ck r_k + Σ_i g_ci w_i for all c can thus be checked in separate modules, one per block of
  columns, and glued without re-evaluation.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.ColCert8

namespace RepSplit

open ColCert8

theorem drop_nil {α : Type} : ∀ k : Nat, ([] : List α).drop k = []
  | 0 => rfl
  | _ + 1 => rfl

theorem drop_drop {α : Type} : ∀ (s k : Nat) (l : List α), (l.drop s).drop k = l.drop (k + s)
  | 0, _, _ => rfl
  | _ + 1, k, [] => drop_nil k
  | s + 1, k, _ :: l => drop_drop s k l

theorem take_append_drop {α : Type} : ∀ (k : Nat) (l : List α), l.take k ++ l.drop k = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, a :: l => congrArg (List.cons a) (take_append_drop k l)

/-- **concatenation of certificates**. -/
theorem repC_app (M Ws A₂ G₂ U₂ : List (List Int)) (h₂ : RepC M Ws A₂ G₂ U₂) :
    ∀ (A₁ G₁ U₁ : List (List Int)), RepC M Ws A₁ G₁ U₁ → RepC M Ws (A₁ ++ A₂) (G₁ ++ G₂) (U₁ ++ U₂)
  | [], [], [], _ => h₂
  | _ :: A, _ :: G, _ :: U, h => And.intro h.1 (repC_app M Ws A₂ G₂ U₂ h₂ A G U h.2)
  | [], [], _ :: _, h => False.elim h
  | [], _ :: _, [], h => False.elim h
  | [], _ :: _, _ :: _, h => False.elim h
  | _ :: _, [], [], h => False.elim h
  | _ :: _, [], _ :: _, h => False.elim h
  | _ :: _, _ :: _, [], h => False.elim h

/-- **gluing a chunk**: rows s .. s + k − 1 of I, then the rows from s + k on, give the rows from s on. -/
theorem repC_cat (M Ws A₁ G₁ A₂ G₂ I : List (List Int)) (s k : Nat)
    (h₁ : RepC M Ws A₁ G₁ ((I.drop s).take k)) (h₂ : RepC M Ws A₂ G₂ (I.drop (k + s))) :
    RepC M Ws (A₁ ++ A₂) (G₁ ++ G₂) (I.drop s) :=
  have e₂ : RepC M Ws A₂ G₂ ((I.drop s).drop k) := (congrArg (RepC M Ws A₂ G₂) (drop_drop s k I)).mpr h₂
  (congrArg (RepC M Ws (A₁ ++ A₂) (G₁ ++ G₂)) (take_append_drop k (I.drop s))).mp
    (repC_app M Ws A₂ G₂ _ e₂ A₁ G₁ _ h₁)

end RepSplit

#print axioms RepSplit.drop_nil
#print axioms RepSplit.drop_drop
#print axioms RepSplit.take_append_drop
#print axioms RepSplit.repC_app
#print axioms RepSplit.repC_cat
