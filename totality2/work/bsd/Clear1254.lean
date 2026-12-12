/-
  bsd/Clear1254.lean — T39 (goal G289f-4h-5e4): the clearing certificate for E_1254 — for every first coordinate β a
  subset of the five translation points of bsd/TP1254 whose first coordinates add up to β, so translation along it
  reaches first coordinate 1 (AssembleN.img_of_clear, input hclr).
    beqL_eq, beqCL_eq     Boolean comparison gives equality
    applyL1, fst_applyL    the first component of AssembleN.applyL does not depend on β′
    c1, build, codes, code, comb   the 32 subsets (as Boolean codes) and the chosen one
    clr_chk, hclr1254      the check over all 32 first coordinates (rfl) and the statement
  Lean 4 core plus bsd/TP1254.
-/
import bsd.TP1254

set_option maxRecDepth 100000

namespace Clear1254
open DetChain LibRat PtClsN Rank3FinalN Tor1254 AssembleN TP1254

theorem beqL_eq : ∀ a b : List Bool, beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: l, y :: m, h => by
    have h1 : beqB x y = true := SqUniqueL.and_l h
    have h2 : beqL l m = true := SqUniqueL.and_r h
    rw [beqB_eq x y h1, beqL_eq l m h2]

theorem beqCL_eq (c d : CL) (h : beqCL c d = true) : c = d := by
  cases c with
  | mk s b =>
    cases d with
    | mk s' b' =>
      have h1 : beqB s s' = true := SqUniqueL.and_l h
      have h2 : beqL b b' = true := SqUniqueL.and_r h
      rw [beqB_eq s s' h1, beqL_eq b b' h2]

def applyL1 : List TP → CL → CL
  | [], β => β
  | t :: ts, β => applyL1 ts (cxor β t.c)

theorem fst_applyL : ∀ (ts : List TP) (β β' : CL), (applyL ts β β').1 = applyL1 ts β
  | [], _, _ => rfl
  | t :: ts, β, β' => fst_applyL ts (cxor β t.c) (cxor β' t.c')

def c1 : Bool → TP → List TP → List TP
  | true, t, l => t :: l
  | false, _, l => l

theorem mem_c1 (u t : TP) (l : List TP) : ∀ e : Bool, t ∈ c1 e u l → t = u ∨ t ∈ l
  | true, h => by
    cases h with
    | head => exact Or.inl rfl
    | tail _ h' => exact Or.inr h'
  | false, h => Or.inr h

def build (e : Bool × Bool × Bool × Bool × Bool) : List TP :=
  c1 e.1 tp1 (c1 e.2.1 tp2 (c1 e.2.2.1 tp3 (c1 e.2.2.2.1 tp4 (c1 e.2.2.2.2 tp5 []))))

def codes : List (Bool × Bool × Bool × Bool × Bool) := [
  (false, false, false, false, false),
  (false, false, false, false, true),
  (false, false, false, true, false),
  (false, false, false, true, true),
  (false, false, true, false, false),
  (false, false, true, false, true),
  (false, false, true, true, false),
  (false, false, true, true, true),
  (false, true, false, false, false),
  (false, true, false, false, true),
  (false, true, false, true, false),
  (false, true, false, true, true),
  (false, true, true, false, false),
  (false, true, true, false, true),
  (false, true, true, true, false),
  (false, true, true, true, true),
  (true, false, false, false, false),
  (true, false, false, false, true),
  (true, false, false, true, false),
  (true, false, false, true, true),
  (true, false, true, false, false),
  (true, false, true, false, true),
  (true, false, true, true, false),
  (true, false, true, true, true),
  (true, true, false, false, false),
  (true, true, false, false, true),
  (true, true, false, true, false),
  (true, true, false, true, true),
  (true, true, true, false, false),
  (true, true, true, false, true),
  (true, true, true, true, false),
  (true, true, true, true, true)]

def code (β : CL) : Bool × Bool × Bool × Bool × Bool :=
  match codes.find? (fun e => beqCL (applyL1 (build e) β) (zc P1254)) with
  | some e => e
  | none => (false, false, false, false, false)

def comb (β : CL) : List TP := build (code β)

theorem clr_chk : allCL 4 (fun β => beqCL (applyL1 (comb β) β) (zc P1254)) = true := rfl

theorem hclr1254 (β β' : CL) (w : WF P1254 β) (_ : WF P1254 β') : (applyL (comb β) β β').1 = zc P1254 := by
  rw [fst_applyL]
  exact beqCL_eq _ _ (allCL_app P1254 _ clr_chk β w)

theorem not_mem_nil (t : TP) (h : t ∈ ([] : List TP)) : False := nomatch h

theorem build_ok (e : Bool × Bool × Bool × Bool × Bool) : ∀ t, t ∈ build e → TPok n1254 P1254 inV1254 t := by
  intro t ht
  cases mem_c1 tp1 t _ e.1 ht with
  | inl h => rw [h]; exact ok1
  | inr ht =>
    cases mem_c1 tp2 t _ e.2.1 ht with
    | inl h => rw [h]; exact ok2
    | inr ht =>
      cases mem_c1 tp3 t _ e.2.2.1 ht with
      | inl h => rw [h]; exact ok3
      | inr ht =>
        cases mem_c1 tp4 t _ e.2.2.2.1 ht with
        | inl h => rw [h]; exact ok4
        | inr ht =>
          cases mem_c1 tp5 t _ e.2.2.2.2 ht with
          | inl h => rw [h]; exact ok5
          | inr ht => exact (not_mem_nil t ht).elim

theorem comb_ok (β : CL) : ∀ t, t ∈ comb β → TPok n1254 P1254 inV1254 t := build_ok (code β)

end Clear1254

#print axioms Clear1254.beqL_eq
#print axioms Clear1254.beqCL_eq
#print axioms Clear1254.fst_applyL
#print axioms Clear1254.clr_chk
#print axioms Clear1254.hclr1254
#print axioms Clear1254.mem_c1
#print axioms Clear1254.not_mem_nil
#print axioms Clear1254.build_ok
#print axioms Clear1254.comb_ok
