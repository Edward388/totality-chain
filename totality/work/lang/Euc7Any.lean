/-
  lang/Euc7Any — T49 (ℓ = 7, Euclid step 7): **the cut for any seven residues**. For r_0..r_5 < n (and the point 0)
  some threshold t gives psF (sh n t) [r_0, …, r_5, 0] = P < 6n²: sort (FTAChain.isort keeps length, bounds and
  sums, Euc7PS), read the gaps from the sorted list, take the largest cyclic gap (maxL) and apply Euc7Sort.cut_k.
    AllLt, allLt_ins, allLt_isort, len_ins, len_isort, le_trans', maxL, mem6, len7, near7
  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import lang.Euc7Sort
import lib.Semi

namespace Euc7Any

open FTAChain

def AllLt (n : Nat) : List Nat → Prop
  | [] => True
  | a :: L => a < n ∧ AllLt n L

theorem allLt_ins (n p : Nat) (hp : p < n) : ∀ m : List Nat, AllLt n m → AllLt n (ins p m)
  | [], _ => ⟨hp, trivial⟩
  | q :: m, ⟨hq, hm⟩ =>
    match le_or_lt p q with
    | Or.inl ⟨k, h⟩ => by
      rw [ins_le p q m k h]
      exact ⟨hp, hq, hm⟩
    | Or.inr ⟨k, h⟩ => by
      rw [ins_gt p q m k h]
      exact ⟨hq, allLt_ins n p hp m hm⟩

theorem allLt_isort (n : Nat) : ∀ L : List Nat, AllLt n L → AllLt n (isort L)
  | [], _ => trivial
  | p :: m, ⟨hp, hm⟩ => allLt_ins n p hp (isort m) (allLt_isort n m hm)

theorem len_ins (p : Nat) : ∀ m : List Nat, (ins p m).length = m.length + 1
  | [] => rfl
  | q :: m =>
    match le_or_lt p q with
    | Or.inl ⟨k, h⟩ => by
      rw [ins_le p q m k h]
      rfl
    | Or.inr ⟨k, h⟩ => by
      rw [ins_gt p q m k h]
      show (ins p m).length + 1 = m.length + 1 + 1
      rw [len_ins p m]

theorem len_isort : ∀ L : List Nat, (isort L).length = L.length
  | [] => rfl
  | p :: m => by
    show (ins p (isort m)).length = m.length + 1
    rw [len_ins p (isort m), len_isort m]

theorem le_trans' {a b c : Nat} (h1 : Le a b) (h2 : Le b c) : Le a c :=
  match h1, h2 with
  | ⟨k1, e1⟩, ⟨k2, e2⟩ => ⟨k1 + k2, by rw [← e2, ← e1]; lib_nat⟩

/-- A largest element of a :: L. -/
theorem maxL (a : Nat) : ∀ L : List Nat, ∃ m, (m = a ∨ m ∈ L) ∧ Le a m ∧ ∀ x, x ∈ L → Le x m
  | [] => ⟨a, Or.inl rfl, ⟨0, rfl⟩, fun _ h => nomatch h⟩
  | b :: L =>
    match maxL a L with
    | ⟨m, hm, ham, hL⟩ =>
      match le_or_lt b m with
      | Or.inl hbm => ⟨m, (match hm with
          | Or.inl e => Or.inl e
          | Or.inr h => Or.inr (.tail _ h)), ham, fun x hx => match x, hx with
          | _, .head _ => hbm
          | x, .tail _ h => hL x h⟩
      | Or.inr ⟨k, e⟩ =>
        have hmb : Le m b := ⟨k + 1, e⟩
        ⟨b, Or.inr (.head _), le_trans' ham hmb, fun x hx => match x, hx with
          | _, .head _ => ⟨0, rfl⟩
          | x, .tail _ h => le_trans' (hL x h) hmb⟩

theorem mem6 {x : Nat} {a1 a2 a3 a4 a5 a6 : Nat} (h : x ∈ [a1, a2, a3, a4, a5, a6]) :
    x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 ∨ x = a5 ∨ x = a6 :=
  match h with
  | .head _ => Or.inl rfl
  | .tail _ (.head _) => Or.inr (Or.inl rfl)
  | .tail _ (.tail _ (.head _)) => Or.inr (Or.inr (Or.inl rfl))
  | .tail _ (.tail _ (.tail _ (.head _))) => Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | .tail _ (.tail _ (.tail _ (.tail _ (.head _)))) => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem len7 : ∀ S : List Nat, S.length = 7 → ∃ s0 s1 s2 s3 s4 s5 s6 : Nat, S = [s0, s1, s2, s3, s4, s5, s6]
  | [], h => Nat.noConfusion h
  | [_], h => Nat.noConfusion (Nat.succ.inj h)
  | [_, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
  | [_, _, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))
  | [_, _, _, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))
  | [_, _, _, _, _], h => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))
  | [_, _, _, _, _, _], h =>
    Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h))))))
  | [a0, a1, a2, a3, a4, a5, a6], _ => ⟨a0, a1, a2, a3, a4, a5, a6, rfl⟩
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h =>
    Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj h)))))))

/-- **Any seven residues below n can be cut with pair sum below 6n².** -/
theorem near7 (n r0 r1 r2 r3 r4 r5 : Nat) (h0 : r0 < n) (h1 : r1 < n) (h2 : r2 < n) (h3 : r3 < n) (h4 : r4 < n)
    (h5 : r5 < n) (hn : 0 < n) :
    ∃ t P : Nat, Euc7PS.psF (Euc7Sort.sh n t) [r0, r1, r2, r3, r4, r5, 0] = Int.ofNat P ∧ P < 6 * (n * n) := by
  have hA : AllLt n [r0, r1, r2, r3, r4, r5, 0] := ⟨h0, h1, h2, h3, h4, h5, hn, trivial⟩
  have hS := sorted_isort [r0, r1, r2, r3, r4, r5, 0]
  have hl := len_isort [r0, r1, r2, r3, r4, r5, 0]
  have hAS := allLt_isort n _ hA
  have back : ∀ t, Euc7PS.psF (Euc7Sort.sh n t) [r0, r1, r2, r3, r4, r5, 0]
      = Euc7PS.psF (Euc7Sort.sh n t) (isort [r0, r1, r2, r3, r4, r5, 0]) := fun t => (Euc7PS.psF_isort _ _).symm
  generalize isort [r0, r1, r2, r3, r4, r5, 0] = S at hS hl hAS back
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, hSe⟩ := len7 S hl
  subst hSe
  obtain ⟨G0, e0⟩ := hS.1.1
  obtain ⟨G1, e1⟩ := hS.2.1.1
  obtain ⟨G2, e2⟩ := hS.2.2.1.1
  obtain ⟨G3, e3⟩ := hS.2.2.2.1.1
  obtain ⟨G4, e4⟩ := hS.2.2.2.2.1.1
  obtain ⟨G5, e5⟩ := hS.2.2.2.2.2.1.1
  obtain ⟨m, em⟩ := Nat.le.dest hAS.2.2.2.2.2.2.1
  subst e0 e1 e2 e3 e4 e5 em
  have en : s0 + G0 + G1 + G2 + G3 + G4 + G5 + 1 + m = G0 + G1 + G2 + G3 + G4 + G5 + (s0 + m + 1) := by lib_nat
  rw [en] at back ⊢
  obtain ⟨M, hM, hM0, hML⟩ := maxL G0 [G1, G2, G3, G4, G5, s0 + m + 1]
  have hcase : M = G0 ∨ M = G1 ∨ M = G2 ∨ M = G3 ∨ M = G4 ∨ M = G5 ∨ M = s0 + m + 1 :=
    match hM with
    | Or.inl e => Or.inl e
    | Or.inr h => Or.inr (mem6 h)
  match hcase with
  | Or.inl eM =>
    subst M
    obtain ⟨x1, y1⟩ := (hML G1 (.head _))
    obtain ⟨x2, y2⟩ := (hML G2 (.tail _ (.head _)))
    obtain ⟨x3, y3⟩ := (hML G3 (.tail _ (.tail _ (.head _))))
    obtain ⟨x4, y4⟩ := (hML G4 (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨x5, y5⟩ := (hML G5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨x6, y6⟩ := (hML (s0 + m + 1) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have hgk : s0 + m + x6 + 1 = G0 := by
      rw [← y6]
      lib_nat
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_0 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x1 x2 x3 x4 x5 x6 (s0 + m + x6) y1 y2 y3 y4 y5 y6 hgk
    exact ⟨(s0 + G0), P, (back _).trans hP, hlt⟩
  | Or.inr (Or.inl eM) =>
    subst M
    obtain ⟨x0, y0⟩ := hM0
    obtain ⟨x2, y2⟩ := (hML G2 (.tail _ (.head _)))
    obtain ⟨x3, y3⟩ := (hML G3 (.tail _ (.tail _ (.head _))))
    obtain ⟨x4, y4⟩ := (hML G4 (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨x5, y5⟩ := (hML G5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨x6, y6⟩ := (hML (s0 + m + 1) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have hgk : s0 + m + x6 + 1 = G1 := by
      rw [← y6]
      lib_nat
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_1 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x0 x2 x3 x4 x5 x6 (s0 + m + x6) y0 y2 y3 y4 y5 y6 hgk
    exact ⟨(s0 + G0 + G1), P, (back _).trans hP, hlt⟩
  | Or.inr (Or.inr (Or.inl eM)) =>
    subst M
    obtain ⟨x0, y0⟩ := hM0
    obtain ⟨x1, y1⟩ := (hML G1 (.head _))
    obtain ⟨x3, y3⟩ := (hML G3 (.tail _ (.tail _ (.head _))))
    obtain ⟨x4, y4⟩ := (hML G4 (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨x5, y5⟩ := (hML G5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨x6, y6⟩ := (hML (s0 + m + 1) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have hgk : s0 + m + x6 + 1 = G2 := by
      rw [← y6]
      lib_nat
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_2 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x0 x1 x3 x4 x5 x6 (s0 + m + x6) y0 y1 y3 y4 y5 y6 hgk
    exact ⟨(s0 + G0 + G1 + G2), P, (back _).trans hP, hlt⟩
  | Or.inr (Or.inr (Or.inr (Or.inl eM))) =>
    subst M
    obtain ⟨x0, y0⟩ := hM0
    obtain ⟨x1, y1⟩ := (hML G1 (.head _))
    obtain ⟨x2, y2⟩ := (hML G2 (.tail _ (.head _)))
    obtain ⟨x4, y4⟩ := (hML G4 (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨x5, y5⟩ := (hML G5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨x6, y6⟩ := (hML (s0 + m + 1) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have hgk : s0 + m + x6 + 1 = G3 := by
      rw [← y6]
      lib_nat
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_3 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x0 x1 x2 x4 x5 x6 (s0 + m + x6) y0 y1 y2 y4 y5 y6 hgk
    exact ⟨(s0 + G0 + G1 + G2 + G3), P, (back _).trans hP, hlt⟩
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inl eM)))) =>
    subst M
    obtain ⟨x0, y0⟩ := hM0
    obtain ⟨x1, y1⟩ := (hML G1 (.head _))
    obtain ⟨x2, y2⟩ := (hML G2 (.tail _ (.head _)))
    obtain ⟨x3, y3⟩ := (hML G3 (.tail _ (.tail _ (.head _))))
    obtain ⟨x5, y5⟩ := (hML G5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    obtain ⟨x6, y6⟩ := (hML (s0 + m + 1) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have hgk : s0 + m + x6 + 1 = G4 := by
      rw [← y6]
      lib_nat
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_4 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x0 x1 x2 x3 x5 x6 (s0 + m + x6) y0 y1 y2 y3 y5 y6 hgk
    exact ⟨(s0 + G0 + G1 + G2 + G3 + G4), P, (back _).trans hP, hlt⟩
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl eM))))) =>
    subst M
    obtain ⟨x0, y0⟩ := hM0
    obtain ⟨x1, y1⟩ := (hML G1 (.head _))
    obtain ⟨x2, y2⟩ := (hML G2 (.tail _ (.head _)))
    obtain ⟨x3, y3⟩ := (hML G3 (.tail _ (.tail _ (.head _))))
    obtain ⟨x4, y4⟩ := (hML G4 (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨x6, y6⟩ := (hML (s0 + m + 1) (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    have hgk : s0 + m + x6 + 1 = G5 := by
      rw [← y6]
      lib_nat
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_5 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x0 x1 x2 x3 x4 x6 (s0 + m + x6) y0 y1 y2 y3 y4 y6 hgk
    exact ⟨(s0 + G0 + G1 + G2 + G3 + G4 + G5), P, (back _).trans hP, hlt⟩
  | Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr eM))))) =>
    subst M
    obtain ⟨x0, y0⟩ := hM0
    obtain ⟨x1, y1⟩ := (hML G1 (.head _))
    obtain ⟨x2, y2⟩ := (hML G2 (.tail _ (.head _)))
    obtain ⟨x3, y3⟩ := (hML G3 (.tail _ (.tail _ (.head _))))
    obtain ⟨x4, y4⟩ := (hML G4 (.tail _ (.tail _ (.tail _ (.head _)))))
    obtain ⟨x5, y5⟩ := (hML G5 (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    have hgk : s0 + m + 0 + 1 = s0 + m + 1 := rfl
    obtain ⟨P, hP, hlt⟩ := Euc7Sort.cut_6 s0 G0 G1 G2 G3 G4 G5 (s0 + m + 1) x0 x1 x2 x3 x4 x5 (s0 + m + 0) y0 y1 y2 y3 y4 y5 hgk
    exact ⟨(s0 + G0 + G1 + G2 + G3 + G4 + G5 + (s0 + m + 1)), P, (back _).trans hP, hlt⟩

end Euc7Any

#print axioms Euc7Any.AllLt
#print axioms Euc7Any.allLt_ins
#print axioms Euc7Any.allLt_isort
#print axioms Euc7Any.len_ins
#print axioms Euc7Any.len_isort
#print axioms Euc7Any.le_trans'
#print axioms Euc7Any.maxL
#print axioms Euc7Any.mem6
#print axioms Euc7Any.len7
#print axioms Euc7Any.near7
