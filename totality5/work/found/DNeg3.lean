/-
  T89 (Friedman), part 3. found/DNeg3 — formulas whose Gödel–Gentzen
  translation follows from them intuitionistically: the class Up (closed
  under atoms, ⊥, ∧, ∨, ∃, ∀, and A → B with A in Dn and B in Up) satisfies
  ⊢ A → A*, and the class Dn (atoms, ⊥, ∧, ∃, and A → B with A in Up and B
  in Dn) satisfies ⊢ A* → ¬¬A. Pairing, union, weak power set and infinity
  of IZF∖Ext are in Up, so their translations are derivable from them.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DNeg2

namespace Found

namespace DN

open FO FOCT NBGc

/-- (Up, Dn) -/
def UD : Fm → Prop × Prop
  | .atom _ _ => (True, True)
  | .bot => (True, True)
  | .conj a b => ((UD a).1 ∧ (UD b).1, (UD a).2 ∧ (UD b).2)
  | .disj a b => ((UD a).1 ∧ (UD b).1, False)
  | .imp a b => ((UD a).2 ∧ (UD b).1, (UD a).1 ∧ (UD b).2)
  | .all a => ((UD a).1, False)
  | .ex a => ((UD a).1, (UD a).2)

theorem ud : (a : Fm) → ((UD a).1 → ∀ Γ, Pf Γ (.imp a (gg a))) ∧ ((UD a).2 → ∀ Γ, Pf Γ (.imp (gg a) (neg (neg a))))
  | .atom _ _ => ⟨fun _ _ => .impI (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _))))),
      fun _ _ => .impI (.hyp (.head _))⟩
  | .bot => ⟨fun _ _ => .impI (.hyp (.head _)), fun _ _ => .impI (.botE (.hyp (.head _)))⟩
  | .conj a b =>
    have ha := ud a
    have hb := ud b
    ⟨fun ⟨ua, ub⟩ _ => .impI (.conjI (.impE (ha.1 ua _) (.conjL (.hyp (.head _)))) (.impE (hb.1 ub _) (.conjR (.hyp (.head _))))),
     fun ⟨da, db⟩ _ => .impI (.impI (.impE (.impE (ha.2 da _) (.conjL (.hyp (.tail _ (.head _)))))
      (.impI (.impE (.impE (hb.2 db _) (.conjR (.hyp (.tail _ (.tail _ (.head _))))))
        (.impI (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.conjI (.hyp (.tail _ (.head _))) (.hyp (.head _)))))))))⟩
  | .disj a b =>
    have ha := ud a
    have hb := ud b
    ⟨fun ⟨ua, ub⟩ _ => .impI (.impI (.disjE (.hyp (.tail _ (.head _)))
      (.impE (.conjL (.hyp (.tail _ (.head _)))) (.impE (ha.1 ua _) (.hyp (.head _))))
      (.impE (.conjR (.hyp (.tail _ (.head _)))) (.impE (hb.1 ub _) (.hyp (.head _)))))),
     fun h => h.elim⟩
  | .imp a b =>
    have ha := ud a
    have hb := ud b
    ⟨fun ⟨da, ub⟩ _ => .impI (.impI (.impE (stab b _) (.impI (.impE (.impE (ha.2 da _) (.hyp (.tail _ (.head _))))
      (.impI (.impE (.hyp (.tail _ (.head _))) (.impE (hb.1 ub _)
        (.impE (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _)))))))))),
     fun ⟨ua, db⟩ Γ =>
      have na : Pf (neg (Fm.imp a b) :: Fm.imp (gg a) (gg b) :: Γ) (neg a) :=
        .impI (.impE (.impE (hb.2 db _) (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.impE (ha.1 ua _) (.hyp (.head _)))))
          (.impI (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.impI (.hyp (.tail _ (.head _)))))))
      .impI (.impI (.impE (.hyp (.head _)) (.impI (.botE (.impE (weaken na (sub_tl1 _ _)) (.hyp (.head _)))))))⟩
  | .all a =>
    have ha := ud a
    ⟨fun ua Γ => .impI (.allI (.impE (ha.1 ua _) (by
        have h := Pf.allE (Γ := sh (Fm.all a :: Γ)) 0 (Pf.hyp (a := Fm.all (ren (up Nat.succ) a)) (.head _))
        rw [inst0_shift] at h
        exact h))),
     fun h => h.elim⟩
  | .ex a =>
    have ha := ud a
    ⟨fun ua Γ => .impI (.impI (.exE (.hyp (.tail _ (.head _))) (.impE (by
        have h := Pf.allE (Γ := a :: sh (Fm.all (neg (gg a)) :: Fm.ex a :: Γ)) 0
          (Pf.hyp (a := Fm.all (ren (up Nat.succ) (neg (gg a)))) (.tail _ (.head _)))
        rw [inst0_shift] at h
        exact h) (.impE (ha.1 ua _) (.hyp (.head _)))))),
     fun da Γ => .impI (.impI (.impE (.hyp (.tail _ (.head _))) (.allI (.impI (.impE (.impE (ha.2 da _) (.hyp (.head _)))
      (.impI (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.exI 0 (by
        show Pf _ (inst 0 (ren (up Nat.succ) a))
        rw [inst0_shift]
        exact .hyp (.head _))))))))))⟩

theorem up_gg {a : Fm} (hu : (UD a).1) {Γ : List Fm} (d : Pf Γ a) : Pf Γ (gg a) := .impE ((ud a).1 hu Γ) d

theorem ud_pair : (UD pairW).1 := ⟨trivial, trivial⟩
theorem ud_union : (UD unionW).1 := ⟨trivial, trivial, trivial⟩
theorem ud_wpow : (UD wpowAx).1 := ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩
theorem ud_inf : (UD infW).1 := by
  repeat (first | exact trivial | constructor)

end DN

end Found

#print axioms Found.DN.ud
#print axioms Found.DN.up_gg
#print axioms Found.DN.ud_pair
#print axioms Found.DN.ud_union
#print axioms Found.DN.ud_wpow
#print axioms Found.DN.ud_inf
