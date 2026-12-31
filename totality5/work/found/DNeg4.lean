/-
  T89 (Friedman), part 4. found/DNeg4 — the translations of the schemes of
  IZF∖Ext. A relation TT m a b between a formula a and a partial
  translation b (translated outside, with stable "holes" kept equal) in
  three modes: U (⊢ a → b), D (⊢ b → ¬¬a), E (⊢ b → a). Atoms are U and D,
  ∀ is U and E, ∃ is U and D, implications switch mode in the antecedent.
  Targets are stable. The separation, ∈-induction and collection schemes
  for a translated formula imply the translations of the schemes (the
  collection hypothesis ∃y φ* sits in D-mode).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.DNeg3

namespace Found

namespace DN

open FO FOCT NBGc

inductive Md where
  | U | D | E

def Stab (s : Fm) : Prop := ∀ Γ, Pf Γ (.imp (neg (neg s)) s)

inductive TT : Md → Fm → Fm → Prop where
  | atomU (r : Nat) (l : List Nat) : TT .U (.atom r l) (neg (neg (.atom r l)))
  | atomD (r : Nat) (l : List Nat) : TT .D (.atom r l) (neg (neg (.atom r l)))
  | bot (m : Md) : TT m .bot .bot
  | hole (m : Md) (s : Fm) : Stab s → TT m s s
  | conj (m : Md) {a a' b b' : Fm} : TT m a a' → TT m b b' → TT m (.conj a b) (.conj a' b')
  | disj {a a' b b' : Fm} : TT .U a a' → TT .U b b' → TT .U (.disj a b) (neg (.conj (neg a') (neg b')))
  | impU {a a' b b' : Fm} : TT .D a a' → TT .U b b' → TT .U (.imp a b) (.imp a' b')
  | impD {a a' b b' : Fm} : TT .U a a' → TT .D b b' → TT .D (.imp a b) (.imp a' b')
  | impE {a a' b b' : Fm} : TT .U a a' → TT .E b b' → TT .E (.imp a b) (.imp a' b')
  | allU {a a' : Fm} : TT .U a a' → TT .U (.all a) (.all a')
  | allE {a a' : Fm} : TT .E a a' → TT .E (.all a) (.all a')
  | exU {a a' : Fm} : TT .U a a' → TT .U (.ex a) (neg (.all (neg a')))
  | exD {a a' : Fm} : TT .D a a' → TT .D (.ex a) (neg (.all (neg a')))
  | eD {a a' : Fm} : TT .E a a' → TT .D a a'

def Concl : Md → Fm → Fm → Prop
  | .U, a, b => ∀ Γ, Pf Γ (.imp a b)
  | .D, a, b => ∀ Γ, Pf Γ (.imp b (neg (neg a)))
  | .E, a, b => ∀ Γ, Pf Γ (.imp b a)

/-! ## stability -/

theorem st_atom (r : Nat) (l : List Nat) : Stab (neg (neg (.atom r l))) := fun _ =>
  .impI (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))))

theorem st_bot : Stab .bot := fun _ => .impI (.impE (.hyp (.head _)) (.impI (.hyp (.head _))))

theorem st_neg (x : Fm) : Stab (neg x) := fun _ =>
  .impI (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))))

theorem st_conj {a b : Fm} (sa : Stab a) (sb : Stab b) : Stab (.conj a b) := fun _ => .impI (.conjI
  (.impE (sa _) (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.tail _ (.head _)))
    (.conjL (.hyp (.head _))))))))
  (.impE (sb _) (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.tail _ (.head _)))
    (.conjR (.hyp (.head _)))))))))

theorem st_imp (a : Fm) {b : Fm} (sb : Stab b) : Stab (.imp a b) := fun _ =>
  .impI (.impI (.impE (sb _) (.impI (.impE (.hyp (.tail _ (.tail _ (.head _))))
    (.impI (.impE (.hyp (.tail _ (.head _))) (.impE (.hyp (.head _)) (.hyp (.tail _ (.tail _ (.head _)))))))))))

theorem st_all {a : Fm} (sa : Stab a) : Stab (.all a) := fun Γ =>
  .impI (.allI (.impE (sa _) (.impI (.impE (.hyp (.tail _ (.head _)))
    (.impI (.impE (.hyp (.tail _ (.head _))) (by
      have h := Pf.allE (Γ := Fm.all (ren (up Nat.succ) a) :: neg a ::
        shift (neg (neg (Fm.all a))) :: sh Γ) 0 (Pf.hyp (.head _))
      rw [inst0_shift] at h
      exact h)))))))

theorem tstab {m : Md} {a b : Fm} (h : TT m a b) : Stab b := by
  induction h with
  | atomU r l => exact st_atom r l
  | atomD r l => exact st_atom r l
  | bot _ => exact st_bot
  | hole _ _ hs => exact hs
  | conj _ _ _ iha ihb => exact st_conj iha ihb
  | disj _ _ _ _ => exact st_neg _
  | impU _ _ _ ihb => exact st_imp _ ihb
  | impD _ _ _ ihb => exact st_imp _ ihb
  | impE _ _ _ ihb => exact st_imp _ ihb
  | allU _ ih => exact st_all ih
  | allE _ ih => exact st_all ih
  | exU _ _ => exact st_neg _
  | exD _ _ => exact st_neg _
  | eD _ ih => exact ih

/-! ## soundness of the three modes -/

theorem tt_sound {m : Md} {a b : Fm} (h : TT m a b) : Concl m a b := by
  induction h with
  | atomU _ _ => exact fun _ => .impI (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))
  | atomD _ _ => exact fun _ => .impI (.hyp (.head _))
  | bot m =>
    cases m with
    | U => exact fun _ => .impI (.hyp (.head _))
    | D => exact fun _ => .impI (.botE (.hyp (.head _)))
    | E => exact fun _ => .impI (.hyp (.head _))
  | hole m _ _ =>
    cases m with
    | U => exact fun _ => .impI (.hyp (.head _))
    | D => exact fun _ => .impI (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))
    | E => exact fun _ => .impI (.hyp (.head _))
  | conj m _ _ iha ihb =>
    cases m with
    | U => exact fun _ => .impI (.conjI (.impE (iha _) (.conjL (.hyp (.head _)))) (.impE (ihb _) (.conjR (.hyp (.head _)))))
    | D => exact fun _ => .impI (.impI (.impE (.impE (iha _) (.conjL (.hyp (.tail _ (.head _)))))
      (.impI (.impE (.impE (ihb _) (.conjR (.hyp (.tail _ (.tail _ (.head _))))))
        (.impI (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.conjI (.hyp (.tail _ (.head _))) (.hyp (.head _)))))))))
    | E => exact fun _ => .impI (.conjI (.impE (iha _) (.conjL (.hyp (.head _)))) (.impE (ihb _) (.conjR (.hyp (.head _)))))
  | disj _ _ iha ihb =>
    exact fun _ => .impI (.impI (.disjE (.hyp (.tail _ (.head _)))
      (.impE (.conjL (.hyp (.tail _ (.head _)))) (.impE (iha _) (.hyp (.head _))))
      (.impE (.conjR (.hyp (.tail _ (.head _)))) (.impE (ihb _) (.hyp (.head _))))))
  | impU _ hb iha ihb =>
    exact fun _ => .impI (.impI (.impE (tstab hb _) (.impI (.impE (.impE (iha _) (.hyp (.tail _ (.head _))))
      (.impI (.impE (.hyp (.tail _ (.head _))) (.impE (ihb _)
        (.impE (.hyp (.tail _ (.tail _ (.tail _ (.head _))))) (.hyp (.head _))))))))))
  | @impD a a' b b' _ _ iha ihb =>
    exact fun Γ =>
      have na : Pf (neg (Fm.imp a b) :: Fm.imp a' b' :: Γ) (neg a) :=
        .impI (.impE (.impE (ihb _) (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.impE (iha _) (.hyp (.head _)))))
          (.impI (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.impI (.hyp (.tail _ (.head _)))))))
      .impI (.impI (.impE (.hyp (.head _)) (.impI (.botE (.impE (weaken na (sub_tl1 _ _)) (.hyp (.head _)))))))
  | impE _ _ iha ihb =>
    exact fun _ => .impI (.impI (.impE (ihb _) (.impE (.hyp (.tail _ (.head _))) (.impE (iha _) (.hyp (.head _))))))
  | @allU a a' _ ih =>
    exact fun Γ => .impI (.allI (.impE (ih _) (by
        have h := Pf.allE (Γ := sh (Fm.all a :: Γ)) 0 (Pf.hyp (a := Fm.all (ren (up Nat.succ) a)) (.head _))
        rw [inst0_shift] at h
        exact h)))
  | @allE a a' _ ih =>
    exact fun Γ => .impI (.allI (.impE (ih _) (by
        have h := Pf.allE (Γ := sh (Fm.all a' :: Γ)) 0 (Pf.hyp (a := Fm.all (ren (up Nat.succ) a')) (.head _))
        rw [inst0_shift] at h
        exact h)))
  | @exU a a' _ ih =>
    exact fun Γ => .impI (.impI (.exE (.hyp (.tail _ (.head _))) (.impE (by
        have h := Pf.allE (Γ := a :: sh (Fm.all (neg a') :: Fm.ex a :: Γ)) 0
          (Pf.hyp (a := Fm.all (ren (up Nat.succ) (neg a'))) (.tail _ (.head _)))
        rw [inst0_shift] at h
        exact h) (.impE (ih _) (.hyp (.head _))))))
  | @exD a a' _ ih =>
    exact fun _ => .impI (.impI (.impE (.hyp (.tail _ (.head _))) (.allI (.impI (.impE (.impE (ih _) (.hyp (.head _)))
      (.impI (.impE (.hyp (.tail _ (.tail _ (.head _)))) (.exI 0 (by
        show Pf _ (inst 0 (ren (up Nat.succ) a))
        rw [inst0_shift]
        exact .hyp (.head _))))))))))
  | eD _ ih =>
    exact fun _ => .impI (.impI (.impE (.hyp (.head _)) (.impE (ih _) (.hyp (.tail _ (.head _))))))

/-! ## the schemes -/

theorem l0_gg : (a : Fm) → L0 a → L0 (gg a)
  | .atom _ _, h => ⟨⟨h, trivial⟩, trivial⟩
  | .bot, _ => trivial
  | .conj a b, h => ⟨l0_gg a h.1, l0_gg b h.2⟩
  | .disj a b, h => ⟨⟨⟨l0_gg a h.1, trivial⟩, ⟨l0_gg b h.2, trivial⟩⟩, trivial⟩
  | .imp a b, h => ⟨l0_gg a h.1, l0_gg b h.2⟩
  | .all a, h => l0_gg a h
  | .ex a, h => ⟨⟨l0_gg a h, trivial⟩, trivial⟩

theorem stab_ren (k j : Nat) (θ : Fm) : Stab (gg (ren (keep k j) θ)) := fun Γ => stab _ Γ

theorem sep_gg (θ : Fm) : ∀ Γ, Pf Γ (.imp (sepAx (gg θ)) (gg (sepAx θ))) := by
  have e : ren (keep 1 2) (gg θ) = gg (ren (keep 1 2) θ) := ren_gg θ _
  unfold sepAx
  rw [e]
  have hs := stab_ren 1 2 θ
  exact tt_sound (m := .U) (.allU (.exU (.allU (.conj .U
    (.impU (.atomD 0 _) (.conj .U (.atomU 0 _) (.hole .U _ hs)))
    (.impU (.conj .D (.atomD 0 _) (.hole .D _ hs)) (.atomU 0 _))))))

theorem ind_gg (θ : Fm) : ∀ Γ, Pf Γ (.imp (indAx (gg θ)) (gg (indAx θ))) := by
  have e : ren (keep 1 1) (gg θ) = gg (ren (keep 1 1) θ) := ren_gg θ _
  unfold indAx
  rw [e]
  have hs := stab_ren 1 1 θ
  have h0 : Stab (gg θ) := fun Γ => stab θ Γ
  exact tt_sound (m := .U) (.impU (.eD (.allE (.impE (.allU (.impU (.atomD 0 _) (.hole .U _ hs))) (.hole .E _ h0))))
    (.allU (.hole .U _ h0)))

theorem coll_gg (θ : Fm) : ∀ Γ, Pf Γ (.imp (collAx (gg θ)) (gg (collAx θ))) := by
  have e : ren (keep 2 2) (gg θ) = gg (ren (keep 2 2) θ) := ren_gg θ _
  unfold collAx
  rw [e]
  have hs := stab_ren 2 2 θ
  exact tt_sound (m := .U) (.allU (.exU (.allU (.impU (.atomD 0 _)
    (.impU (.exD (.hole .D _ hs)) (.exU (.conj .U (.atomU 0 _) (.hole .U _ hs))))))))

/-- every axiom of IZF∖Ext implies the translation of the corresponding axiom -/
theorem ax_gg {b : Fm} (hb : ZFE b) : ∃ b', ZFE b' ∧ ∀ Γ, Pf Γ (.imp b' (gg b)) :=
  match hb with
  | .inl ⟨θ, hl, e⟩ => ⟨indAx (gg θ), .inl ⟨gg θ, l0_gg θ hl, rfl⟩, by rw [e]; exact ind_gg θ⟩
  | .inr (.inl ⟨θ, hl, e⟩) => ⟨sepAx (gg θ), .inr (.inl ⟨gg θ, l0_gg θ hl, rfl⟩), by rw [e]; exact sep_gg θ⟩
  | .inr (.inr (.inl ⟨θ, hl, e⟩)) => ⟨collAx (gg θ), .inr (.inr (.inl ⟨gg θ, l0_gg θ hl, rfl⟩)), by rw [e]; exact coll_gg θ⟩
  | .inr (.inr (.inr (.inl e))) => ⟨b, hb, fun Γ => by rw [e]; exact (ud pairW).1 ud_pair Γ⟩
  | .inr (.inr (.inr (.inr (.inl e)))) => ⟨b, hb, fun Γ => by rw [e]; exact (ud unionW).1 ud_union Γ⟩
  | .inr (.inr (.inr (.inr (.inr (.inl e))))) => ⟨b, hb, fun Γ => by rw [e]; exact (ud wpowAx).1 ud_wpow Γ⟩
  | .inr (.inr (.inr (.inr (.inr (.inr e))))) => ⟨b, hb, fun Γ => by rw [e]; exact (ud infW).1 ud_inf Γ⟩

end DN

end Found

#print axioms Found.DN.tstab
#print axioms Found.DN.tt_sound
#print axioms Found.DN.l0_gg
#print axioms Found.DN.stab_ren
#print axioms Found.DN.sep_gg
#print axioms Found.DN.ind_gg
#print axioms Found.DN.coll_gg
#print axioms Found.DN.ax_gg
#print axioms Found.DN.st_atom
#print axioms Found.DN.st_bot
#print axioms Found.DN.st_neg
#print axioms Found.DN.st_conj
#print axioms Found.DN.st_imp
#print axioms Found.DN.st_all
