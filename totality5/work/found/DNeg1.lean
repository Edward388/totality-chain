/-
  T89 (Friedman), part 1. found/DNeg1 — the Gödel–Gentzen negative
  translation for first-order logic: atoms are double negated, ∨ and ∃ are
  replaced by ¬(¬a ∧ ¬b) and ¬∀¬. Translated formulas are stable
  (¬¬a* → a* is intuitionistically derivable); the translation commutes with
  renaming; intuitionistic derivations translate to intuitionistic
  derivations; translated excluded-middle closures are derivable. Hence a
  classical derivation from a theory T gives an intuitionistic derivation of
  the translation from any hypotheses that derive the translated axioms of T.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.FOClassicalT

namespace Found

namespace DN

open FO FOCT

def neg (a : Fm) : Fm := .imp a .bot

/-- the Gödel–Gentzen translation -/
def gg : Fm → Fm
  | .atom r l => neg (neg (.atom r l))
  | .bot => .bot
  | .conj a b => .conj (gg a) (gg b)
  | .disj a b => neg (.conj (neg (gg a)) (neg (gg b)))
  | .imp a b => .imp (gg a) (gg b)
  | .all a => .all (gg a)
  | .ex a => neg (.all (neg (gg a)))

def ggL : List Fm → List Fm
  | [] => []
  | a :: l => gg a :: ggL l

theorem ren_gg : (a : Fm) → (ρ : Nat → Nat) → ren ρ (gg a) = gg (ren ρ a)
  | .atom _ _, _ => rfl
  | .bot, _ => rfl
  | .conj a b, ρ => by show Fm.conj _ _ = Fm.conj _ _; rw [ren_gg a ρ, ren_gg b ρ]
  | .disj a b, ρ => by
      show Fm.imp (Fm.conj (Fm.imp (ren ρ (gg a)) .bot) (Fm.imp (ren ρ (gg b)) .bot)) .bot = _
      rw [ren_gg a ρ, ren_gg b ρ]; rfl
  | .imp a b, ρ => by show Fm.imp _ _ = Fm.imp _ _; rw [ren_gg a ρ, ren_gg b ρ]
  | .all a, ρ => by show Fm.all _ = Fm.all _; rw [ren_gg a (up ρ)]
  | .ex a, ρ => by
      show Fm.imp (Fm.all (Fm.imp (ren (up ρ) (gg a)) .bot)) .bot = _
      rw [ren_gg a (up ρ)]; rfl

theorem inst_gg (y : Nat) (a : Fm) : inst y (gg a) = gg (inst y a) := ren_gg a _
theorem shift_gg (a : Fm) : shift (gg a) = gg (shift a) := ren_gg a _

theorem ggL_sh : (Γ : List Fm) → ggL (sh Γ) = sh (ggL Γ)
  | [] => rfl
  | a :: Γ => by
      show gg (shift a) :: ggL (sh Γ) = shift (gg a) :: sh (ggL Γ)
      rw [shift_gg, ggL_sh Γ]

theorem mem_ggL {a : Fm} : (Γ : List Fm) → a ∈ Γ → gg a ∈ ggL Γ
  | _ :: _, .head _ => .head _
  | _ :: Γ, .tail _ m => .tail _ (mem_ggL Γ m)

theorem ggL_app : (A B : List Fm) → ggL (A ++ B) = ggL A ++ ggL B
  | [], _ => rfl
  | a :: A, B => by show gg a :: ggL (A ++ B) = gg a :: (ggL A ++ ggL B); rw [ggL_app A B]

theorem sub_cons2 (x y : Fm) (Γ : List Fm) : Sub (x :: Γ) (x :: y :: Γ) := fun a m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (.tail _ m')

theorem sub_tl1 (y : Fm) (Γ : List Fm) : Sub Γ (y :: Γ) := fun _ m => .tail _ m

/-- translated formulas are stable -/
theorem stab : (a : Fm) → (Γ : List Fm) → Pf Γ (.imp (neg (neg (gg a))) (gg a))
  | .atom _ _, _ => .impI (.impI (.impE (.hyp (.tail _ (.head _)))
      (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))))
  | .bot, _ => .impI (.impE (.hyp (.head _)) (.impI (.hyp (.head _))))
  | .conj a b, Γ => .impI (.conjI
      (.impE (stab a _) (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.tail _ (.head _)))
        (.conjL (.hyp (.head _))))))))
      (.impE (stab b _) (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.tail _ (.head _)))
        (.conjR (.hyp (.head _)))))))))
  | .disj _ _, _ => .impI (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))))
  | .imp a b, _ => .impI (.impI (.impE (stab b _) (.impI (.impE (.hyp (.tail _ (.tail _ (.head _))))
      (.impI (.impE (.hyp (.tail _ (.head _))) (.impE (.hyp (.head _)) (.hyp (.tail _ (.tail _ (.head _)))))))))))
  | .all a, Γ => .impI (.allI (.impE (stab a _) (.impI (.impE (.hyp (.tail _ (.head _)))
      (.impI (.impE (.hyp (.tail _ (.head _))) (by
        have h := Pf.allE (Γ := Fm.all (ren (up Nat.succ) (gg a)) :: neg (gg a) ::
          shift (neg (neg (Fm.all (gg a)))) :: sh Γ) 0 (Pf.hyp (.head _))
        rw [inst0_shift] at h
        exact h)))))))
  | .ex _, _ => .impI (.impI (.impE (.hyp (.tail _ (.head _))) (.impI (.impE (.hyp (.head _)) (.hyp (.tail _ (.head _)))))))

/-- intuitionistic derivations translate -/
theorem gg_pf {Γ : List Fm} {φ : Fm} (d : Pf Γ φ) : Pf (ggL Γ) (gg φ) := by
  induction d with
  | hyp m => exact .hyp (mem_ggL _ m)
  | botE _ ih => exact .botE ih
  | conjI _ _ iha ihb => exact .conjI iha ihb
  | conjL _ ih => exact .conjL ih
  | conjR _ ih => exact .conjR ih
  | disjL _ ih => exact .impI (.impE (.conjL (.hyp (.head _))) (weaken ih (sub_tl1 _ _)))
  | disjR _ ih => exact .impI (.impE (.conjR (.hyp (.head _))) (weaken ih (sub_tl1 _ _)))
  | @disjE Γ a b c _ _ _ ih ih1 ih2 =>
    exact .impE (stab c _) (.impI (.impE (weaken ih (sub_tl1 _ _)) (.conjI
      (.impI (.impE (.hyp (.tail _ (.head _))) (weaken ih1 (sub_cons2 _ _ _))))
      (.impI (.impE (.hyp (.tail _ (.head _))) (weaken ih2 (sub_cons2 _ _ _)))))))
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | @allI Γ a _ ih =>
    rw [ggL_sh] at ih
    exact .allI ih
  | @allE Γ a y _ ih =>
    rw [← inst_gg]
    exact .allE y ih
  | @exI Γ a y _ ih =>
    rw [← inst_gg] at ih
    exact .impI (.impE (.allE y (.hyp (.head _))) (weaken ih (sub_tl1 _ _)))
  | @exE Γ a c _ _ ih1 ih2 =>
    have h2 : Pf (gg a :: sh (ggL Γ)) (shift (gg c)) := by
      have h : Pf (gg a :: ggL (sh Γ)) (gg (shift c)) := ih2
      rw [ggL_sh, ← shift_gg] at h
      exact h
    exact .impE (stab c _) (.impI (.impE (weaken ih1 (sub_tl1 _ _))
      (.allI (.impI (.impE (.hyp (.tail _ (.head _))) (weaken h2 (sub_cons2 _ _ _)))))))

def clo : Nat → Fm → Fm
  | 0, a => a
  | j + 1, a => .all (clo j a)

theorem gg_clo : (j : Nat) → (a : Fm) → gg (FOCT.clo j a) = clo j (gg a)
  | 0, _ => rfl
  | j + 1, a => congrArg Fm.all (gg_clo j a)

/-- translated excluded middle and its closures are derivable -/
theorem gg_lem (a : Fm) (Γ : List Fm) : Pf Γ (gg (FOCT.lemF a)) :=
  .impI (.impE (.conjR (.hyp (.head _))) (.conjL (.hyp (.head _))))

theorem clo_pf {a : Fm} (h : ∀ Γ, Pf Γ a) : (j : Nat) → ∀ Γ, Pf Γ (clo j a)
  | 0, Γ => h Γ
  | j + 1, Γ => .allI (clo_pf h j (sh Γ))

/-- discharging derivable hypotheses -/
theorem cut_list {E : List Fm} : (D : List Fm) → (∀ δ, δ ∈ D → Pf E δ) → ∀ {c : Fm}, Pf (D ++ E) c → Pf E c
  | [], _, _, d => d
  | δ :: D, h, _, d => .impE (cut_list D (fun x m => h x (.tail _ m)) (.impI d)) (h δ (.head _))

/-- classical derivations from a theory give intuitionistic derivations of the translation -/
theorem gg_sound {T : Fm → Prop} {S : List Fm} {φ : Fm} (h : PC T S φ) (E : List Fm)
    (hT : ∀ b σ j, T b → Pf (E ++ ggL S) (clo j (gg (ren σ b)))) : Pf (E ++ ggL S) (gg φ) :=
  match h with
  | ⟨Δ, cΔ, d⟩ =>
    have d' : Pf (ggL Δ ++ (E ++ ggL S)) (gg φ) := weaken (by have := gg_pf d; rw [ggL_app] at this; exact this)
      (fun x m => (mem_app_inv' _ _ m).elim (fun m1 => mem_app_l' _ _ m1)
        (fun m2 => mem_app_r' _ _ (mem_app_r' _ _ m2)))
    cut_list (ggL Δ) (fun δ m => by
      have aux : ∀ (L : List Fm), (∀ x, x ∈ L → InT T x) → δ ∈ ggL L → Pf (E ++ ggL S) δ := by
        intro L
        induction L with
        | nil => intro _ m; exact nomatch m
        | cons x L ih =>
          intro hL m
          cases m with
          | head =>
            match hL x (.head _) with
            | ⟨j, a, ha, e⟩ =>
              rw [e, gg_clo]
              exact ha.elim (fun ⟨b, eb⟩ => by rw [eb]; exact clo_pf (fun Γ => gg_lem b Γ) j _)
                (fun ⟨b, σ, hb, eb⟩ => by rw [eb]; exact hT b σ j hb)
          | tail _ m' => exact ih (fun y my => hL y (.tail _ my)) m'
      exact aux Δ cΔ m) d'

end DN

end Found

#print axioms Found.DN.ren_gg
#print axioms Found.DN.inst_gg
#print axioms Found.DN.shift_gg
#print axioms Found.DN.ggL_sh
#print axioms Found.DN.mem_ggL
#print axioms Found.DN.ggL_app
#print axioms Found.DN.stab
#print axioms Found.DN.gg_pf
#print axioms Found.DN.gg_clo
#print axioms Found.DN.gg_lem
#print axioms Found.DN.clo_pf
#print axioms Found.DN.cut_list
#print axioms Found.DN.gg_sound
#print axioms Found.DN.sub_cons2
#print axioms Found.DN.sub_tl1
