/-
  T178, realization, part 1. found/Realz1 — classical S4 and its cut-free
  sequent calculus:
  * modal formulas (atoms, ⊥, →, □) and the Hilbert system S4 (K, S, double
    negation, K□, T, 4, modus ponens, necessitation);
  * a Kleene-style sequent calculus G (principal formulas kept, contexts as
    lists read as sets): atomic axioms, ⊥L, →L, →R, □L, □R with premise
    □Γ ⇒ A;
  * weakening, identity, and cut admissibility (by induction on the cut
    formula and the two derivations);
  * every S4 theorem has a cut-free derivation.

  Lean 4 core only, hand-written proofs, no axioms.
-/

namespace Found

namespace RZ

inductive MF where
  | atom : Nat → MF
  | bot : MF
  | imp : MF → MF → MF
  | box : MF → MF

/-- classical S4 -/
inductive HS4 : MF → Prop where
  | k (a b : MF) : HS4 (.imp a (.imp b a))
  | s (a b c : MF) : HS4 (.imp (.imp a (.imp b c)) (.imp (.imp a b) (.imp a c)))
  | dne (a : MF) : HS4 (.imp (.imp (.imp a .bot) .bot) a)
  | kb (a b : MF) : HS4 (.imp (.box (.imp a b)) (.imp (.box a) (.box b)))
  | t (a : MF) : HS4 (.imp (.box a) a)
  | four (a : MF) : HS4 (.imp (.box a) (.box (.box a)))
  | mp {a b : MF} : HS4 (.imp a b) → HS4 a → HS4 b
  | nec {a : MF} : HS4 a → HS4 (.box a)

/-- the boxed formulas of a context -/
def bx : List MF → List MF
  | [] => []
  | .atom _ :: l => bx l
  | .bot :: l => bx l
  | .imp _ _ :: l => bx l
  | .box a :: l => .box a :: bx l

/-- the cut-free sequent calculus -/
inductive G : List MF → List MF → Prop where
  | ax {Γ Δ : List MF} {n : Nat} : .atom n ∈ Γ → .atom n ∈ Δ → G Γ Δ
  | botL {Γ Δ : List MF} : .bot ∈ Γ → G Γ Δ
  | impL {Γ Δ : List MF} {a b : MF} : .imp a b ∈ Γ → G Γ (a :: Δ) → G (b :: Γ) Δ → G Γ Δ
  | impR {Γ Δ : List MF} {a b : MF} : .imp a b ∈ Δ → G (a :: Γ) (b :: Δ) → G Γ Δ
  | boxL {Γ Δ : List MF} {a : MF} : .box a ∈ Γ → G (a :: Γ) Δ → G Γ Δ
  | boxR {Γ Δ : List MF} {a : MF} : .box a ∈ Δ → G (bx Γ) [a] → G Γ Δ

def Sub (A B : List MF) : Prop := ∀ x, x ∈ A → x ∈ B

theorem sub_refl (A : List MF) : Sub A A := fun _ m => m
theorem sub_cons (x : MF) {A B : List MF} (h : Sub A B) : Sub (x :: A) (x :: B) := fun _ m => by
  cases m with
  | head => exact .head _
  | tail _ m' => exact .tail _ (h _ m')
theorem sub_tl (x : MF) (A : List MF) : Sub A (x :: A) := fun _ m => .tail _ m
theorem sub_trans {A B C : List MF} (h1 : Sub A B) (h2 : Sub B C) : Sub A C := fun _ m => h2 _ (h1 _ m)
theorem sub_cons_of {x : MF} {A B : List MF} (hx : x ∈ B) (h : Sub A B) : Sub (x :: A) B := fun _ m => by
  cases m with
  | head => exact hx
  | tail _ m' => exact h _ m'

theorem mem_bx : (Γ : List MF) → {a : MF} → .box a ∈ Γ → .box a ∈ bx Γ
  | [], _, m => nomatch m
  | .atom _ :: l, _, m => by cases m with | tail _ m' => exact mem_bx l m'
  | .bot :: l, _, m => by cases m with | tail _ m' => exact mem_bx l m'
  | .imp _ _ :: l, _, m => by cases m with | tail _ m' => exact mem_bx l m'
  | .box b :: l, _, m => by
    cases m with
    | head => exact .head _
    | tail _ m' => exact .tail _ (mem_bx l m')

/-- members of bx Γ are boxed members of Γ -/
theorem bx_mem : (Γ : List MF) → {x : MF} → x ∈ bx Γ → x ∈ Γ ∧ ∃ a, x = .box a
  | [], _, m => nomatch m
  | .atom _ :: l, _, m => match bx_mem l m with | ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩
  | .bot :: l, _, m => match bx_mem l m with | ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩
  | .imp _ _ :: l, _, m => match bx_mem l m with | ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩
  | .box b :: l, _, m => by
    cases m with
    | head => exact ⟨.head _, b, rfl⟩
    | tail _ m' => exact match bx_mem l m' with | ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩

theorem sub_bx {Γ Γ' : List MF} (h : Sub Γ Γ') : Sub (bx Γ) (bx Γ') := fun _ m =>
  match bx_mem Γ m with
  | ⟨h1, a, e⟩ => by subst e; exact mem_bx Γ' (h _ h1)

theorem bx_sub (Γ : List MF) : Sub (bx Γ) Γ := fun _ m => (bx_mem Γ m).1

theorem bx_bx (Γ : List MF) : Sub (bx Γ) (bx (bx Γ)) := fun _ m =>
  match bx_mem Γ m with
  | ⟨_, a, e⟩ => by subst e; exact mem_bx (bx Γ) m

/-- weakening -/
theorem weak {Γ Δ : List MF} (d : G Γ Δ) : ∀ {Γ' Δ' : List MF}, Sub Γ Γ' → Sub Δ Δ' → G Γ' Δ' := by
  induction d with
  | ax h1 h2 => exact fun s1 s2 => .ax (s1 _ h1) (s2 _ h2)
  | botL h => exact fun s1 _ => .botL (s1 _ h)
  | impL h _ _ ih1 ih2 => exact fun s1 s2 => .impL (s1 _ h) (ih1 s1 (sub_cons _ s2)) (ih2 (sub_cons _ s1) s2)
  | impR h _ ih => exact fun s1 s2 => .impR (s2 _ h) (ih (sub_cons _ s1) (sub_cons _ s2))
  | boxL h _ ih => exact fun s1 s2 => .boxL (s1 _ h) (ih (sub_cons _ s1) s2)
  | boxR h _ ih => exact fun s1 s2 => .boxR (s2 _ h) (ih (sub_bx s1) (sub_refl _))

theorem sub_nil (A : List MF) : Sub [] A := fun _ m => nomatch m

theorem mem_inv {x y : MF} {l : List MF} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact .inl rfl
  | tail _ m => exact .inr m

/-- identity for every formula -/
theorem idt : (a : MF) → ∀ Γ Δ : List MF, G (a :: Γ) (a :: Δ)
  | .atom _, _, _ => .ax (.head _) (.head _)
  | .bot, _, _ => .botL (.head _)
  | .imp a b, _, _ => .impR (.head _) (.impL (.tail _ (.head _)) (idt a _ _) (idt b _ _))
  | .box a, Γ, _ => .boxR (.head _) (.boxL (.head _) (idt a (.box a :: bx Γ) []))

theorem idm {a : MF} {Γ Δ : List MF} (h1 : a ∈ Γ) (h2 : a ∈ Δ) : G Γ Δ :=
  weak (idt a [] []) (sub_cons_of h1 (sub_nil _)) (sub_cons_of h2 (sub_nil _))

/-! ## cut admissibility -/

def CutF (A : MF) : Prop := ∀ {Γ Δ : List MF}, G Γ (A :: Δ) → G (A :: Γ) Δ → G Γ Δ

theorem Rimp {a b : MF} (ca : CutF a) (cb : CutF b) {Γ'' Δ1 : List MF} (d : G Γ'' Δ1) :
    ∀ {Γ1 : List MF}, Sub Γ'' (.imp a b :: Γ1) → G (a :: Γ1) (b :: Δ1) → G Γ1 Δ1 := by
  induction d with
  | ax h1 h2 => exact fun s _ => match mem_inv (s _ h1) with
    | .inl e => MF.noConfusion e
    | .inr m => .ax m h2
  | botL h => exact fun s _ => match mem_inv (s _ h) with
    | .inl e => MF.noConfusion e
    | .inr m => .botL m
  | @impL Γ'' Δ1 c d' h _ _ ih1 ih2 =>
    intro Γ1 s f
    have r1 : G Γ1 (c :: Δ1) := ih1 s (weak f (sub_refl _) (sub_cons _ (sub_tl _ _)))
    have r2 : G (d' :: Γ1) Δ1 := ih2 (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
      (weak f (sub_cons _ (sub_tl _ _)) (sub_refl _))
    exact match mem_inv (s _ h) with
    | .inl e => by
      injection e with e1 e2
      subst e1; subst e2
      exact ca r1 (cb (weak f (sub_refl _) (sub_cons _ (sub_refl _)))
        (weak r2 (sub_cons _ (sub_tl _ _)) (sub_refl _)))
    | .inr m => .impL m r1 r2
  | @impR Γ'' Δ1 c d' h _ ih =>
    intro Γ1 s f
    exact .impR h (ih (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
      (weak f (sub_cons _ (sub_tl _ _)) (sub_cons _ (sub_tl _ _))))
  | @boxL Γ'' Δ1 c h _ ih =>
    intro Γ1 s f
    exact match mem_inv (s _ h) with
    | .inl e => MF.noConfusion e
    | .inr m => .boxL m (ih (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
        (weak f (sub_cons _ (sub_tl _ _)) (sub_refl _)))
  | boxR h d' _ =>
    intro Γ1 s _
    have q : Sub (bx _) (bx (MF.imp a b :: Γ1)) := sub_bx s
    exact .boxR h (weak d' q (sub_refl _))

theorem Rbox {a : MF} (ca : CutF a) {Γ'' Δ1 : List MF} (d : G Γ'' Δ1) :
    ∀ {Γ1 : List MF}, Sub Γ'' (.box a :: Γ1) → G (bx Γ1) [a] → G Γ1 Δ1 := by
  induction d with
  | ax h1 h2 => exact fun s _ => match mem_inv (s _ h1) with
    | .inl e => MF.noConfusion e
    | .inr m => .ax m h2
  | botL h => exact fun s _ => match mem_inv (s _ h) with
    | .inl e => MF.noConfusion e
    | .inr m => .botL m
  | @impL Γ'' Δ1 c d' h _ _ ih1 ih2 =>
    intro Γ1 s f
    exact match mem_inv (s _ h) with
    | .inl e => MF.noConfusion e
    | .inr m => .impL m (ih1 s f) (ih2 (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
        (weak f (sub_bx (sub_tl _ _)) (sub_refl _)))
  | @impR Γ'' Δ1 c d' h _ ih =>
    intro Γ1 s f
    exact .impR h (ih (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
      (weak f (sub_bx (sub_tl _ _)) (sub_refl _)))
  | @boxL Γ'' Δ1 c h _ ih =>
    intro Γ1 s f
    have r : G (c :: Γ1) Δ1 := ih (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
      (weak f (sub_bx (sub_tl _ _)) (sub_refl _))
    exact match mem_inv (s _ h) with
    | .inl e => by
      injection e with e1
      subst e1
      exact ca (weak f (bx_sub Γ1) (sub_cons_of (.head _) (sub_nil _))) r
    | .inr m => .boxL m r
  | boxR h _ ih =>
    intro Γ1 s f
    exact .boxR h (ih (sub_bx s) (weak f (bx_bx Γ1) (sub_refl _)))

theorem L1 {A : MF}
    (hI : ∀ c d : MF, MF.imp c d = A → ∀ {Γ Δ : List MF}, G (c :: Γ) (d :: Δ) → G (A :: Γ) Δ → G Γ Δ)
    (hB : ∀ c : MF, MF.box c = A → ∀ {Γ Δ : List MF}, G (bx Γ) [c] → G (A :: Γ) Δ → G Γ Δ)
    {Γ Δ' : List MF} (d : G Γ Δ') : ∀ {Δ : List MF}, Sub Δ' (A :: Δ) → G (A :: Γ) Δ → G Γ Δ := by
  induction d with
  | ax h1 h2 => exact fun s r => match mem_inv (s _ h2) with
    | .inl e => by subst e; exact weak r (sub_cons_of h1 (sub_refl _)) (sub_refl _)
    | .inr m => .ax h1 m
  | botL h => exact fun _ _ => .botL h
  | impL h _ _ ih1 ih2 =>
    exact fun s r => .impL h (ih1 (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
        (weak r (sub_refl _) (sub_tl _ _)))
      (ih2 s (weak r (sub_cons _ (sub_tl _ _)) (sub_refl _)))
  | @impR Γ Δ' c d' h _ ih =>
    intro Δ s r
    have p : G (c :: Γ) (d' :: Δ) := ih (sub_cons_of (.tail _ (.head _)) (sub_trans s (sub_cons _ (sub_tl _ _))))
      (weak r (sub_cons _ (sub_tl _ _)) (sub_tl _ _))
    exact match mem_inv (s _ h) with
    | .inl e => hI c d' e p r
    | .inr m => .impR m p
  | boxL h _ ih => exact fun s r => .boxL h (ih s (weak r (sub_cons _ (sub_tl _ _)) (sub_refl _)))
  | @boxR Γ Δ' c h d' _ =>
    intro Δ s r
    exact match mem_inv (s _ h) with
    | .inl e => hB c e d' r
    | .inr m => .boxR m d'

/-- cut is admissible -/
theorem cut : (A : MF) → CutF A
  | .atom _ => fun d1 d2 => L1 (fun _ _ e => MF.noConfusion e) (fun _ e => MF.noConfusion e) d1 (sub_refl _) d2
  | .bot => fun d1 d2 => L1 (fun _ _ e => MF.noConfusion e) (fun _ e => MF.noConfusion e) d1 (sub_refl _) d2
  | .imp a b => fun d1 d2 => L1
      (fun c d e _ _ p r => by
        cases e
        exact Rimp (cut a) (cut b) r (sub_refl _) p)
      (fun _ e => MF.noConfusion e) d1 (sub_refl _) d2
  | .box a => fun d1 d2 => L1 (fun _ _ e => MF.noConfusion e)
      (fun c e _ _ p r => by
        cases e
        exact Rbox (cut a) r (sub_refl _) p) d1 (sub_refl _) d2

/-! ## S4 theorems have cut-free derivations -/

theorem hs4_g {A : MF} (h : HS4 A) : G [] [A] := by
  induction h with
  | k a b => exact .impR (.head _) (.impR (.head _) (idm (.tail _ (.head _)) (.head _)))
  | s a b c =>
    exact .impR (.head _) (.impR (.head _) (.impR (.head _)
      (.impL (.tail _ (.tail _ (.head _))) (idm (.head _) (.head _))
        (.impL (.head _)
          (.impL (.tail _ (.tail _ (.head _))) (idm (.tail _ (.head _)) (.head _))
            (idm (.head _) (.head _)))
          (idm (.head _) (.head _))))))
  | dne a =>
    exact .impR (.head _) (.impL (.head _) (.impR (.head _) (idm (.head _) (.tail _ (.tail _ (.head _)))))
      (.botL (.head _)))
  | kb a b =>
    exact .impR (.head _) (.impR (.head _) (.boxR (.head _)
      (.boxL (.tail _ (.head _)) (.boxL (.tail _ (.head _))
        (.impL (.tail _ (.head _)) (idm (.head _) (.head _)) (idm (.head _) (.head _)))))))
  | t a => exact .impR (.head _) (.boxL (.head _) (idm (.head _) (.head _)))
  | four a => exact .impR (.head _) (.boxR (.head _) (.boxR (.head _) (.boxL (.head _) (idm (.head _) (.head _)))))
  | @mp a b _ _ ih1 ih2 =>
    have i1 : G [a] [b] := cut (.imp a b) (weak ih1 (sub_nil _) (sub_cons _ (sub_nil _)))
      (.impL (.head _) (idm (.tail _ (.head _)) (.head _)) (idm (.head _) (.head _)))
    exact cut a (weak ih2 (sub_refl _) (sub_cons _ (sub_nil _))) i1
  | nec _ ih => exact .boxR (.head _) ih

end RZ

end Found

#print axioms Found.RZ.weak
#print axioms Found.RZ.idt
#print axioms Found.RZ.Rimp
#print axioms Found.RZ.Rbox
#print axioms Found.RZ.L1
#print axioms Found.RZ.cut
#print axioms Found.RZ.hs4_g
#print axioms Found.RZ.sub_refl
#print axioms Found.RZ.sub_cons
#print axioms Found.RZ.sub_tl
#print axioms Found.RZ.sub_trans
#print axioms Found.RZ.sub_cons_of
#print axioms Found.RZ.mem_bx
#print axioms Found.RZ.bx_mem
#print axioms Found.RZ.sub_bx
#print axioms Found.RZ.bx_sub
#print axioms Found.RZ.bx_bx
#print axioms Found.RZ.sub_nil
#print axioms Found.RZ.mem_inv
#print axioms Found.RZ.idm
