/-
  T330 piece 3393. found/Pnp3393 -- chain 3, step 18t-11h-20s: the stacks met while folding the tokens of a formula.
  The token list of a formula ends with the tokens of its parts (tkA_app), and folding a list splits at an append
  (runSt_app). A prefix of A ++ B is a prefix of A or A followed by a prefix of B (pre_split). So, by induction on the
  formula, every stack met while folding a prefix of the tokens of f from a stack st is Y ++ st where every entry of Y is
  the value of a part of f: a subformula g (value semA g) or a tail l of an argument list (value semL l) (stack_pre,
  SubA/SubL; every part value is a part of itself, self_A).
    * AllP, allP_app, allP_mono, tkA_app, tkAL_app, runSt_app, pre_split, pre_one, SubA, SubL, self_A, self_L, gate_pre,
      stack_pre, stack_preL.
  CIC dependence: none.
-/
import found.Pnp3023
import found.Pnp2996
import found.Pnp3312
namespace Found.Pnp3393
set_option autoImplicit false
open Found.Pnp815 (AF AFL)
open Found.Pnp3023 (Alg tkA tkAL stepS runSt semA semL run_tkA run_tkAL)
open Found.Pnp3312 (app_nil')

/-- every entry satisfies P. -/
def AllP {V : Type} (P : V -> Prop) : List V -> Prop
  | [] => True
  | v :: l => P v /\ AllP P l

theorem allP_app {V : Type} (P : V -> Prop) : forall a b : List V, AllP P a -> AllP P b -> AllP P (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allP_app P a b ha.2 hb⟩

theorem allP_mono {V : Type} (P Q : V -> Prop) (h : forall v, P v -> Q v) : forall a : List V, AllP P a -> AllP Q a
  | [], _ => True.intro
  | _ :: a, ha => ⟨h _ ha.1, allP_mono P Q h a ha.2⟩

mutual
theorem tkA_app : forall (f : AF) (r : List (Nat × Nat)), tkA f r = tkA f [] ++ r
  | .var _, _ => rfl
  | .neg f, r => by
    show tkA f ((1, 0) :: r) = tkA f [(1, 0)] ++ r
    rw [tkA_app f ((1, 0) :: r), tkA_app f [(1, 0)], Found.Pnp2996.appG_assoc]; rfl
  | .andG l, r => by
    show tkAL l ((2, 0) :: r) = tkAL l [(2, 0)] ++ r
    rw [tkAL_app l ((2, 0) :: r), tkAL_app l [(2, 0)], Found.Pnp2996.appG_assoc]; rfl
  | .orG l, r => by
    show tkAL l ((3, 0) :: r) = tkAL l [(3, 0)] ++ r
    rw [tkAL_app l ((3, 0) :: r), tkAL_app l [(3, 0)], Found.Pnp2996.appG_assoc]; rfl
  | .modG m l, r => by
    show tkAL l ((4, m) :: r) = tkAL l [(4, m)] ++ r
    rw [tkAL_app l ((4, m) :: r), tkAL_app l [(4, m)], Found.Pnp2996.appG_assoc]; rfl
theorem tkAL_app : forall (l : AFL) (r : List (Nat × Nat)), tkAL l r = tkAL l [] ++ r
  | .nil, _ => rfl
  | .cons f l, r => by
    show tkAL l (tkA f ((6, 0) :: r)) = tkAL l (tkA f [(6, 0)]) ++ r
    rw [tkAL_app l (tkA f ((6, 0) :: r)), tkAL_app l (tkA f [(6, 0)]), tkA_app f ((6, 0) :: r), tkA_app f [(6, 0)],
      Found.Pnp2996.appG_assoc, Found.Pnp2996.appG_assoc]; rfl
end

theorem runSt_app {V : Type} (al : Alg V) : forall (a b : List (Nat × Nat)) (st : List V),
    runSt al st (a ++ b) = runSt al (runSt al st a) b
  | [], _, _ => rfl
  | t :: a, b, st => runSt_app al a b (stepS al st t)

/-- a prefix of A ++ B is a prefix of A, or A followed by a prefix of B. -/
theorem pre_split {A : Type} : forall (p q a b : List A), p ++ q = a ++ b ->
    (Exists fun q' => p ++ q' = a) \/ (Exists fun p' => p = a ++ p' /\ p' ++ q = b)
  | [], _, a, _, _ => Or.inl ⟨a, rfl⟩
  | x :: p, q, [], b, h => Or.inr ⟨x :: p, rfl, h⟩
  | x :: p, q, y :: a, b, h => by
    injection h with hxy ht
    cases hxy
    cases pre_split p q a b ht with
    | inl h1 =>
      have ⟨q', e⟩ := h1
      exact Or.inl ⟨q', congrArg (x :: ·) e⟩
    | inr h2 =>
      have ⟨p', e1, e2⟩ := h2
      exact Or.inr ⟨p', congrArg (x :: ·) e1, e2⟩

/-- a prefix of a one-token list. -/
theorem pre_one {A : Type} (t : A) : forall (p q : List A), p ++ q = [t] -> p = [] \/ p = [t]
  | [], _, _ => Or.inl rfl
  | x :: p, q, h => by
    injection h with hx ht
    cases hx
    cases p with
    | nil => exact Or.inr rfl
    | cons y p' => exact nomatch ht

mutual
/-- v is the value of a part of f. -/
def SubA {V : Type} (al : Alg V) : AF -> V -> Prop
  | .var i, v => v = al.var i
  | .neg g, v => v = al.neg (semA al g) \/ SubA al g v
  | .andG l, v => v = al.andG (semL al l) \/ SubL al l v
  | .orG l, v => v = al.orG (semL al l) \/ SubL al l v
  | .modG m l, v => v = al.modG m (semL al l) \/ SubL al l v
def SubL {V : Type} (al : Alg V) : AFL -> V -> Prop
  | .nil, v => v = al.nil
  | .cons f l, v => v = al.cons (semA al f) (semL al l) \/ (SubA al f v \/ SubL al l v)
end

theorem self_A {V : Type} (al : Alg V) : forall f : AF, SubA al f (semA al f)
  | .var _ => rfl
  | .neg _ => Or.inl rfl
  | .andG _ => Or.inl rfl
  | .orG _ => Or.inl rfl
  | .modG _ _ => Or.inl rfl

theorem self_L {V : Type} (al : Alg V) : forall l : AFL, SubL al l (semL al l)
  | .nil => rfl
  | .cons _ _ => Or.inl rfl

/-- the gate case: a list part followed by one gate token. -/
theorem gate_pre {V : Type} (al : Alg V) (l : AFL) (P : V -> Prop) (tok : Nat × Nat) (w : V)
    (IH : forall (st : List V) (p q : List (Nat × Nat)), p ++ q = tkAL l [] ->
      Exists fun Y => runSt al st p = Y ++ st /\ AllP (SubL al l) Y)
    (hP : forall v, SubL al l v -> P v) (hw : P w)
    (hs : forall st : List V, stepS al (semL al l :: st) tok = w :: st) :
    forall (st : List V) (p q : List (Nat × Nat)), p ++ q = tkAL l [] ++ [tok] ->
      Exists fun Y => runSt al st p = Y ++ st /\ AllP P Y := by
  intro st p q h
  cases pre_split p q _ _ h with
  | inl h1 =>
    have ⟨q', e⟩ := h1
    have ⟨Y, e1, e2⟩ := IH st p q' e
    exact ⟨Y, e1, allP_mono _ _ hP Y e2⟩
  | inr h2 =>
    have ⟨p', e1, e2⟩ := h2
    rw [e1, runSt_app, <- app_nil' (tkAL l []), <- tkAL_app l [], run_tkAL]
    cases pre_one tok p' q e2 with
    | inl e => rw [e]; exact ⟨[semL al l], rfl, ⟨hP _ (self_L al l), True.intro⟩⟩
    | inr e => rw [e]; exact ⟨[w], hs st, ⟨hw, True.intro⟩⟩

mutual
/-- **every stack met on a prefix of the tokens of f is values of parts of f on top of the start stack.** -/
theorem stack_pre {V : Type} (al : Alg V) : forall (f : AF) (st : List V) (p q : List (Nat × Nat)), p ++ q = tkA f [] ->
    Exists fun Y => runSt al st p = Y ++ st /\ AllP (SubA al f) Y
  | .var i, st, p, q, h => by
    cases pre_one (0, i) p q h with
    | inl e => rw [e]; exact ⟨[], rfl, True.intro⟩
    | inr e => rw [e]; exact ⟨[al.var i], rfl, ⟨rfl, True.intro⟩⟩
  | .neg g, st, p, q, h => by
    have h' : p ++ q = tkA g [] ++ [(1, 0)] := h.trans (tkA_app g [(1, 0)])
    cases pre_split p q _ _ h' with
    | inl h1 =>
      have ⟨q', e⟩ := h1
      have ⟨Y, e1, e2⟩ := stack_pre al g st p q' e
      exact ⟨Y, e1, allP_mono _ _ (fun v hv => Or.inr hv) Y e2⟩
    | inr h2 =>
      have ⟨p', e1, e2⟩ := h2
      rw [e1, runSt_app, <- app_nil' (tkA g []), <- tkA_app g [], run_tkA]
      cases pre_one (1, 0) p' q e2 with
      | inl e => rw [e]; exact ⟨[semA al g], rfl, ⟨Or.inr (self_A al g), True.intro⟩⟩
      | inr e => rw [e]; exact ⟨[al.neg (semA al g)], rfl, ⟨Or.inl rfl, True.intro⟩⟩
  | .andG l, st, p, q, h =>
    gate_pre al l (SubA al (.andG l)) (2, 0) (al.andG (semL al l)) (stack_preL al l) (fun v hv => Or.inr hv) (Or.inl rfl)
      (fun _ => rfl) st p q (h.trans (tkAL_app l [(2, 0)]))
  | .orG l, st, p, q, h =>
    gate_pre al l (SubA al (.orG l)) (3, 0) (al.orG (semL al l)) (stack_preL al l) (fun v hv => Or.inr hv) (Or.inl rfl)
      (fun _ => rfl) st p q (h.trans (tkAL_app l [(3, 0)]))
  | .modG m l, st, p, q, h =>
    gate_pre al l (SubA al (.modG m l)) (4, m) (al.modG m (semL al l)) (stack_preL al l) (fun v hv => Or.inr hv)
      (Or.inl rfl) (fun _ => rfl) st p q (h.trans (tkAL_app l [(4, m)]))
theorem stack_preL {V : Type} (al : Alg V) : forall (l : AFL) (st : List V) (p q : List (Nat × Nat)), p ++ q = tkAL l [] ->
    Exists fun Y => runSt al st p = Y ++ st /\ AllP (SubL al l) Y
  | .nil, st, p, q, h => by
    cases pre_one (5, 0) p q h with
    | inl e => rw [e]; exact ⟨[], rfl, True.intro⟩
    | inr e => rw [e]; exact ⟨[al.nil], rfl, ⟨rfl, True.intro⟩⟩
  | .cons f l, st, p, q, h => by
    have h' : p ++ q = tkAL l [] ++ (tkA f [] ++ [(6, 0)]) :=
      h.trans ((tkAL_app l (tkA f [(6, 0)])).trans (congrArg (tkAL l [] ++ ·) (tkA_app f [(6, 0)])))
    cases pre_split p q _ _ h' with
    | inl h1 =>
      have ⟨q', e⟩ := h1
      have ⟨Y, e1, e2⟩ := stack_preL al l st p q' e
      exact ⟨Y, e1, allP_mono _ _ (fun v hv => Or.inr (Or.inr hv)) Y e2⟩
    | inr h2 =>
      have ⟨p', e1, e2⟩ := h2
      rw [e1, runSt_app, <- app_nil' (tkAL l []), <- tkAL_app l [], run_tkAL]
      cases pre_split p' q _ _ e2 with
      | inl h3 =>
        have ⟨q', e3⟩ := h3
        have ⟨Y, e4, e5⟩ := stack_pre al f (semL al l :: st) p' q' e3
        refine ⟨Y ++ [semL al l], ?_, allP_app _ _ _ (allP_mono _ _ (fun v hv => Or.inr (Or.inl hv)) Y e5)
          ⟨Or.inr (Or.inr (self_L al l)), True.intro⟩⟩
        show runSt al (semL al l :: st) p' = _
        rw [e4, Found.Pnp2996.appG_assoc]
        rfl
      | inr h4 =>
        have ⟨p'', e6, e7⟩ := h4
        rw [e6, runSt_app, <- app_nil' (tkA f []), <- tkA_app f [], run_tkA]
        cases pre_one (6, 0) p'' q e7 with
        | inl e => rw [e]; exact ⟨[semA al f, semL al l], rfl,
            ⟨Or.inr (Or.inl (self_A al f)), ⟨Or.inr (Or.inr (self_L al l)), True.intro⟩⟩⟩
        | inr e => rw [e]; exact ⟨[al.cons (semA al f) (semL al l)], rfl, ⟨Or.inl rfl, True.intro⟩⟩
end

end Found.Pnp3393

#print axioms Found.Pnp3393.allP_app
#print axioms Found.Pnp3393.allP_mono
#print axioms Found.Pnp3393.tkA_app
#print axioms Found.Pnp3393.tkAL_app
#print axioms Found.Pnp3393.runSt_app
#print axioms Found.Pnp3393.pre_split
#print axioms Found.Pnp3393.pre_one
#print axioms Found.Pnp3393.self_A
#print axioms Found.Pnp3393.self_L
#print axioms Found.Pnp3393.gate_pre
#print axioms Found.Pnp3393.stack_pre
#print axioms Found.Pnp3393.stack_preL
