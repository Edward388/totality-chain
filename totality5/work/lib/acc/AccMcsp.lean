/-
  lib/acc/AccMcsp.lean — T46 shared library, P vs NP cell 5' (work/PNP_MAG.md): a decidable Minimum Circuit Size
  Problem for De Morgan formulas. BF are formulas with variables, negation and binary AND/OR; szB counts nodes.
  enumB n s lists formulas of size ≤ s over the variables 0 … n−1 (sound and complete), bitsL n lists all n-bit
  assignments, and mcspB n s T decides whether the truth table T (a function on n-bit assignments) has a formula of
  size ≤ s.
    enum_sound, enum_complete     Mem f (enumB n s) ↔ szB f ≤ s ∧ VarsB n f
    bits_len, bits_complete       every n-bit list is in bitsL n
    mcsp_true                     mcspB n s T = true ↔ ∃ f, szB f ≤ s ∧ VarsB n f ∧ ∀ a, Mem a (bitsL n) → evB a f = T a
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMagMMW

namespace LibAccMcsp

/-- De Morgan formulas. -/
inductive BF where
  | var : Nat → BF
  | neg : BF → BF
  | and2 : BF → BF → BF
  | or2 : BF → BF → BF

def szB : BF → Nat
  | .var _ => 1
  | .neg f => szB f + 1
  | .and2 a b => szB a + szB b + 1
  | .or2 a b => szB a + szB b + 1

/-- the j-th bit (false past the end). -/
def getB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: v, j + 1 => getB v j

def evB (a : List Bool) : BF → Bool
  | .var i => getB a i
  | .neg f => !evB a f
  | .and2 f g => evB a f && evB a g
  | .or2 f g => evB a f || evB a g

def VarsB (n : Nat) : BF → Prop
  | .var i => i < n
  | .neg f => VarsB n f
  | .and2 a b => VarsB n a ∧ VarsB n b
  | .or2 a b => VarsB n a ∧ VarsB n b

/-- list membership by own recursion. -/
def Mem {A : Type} (x : A) : List A → Prop
  | [] => False
  | y :: l => x = y ∨ Mem x l

theorem mem_app_l {A : Type} (x : A) : ∀ l m : List A, Mem x l → Mem x (l ++ m)
  | [], _, h => nomatch h
  | _ :: _, _, Or.inl e => Or.inl e
  | _ :: l, m, Or.inr h => Or.inr (mem_app_l x l m h)

theorem mem_app_r {A : Type} (x : A) : ∀ l m : List A, Mem x m → Mem x (l ++ m)
  | [], _, h => h
  | _ :: l, m, h => Or.inr (mem_app_r x l m h)

theorem mem_app {A : Type} (x : A) : ∀ l m : List A, Mem x (l ++ m) → Mem x l ∨ Mem x m
  | [], _, h => Or.inr h
  | _ :: _, _, Or.inl e => Or.inl (Or.inl e)
  | _ :: l, m, Or.inr h => match mem_app x l m h with
    | Or.inl h' => Or.inl (Or.inr h')
    | Or.inr h' => Or.inr h'

def mapB {A B : Type} (f : A → B) : List A → List B
  | [] => []
  | a :: l => f a :: mapB f l

theorem mem_map {A B : Type} (f : A → B) (a : A) : ∀ l, Mem a l → Mem (f a) (mapB f l)
  | [], h => nomatch h
  | _ :: _, Or.inl e => Or.inl (congrArg f e)
  | _ :: l, Or.inr h => Or.inr (mem_map f a l h)

theorem mem_map_inv {A B : Type} (f : A → B) (b : B) : ∀ l, Mem b (mapB f l) → ∃ a, Mem a l ∧ b = f a
  | [], h => nomatch h
  | a :: _, Or.inl e => ⟨a, Or.inl rfl, e⟩
  | _ :: l, Or.inr h => match mem_map_inv f b l h with
    | ⟨a, ha, e⟩ => ⟨a, Or.inr ha, e⟩

/-- all pairs combined by g. -/
def pairsB {A B : Type} (g : A → A → B) (l m : List A) : List B :=
  match l with
  | [] => []
  | a :: l' => mapB (g a) m ++ pairsB g l' m

theorem mem_pairs {A B : Type} (g : A → A → B) (a b : A) (m : List A) (hb : Mem b m) :
    ∀ l, Mem a l → Mem (g a b) (pairsB g l m)
  | [], h => nomatch h
  | _ :: _, Or.inl e => by subst e; exact mem_app_l _ _ _ (mem_map (g _) b m hb)
  | _ :: l, Or.inr h => mem_app_r _ _ _ (mem_pairs g a b m hb l h)

theorem mem_pairs_inv {A B : Type} (g : A → A → B) (c : B) (m : List A) :
    ∀ l, Mem c (pairsB g l m) → ∃ a b, Mem a l ∧ Mem b m ∧ c = g a b
  | [], h => nomatch h
  | a :: l, h => match mem_app c _ _ h with
    | Or.inl h' => match mem_map_inv (g a) c m h' with
      | ⟨b, hb, e⟩ => ⟨a, b, Or.inl rfl, hb, e⟩
    | Or.inr h' => match mem_pairs_inv g c m l h' with
      | ⟨a', b, ha, hb, e⟩ => ⟨a', b, Or.inr ha, hb, e⟩

/-- the variables 0 … n−1. -/
def varsUp : Nat → List BF
  | 0 => []
  | n + 1 => BF.var n :: varsUp n

theorem mem_varsUp : ∀ n i, i < n → Mem (BF.var i) (varsUp n)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => match Nat.lt_or_ge i n with
    | Or.inl hl => Or.inr (mem_varsUp n i hl)
    | Or.inr hg => Or.inl (congrArg BF.var (Nat.le_antisymm (Nat.le_of_lt_succ h) hg))

theorem varsUp_inv : ∀ n f, Mem f (varsUp n) → ∃ i, i < n ∧ f = BF.var i
  | 0, _, h => nomatch h
  | n + 1, _, Or.inl e => ⟨n, Nat.lt_succ_self n, e⟩
  | n + 1, f, Or.inr h => match varsUp_inv n f h with
    | ⟨i, hi, e⟩ => ⟨i, Nat.lt_succ_of_lt hi, e⟩

/-- formulas of size ≤ s over n variables. -/
def enumB (n : Nat) : Nat → List BF
  | 0 => []
  | s + 1 => varsUp n ++ (mapB BF.neg (enumB n s) ++ (pairsB BF.and2 (enumB n s) (enumB n s) ++
      pairsB BF.or2 (enumB n s) (enumB n s)))

theorem le_of_sum_l (a b s : Nat) (h : a + b + 1 ≤ s + 1) : a ≤ s :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_of_succ_le_succ h)
theorem le_of_sum_r (a b s : Nat) (h : a + b + 1 ≤ s + 1) : b ≤ s :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_of_succ_le_succ h)

theorem enum_complete (n : Nat) : ∀ (s : Nat) (f : BF), szB f ≤ s → VarsB n f → Mem f (enumB n s)
  | 0, .var _, h, _ => absurd h (Nat.not_succ_le_zero 0)
  | 0, .neg _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, .and2 _ _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | 0, .or2 _ _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, .var i, _, hv => mem_app_l _ _ _ (mem_varsUp n i hv)
  | s + 1, .neg f, h, hv => mem_app_r _ _ _ (mem_app_l _ _ _
      (mem_map BF.neg f _ (enum_complete n s f (Nat.le_of_succ_le_succ h) hv)))
  | s + 1, .and2 a b, h, hv => mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_l _ _ _
      (mem_pairs BF.and2 a b _ (enum_complete n s b (le_of_sum_r _ _ s h) hv.2) _
        (enum_complete n s a (le_of_sum_l _ _ s h) hv.1))))
  | s + 1, .or2 a b, h, hv => mem_app_r _ _ _ (mem_app_r _ _ _ (mem_app_r _ _ _
      (mem_pairs BF.or2 a b _ (enum_complete n s b (le_of_sum_r _ _ s h) hv.2) _
        (enum_complete n s a (le_of_sum_l _ _ s h) hv.1))))

theorem enum_vars (n : Nat) : ∀ (s : Nat) (f : BF), Mem f (enumB n s) → VarsB n f
  | 0, _, h => nomatch h
  | s + 1, f, h => match mem_app f _ _ h with
    | Or.inl hv => match varsUp_inv n f hv with
      | ⟨i, hi, e⟩ => by subst e; exact hi
    | Or.inr h2 => match mem_app f _ _ h2 with
      | Or.inl hn => match mem_map_inv BF.neg f _ hn with
        | ⟨g, hg, e⟩ => by subst e; exact enum_vars n s g hg
      | Or.inr h3 => match mem_app f _ _ h3 with
        | Or.inl ha => match mem_pairs_inv BF.and2 f _ _ ha with
          | ⟨a, b, hA, hB, e⟩ => by subst e; exact ⟨enum_vars n s a hA, enum_vars n s b hB⟩
        | Or.inr ho => match mem_pairs_inv BF.or2 f _ _ ho with
          | ⟨a, b, hA, hB, e⟩ => by subst e; exact ⟨enum_vars n s a hA, enum_vars n s b hB⟩

/-- keep the formulas of size ≤ s. -/
def filtS (s : Nat) : List BF → List BF
  | [] => []
  | f :: l => match Nat.ble (szB f) s with
    | true => f :: filtS s l
    | false => filtS s l

theorem ble_true {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem ble_of {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem filt_in (s : Nat) (f : BF) (hs : szB f ≤ s) : ∀ l, Mem f l → Mem f (filtS s l)
  | [], h => nomatch h
  | g :: l, h => by
    show Mem f (match Nat.ble (szB g) s with | true => g :: filtS s l | false => filtS s l)
    cases hb : Nat.ble (szB g) s with
    | true => exact match h with
      | Or.inl e => Or.inl e
      | Or.inr h' => Or.inr (filt_in s f hs l h')
    | false => exact match h with
      | Or.inl e => by subst e; rw [ble_of hs] at hb; exact Bool.noConfusion hb
      | Or.inr h' => filt_in s f hs l h'

theorem filt_out (s : Nat) (f : BF) : ∀ l, Mem f (filtS s l) → Mem f l ∧ szB f ≤ s
  | [], h => nomatch h
  | g :: l, h => by
    revert h
    show Mem f (match Nat.ble (szB g) s with | true => g :: filtS s l | false => filtS s l) → _
    cases hb : Nat.ble (szB g) s with
    | true => exact fun h => match h with
      | Or.inl e => ⟨Or.inl e, by subst e; exact ble_true hb⟩
      | Or.inr h' => match filt_out s f l h' with | ⟨m, z⟩ => ⟨Or.inr m, z⟩
    | false => exact fun h => match filt_out s f l h with | ⟨m, z⟩ => ⟨Or.inr m, z⟩

/-- formulas of size ≤ s over n variables. -/
def formsB (n s : Nat) : List BF := filtS s (enumB n s)

theorem forms_iff (n s : Nat) (f : BF) : Mem f (formsB n s) ↔ szB f ≤ s ∧ VarsB n f :=
  ⟨fun h => match filt_out s f _ h with | ⟨m, z⟩ => ⟨z, enum_vars n s f m⟩,
   fun ⟨hs, hv⟩ => filt_in s f hs _ (enum_complete n s f hs hv)⟩

/-- all n-bit lists. -/
def bitsL : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => mapB (List.cons false) (bitsL n) ++ mapB (List.cons true) (bitsL n)

theorem bits_complete : ∀ a : List Bool, Mem a (bitsL a.length)
  | [] => Or.inl rfl
  | false :: a => mem_app_l _ _ _ (mem_map (List.cons false) a _ (bits_complete a))
  | true :: a => mem_app_r _ _ _ (mem_map (List.cons true) a _ (bits_complete a))

/-- Boolean equality without BEq. -/
def eqB (x y : Bool) : Bool :=
  match x, y with
  | true, true => true
  | false, false => true
  | true, false => false
  | false, true => false

theorem eqB_iff : ∀ x y : Bool, eqB x y = true → x = y
  | true, true, _ => rfl
  | false, false, _ => rfl
  | true, false, h => Bool.noConfusion h
  | false, true, h => Bool.noConfusion h

theorem eqB_refl : ∀ x : Bool, eqB x x = true
  | true => rfl
  | false => rfl

def allL {A : Type} (p : A → Bool) : List A → Bool
  | [] => true
  | a :: l => p a && allL p l

def anyL {A : Type} (p : A → Bool) : List A → Bool
  | [] => false
  | a :: l => p a || anyL p l

theorem all_true {A : Type} (p : A → Bool) : ∀ l, allL p l = true → ∀ a, Mem a l → p a = true
  | [], _, _, h => nomatch h
  | b :: l, h, a, hm => by
    have h' : (p b && allL p l) = true := h
    cases hp : p b with
    | false => rw [hp] at h'; exact Bool.noConfusion h'
    | true =>
      rw [hp] at h'
      exact match hm with
      | Or.inl e => by subst e; exact hp
      | Or.inr hm' => all_true p l h' a hm'

theorem all_of {A : Type} (p : A → Bool) : ∀ l, (∀ a, Mem a l → p a = true) → allL p l = true
  | [], _ => rfl
  | b :: l, h => by
    show (p b && allL p l) = true
    rw [h b (Or.inl rfl), all_of p l (fun a hm => h a (Or.inr hm))]; rfl

theorem any_true {A : Type} (p : A → Bool) : ∀ l, anyL p l = true → ∃ a, Mem a l ∧ p a = true
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    have h' : (p b || anyL p l) = true := h
    cases hp : p b with
    | true => exact ⟨b, Or.inl rfl, hp⟩
    | false =>
      rw [hp] at h'
      exact match any_true p l h' with | ⟨a, hm, ha⟩ => ⟨a, Or.inr hm, ha⟩

theorem any_of {A : Type} (p : A → Bool) (a : A) (ha : p a = true) : ∀ l, Mem a l → anyL p l = true
  | [], h => nomatch h
  | b :: l, Or.inl e => by subst e; show (p a || anyL p l) = true; rw [ha]; rfl
  | b :: l, Or.inr h => by
    show (p b || anyL p l) = true
    rw [any_of p a ha l h]; cases p b <;> rfl

/-- **MCSP**: the truth table T on n-bit inputs has a De Morgan formula of size ≤ s. -/
def mcspB (n s : Nat) (T : List Bool → Bool) : Bool :=
  anyL (fun f => allL (fun a => eqB (evB a f) (T a)) (bitsL n)) (formsB n s)

theorem mcsp_true (n s : Nat) (T : List Bool → Bool) :
    mcspB n s T = true ↔ ∃ f, szB f ≤ s ∧ VarsB n f ∧ ∀ a, Mem a (bitsL n) → evB a f = T a :=
  ⟨fun h => match any_true _ _ h with
    | ⟨f, hm, hall⟩ => match (forms_iff n s f).1 hm with
      | ⟨hs, hv⟩ => ⟨f, hs, hv, fun a ha => eqB_iff _ _ (all_true _ _ hall a ha)⟩,
   fun ⟨f, hs, hv, hT⟩ => any_of _ f (all_of _ _ (fun a ha => by rw [hT a ha]; exact eqB_refl _)) _
      ((forms_iff n s f).2 ⟨hs, hv⟩)⟩

end LibAccMcsp

#print axioms LibAccMcsp.mem_app_l
#print axioms LibAccMcsp.mem_app_r
#print axioms LibAccMcsp.mem_app
#print axioms LibAccMcsp.mem_map
#print axioms LibAccMcsp.mem_map_inv
#print axioms LibAccMcsp.mem_pairs
#print axioms LibAccMcsp.mem_pairs_inv
#print axioms LibAccMcsp.mem_varsUp
#print axioms LibAccMcsp.varsUp_inv
#print axioms LibAccMcsp.le_of_sum_l
#print axioms LibAccMcsp.le_of_sum_r
#print axioms LibAccMcsp.enum_complete
#print axioms LibAccMcsp.enum_vars
#print axioms LibAccMcsp.ble_true
#print axioms LibAccMcsp.ble_of
#print axioms LibAccMcsp.filt_in
#print axioms LibAccMcsp.filt_out
#print axioms LibAccMcsp.forms_iff
#print axioms LibAccMcsp.bits_complete
#print axioms LibAccMcsp.eqB_iff
#print axioms LibAccMcsp.eqB_refl
#print axioms LibAccMcsp.all_true
#print axioms LibAccMcsp.all_of
#print axioms LibAccMcsp.any_true
#print axioms LibAccMcsp.any_of
#print axioms LibAccMcsp.mcsp_true
