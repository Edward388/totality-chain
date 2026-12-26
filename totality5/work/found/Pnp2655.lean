/-
  T330 piece 2655. found/Pnp2655 -- H67 path (i), piece K6d-8: the rounds on a domain, and the finite word list.
  The counter of Pnp2654 is right only on a finite list of points, so the rounds of Pnp2652 are restated with the
  step hypothesis required only on a domain the iteration stays in (slack_roundsD): Dom j ps means ps is reachable
  with j rounds left. For the point lists the domain is: every entry of ps lies in pts and |ps| + j = t0 (DomW).
  words pts L lists all lists of length L with entries in pts (mem_words), so the points (ps, y) met in t0 rounds
  form the finite list pairsW pts t0 (mem_pairsW).
    * slack_roundsD, mem_app_l, mem_app_r, allIn_snoc, mem_flatMap, mem_map2, snoc_ex, len_snoc, allIn_init, mem_words,
      mem_pairsW, domW_step, domW_lt.
  CIC dependence: none.
-/
import found.Pnp2654
namespace Found.Pnp2655
set_option autoImplicit false

/-- **Halving with slack, the step required only on a domain kept by the iteration.** -/
theorem slack_roundsD {X : Type} (E : List X -> Nat) (step : List X -> X) (beta : Nat) (Dom : Nat -> List X -> Prop)
    (hdom : forall j ps, Dom (j + 1) ps -> Dom j (ps ++ [step ps]))
    (hstep : forall j ps, Dom (j + 1) ps -> 2 * E (ps ++ [step ps]) ≤ E ps + 2 * beta) : forall (t : Nat) (ps : List X),
    Dom t ps -> 2 ^ t * E (Found.Pnp2638.iterP step t ps) + 2 * beta ≤ E ps + 2 * beta * 2 ^ t
  | 0, ps, _ => by
    show 1 * E ps + 2 * beta ≤ E ps + 2 * beta * 1
    rw [Nat.one_mul, Nat.mul_one]; exact Nat.le_refl _
  | t + 1, ps, hd => by
    have ih := slack_roundsD E step beta Dom hdom hstep t (ps ++ [step ps]) (hdom t ps hd)
    show 2 ^ (t + 1) * E (Found.Pnp2638.iterP step t (ps ++ [step ps])) + 2 * beta ≤ E ps + 2 * beta * 2 ^ (t + 1)
    apply Found.Owf117.cancel_r _ _ (2 * beta)
    have e1 : 2 ^ (t + 1) * E (Found.Pnp2638.iterP step t (ps ++ [step ps])) + 2 * beta + 2 * beta =
        2 * (2 ^ t * E (Found.Pnp2638.iterP step t (ps ++ [step ps])) + 2 * beta) := by rw [Nat.pow_succ]; lib_nat
    have e2 : E ps + 2 * beta * 2 ^ (t + 1) + 2 * beta = E ps + 2 * beta + 2 * (2 * beta * 2 ^ t) := by
      rw [Nat.pow_succ]; lib_nat
    rw [e1, e2]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 ih) ?_
    have e3 : 2 * (E (ps ++ [step ps]) + 2 * beta * 2 ^ t) = 2 * E (ps ++ [step ps]) + 2 * (2 * beta * 2 ^ t) := by lib_nat
    rw [e3]
    exact Nat.add_le_add_right (hstep t ps hd) _

theorem mem_app_l {A : Type} (a : A) : forall l1 l2 : List A, List.Mem a l1 -> List.Mem a (l1 ++ l2)
  | _ :: _, _, .head _ => .head _
  | _ :: l1, l2, .tail _ h => .tail _ (mem_app_l a l1 l2 h)

theorem mem_app_r {A : Type} (a : A) : forall l1 l2 : List A, List.Mem a l2 -> List.Mem a (l1 ++ l2)
  | [], _, h => h
  | _ :: l1, l2, h => .tail _ (mem_app_r a l1 l2 h)

def allIn {X : Type} (pts : List X) (ps : List X) : Prop := forall y, List.Mem y ps -> List.Mem y pts

theorem allIn_snoc {X : Type} (pts ps : List X) (y : X) (h : allIn pts ps) (hy : List.Mem y pts) :
    allIn pts (ps ++ [y]) := fun z hz => by
  cases Found.Pnp2643.mem_app_inv z ps [y] hz with
  | inl h1 => exact h z h1
  | inr h2 =>
    cases h2 with
    | head => exact hy
    | tail _ h3 => exact nomatch h3

/-- All lists of length L with entries in pts. -/
def words {X : Type} (pts : List X) : Nat -> List (List X)
  | 0 => [[]]
  | L + 1 => (words pts L).flatMap (fun w => pts.map (fun y => w ++ [y]))

theorem mem_flatMap {A B : Type} (f : A -> List B) (b : B) (a : A) : forall l : List A, List.Mem a l -> List.Mem b (f a) ->
    List.Mem b (l.flatMap f)
  | _ :: l, .head _, hb => by
    show List.Mem b (f a ++ l.flatMap f)
    exact mem_app_l b _ _ hb
  | c :: l, .tail _ h, hb => by
    show List.Mem b (f c ++ l.flatMap f)
    exact mem_app_r b _ _ (mem_flatMap f b a l h hb)

theorem mem_map2 {A B : Type} (f : A -> B) (a : A) : forall l : List A, List.Mem a l -> List.Mem (f a) (l.map f)
  | _ :: _, .head _ => .head _
  | _ :: l, .tail _ h => .tail _ (mem_map2 f a l h)

theorem snoc_ex {X : Type} : forall ps : List X, ps ≠ [] -> Exists fun w : List X => Exists fun y : X => ps = w ++ [y]
  | [], h => absurd rfl h
  | [y], _ => ⟨[], y, rfl⟩
  | a :: b :: ps, _ => by
    obtain ⟨w, y, e⟩ := snoc_ex (b :: ps) (fun h => nomatch h)
    exact ⟨a :: w, y, by rw [e]; rfl⟩

theorem len_snoc {X : Type} (w : List X) (y : X) : (w ++ [y]).length = w.length + 1 :=
  Found.Pnp2557.len_app w [y]

theorem allIn_init {X : Type} (pts w : List X) (y : X) (h : allIn pts (w ++ [y])) : allIn pts w /\ List.Mem y pts :=
  ⟨fun z hz => h z (mem_app_l z w [y] hz), h y (mem_app_r y w [y] (.head _))⟩

/-- **Every list of length L with entries in pts is in words pts L.** -/
theorem mem_words {X : Type} (pts : List X) : forall (L : Nat) (ps : List X), allIn pts ps -> ps.length = L ->
    List.Mem ps (words pts L)
  | 0, [], _, _ => .head _
  | 0, _ :: _, _, hl => nomatch hl
  | L + 1, ps, ha, hl => by
    have hne : ps ≠ [] := fun e => by rw [e] at hl; exact nomatch hl
    obtain ⟨w, y, e⟩ := snoc_ex ps hne
    rw [e] at ha hl
    rw [e]
    rw [len_snoc] at hl
    have ⟨hw, hy⟩ := allIn_init pts w y ha
    exact mem_flatMap _ _ w (words pts L) (mem_words pts L w hw (Nat.succ.inj hl)) (mem_map2 (fun y => w ++ [y]) y pts hy)

/-- The points (ps, y) met when |ps| < t0. -/
def pairsW {X : Type} (pts : List X) : Nat -> List (Prod (List X) X)
  | 0 => []
  | t + 1 => pairsW pts t ++ (words pts t).flatMap (fun w => pts.map (fun y => (w, y)))

theorem mem_pairsW {X : Type} (pts : List X) : forall (t0 : Nat) (ps : List X) (y : X), allIn pts ps -> ps.length < t0 ->
    List.Mem y pts -> List.Mem (ps, y) (pairsW pts t0)
  | 0, _, _, _, hl, _ => absurd hl (Nat.not_lt_zero _)
  | t + 1, ps, y, ha, hl, hy => by
    show List.Mem (ps, y) (pairsW pts t ++ (words pts t).flatMap (fun w => pts.map (fun y => (w, y))))
    cases Found.Pnp2558.le_cases ps.length t (Nat.le_of_lt_succ hl) with
    | inl e =>
      exact mem_app_r _ _ _
        (mem_flatMap _ _ ps (words pts t) (mem_words pts t ps ha e) (mem_map2 (fun y => (ps, y)) y pts hy))
    | inr h => exact mem_app_l _ _ _ (mem_pairsW pts t ps y ha h hy)

/-- The domain for point lists: entries in pts and |ps| + j = t0. -/
def DomW {X : Type} (pts : List X) (t0 j : Nat) (ps : List X) : Prop := allIn pts ps /\ ps.length + j = t0

theorem domW_step {X : Type} (pts : List X) (t0 : Nat) (step : List X -> X) (hs : forall ps, List.Mem (step ps) pts)
    (j : Nat) (ps : List X) (h : DomW pts t0 (j + 1) ps) : DomW pts t0 j (ps ++ [step ps]) := by
  refine ⟨allIn_snoc pts ps (step ps) h.1 (hs ps), ?_⟩
  rw [len_snoc, Nat.add_assoc, Nat.add_comm 1 j]
  exact h.2

theorem domW_lt {X : Type} (pts : List X) (t0 j : Nat) (ps : List X) (h : DomW pts t0 (j + 1) ps) : ps.length < t0 := by
  rw [<- h.2]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j)) _)

end Found.Pnp2655

#print axioms Found.Pnp2655.slack_roundsD
#print axioms Found.Pnp2655.mem_app_l
#print axioms Found.Pnp2655.mem_app_r
#print axioms Found.Pnp2655.allIn_snoc
#print axioms Found.Pnp2655.mem_flatMap
#print axioms Found.Pnp2655.mem_map2
#print axioms Found.Pnp2655.snoc_ex
#print axioms Found.Pnp2655.len_snoc
#print axioms Found.Pnp2655.allIn_init
#print axioms Found.Pnp2655.mem_words
#print axioms Found.Pnp2655.mem_pairsW
#print axioms Found.Pnp2655.domW_step
#print axioms Found.Pnp2655.domW_lt
