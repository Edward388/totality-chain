/-
  T193 (topological), part 11. found/Top11 — list tools for the swap:
  * the inputs (outputs) of a node in port order, with their labels the
    domain (codomain) of its generator, are a sorted enumeration of the
    segments into (out of) it at any height where they all cross;
  * a sorted enumeration of A ∪ B with A before B splits into a sorted
    enumeration of A followed by one of B; sorted lists concatenate; a list
    sorted for one key is sorted for another key ordering its members alike.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top10

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## ranges and port lists -/

def rng : Nat → Nat → List Nat
  | _, 0 => []
  | a, n + 1 => a :: rng (a + 1) n

theorem mem_rng : (a n i : Nat) → (i ∈ rng a n ↔ a ≤ i ∧ i < a + n)
  | a, 0, i => ⟨(fun m => nomatch m), fun ⟨h1, h2⟩ => absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl a)⟩
  | a, n + 1, i => ⟨fun m => match m with
      | .head _ => ⟨Nat.le_refl _, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩
      | .tail _ m' => match (mem_rng (a + 1) n i).1 m' with
        | ⟨h1, h2⟩ => ⟨Nat.le_of_succ_le h1, by rw [Nat.add_right_comm] at h2; exact h2⟩,
    fun ⟨h1, h2⟩ => match Nat.decEq i a with
      | isTrue e => e ▸ .head _
      | isFalse ne => .tail _ ((mem_rng (a + 1) n i).2 ⟨Nat.lt_of_le_of_ne h1 (fun e => ne e.symm),
          by rw [Nat.add_right_comm]; exact h2⟩)⟩

theorem getD_rng (l : List Nat) : (rng 0 l.length).map (getD l) = l := by
  have shift : ∀ (a n : Nat) (x : Nat) (l : List Nat), (rng (a + 1) n).map (getD (x :: l)) = (rng a n).map (getD l) := by
    intro a n
    induction n generalizing a with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro x l
      show getD (x :: l) (a + 1) :: (rng (a + 1 + 1) n).map (getD (x :: l)) = getD l a :: (rng (a + 1) n).map (getD l)
      rw [ih (a + 1) x l]; rfl
  induction l with
  | nil => rfl
  | cons x l ih =>
    show getD (x :: l) 0 :: (rng 1 l.length).map (getD (x :: l)) = x :: l
    rw [shift 0 l.length x l, ih]; rfl

def inList (G : Drw F S) (m : Nat) : List (Nat × Nat) := (rng 0 (nIn (G.kind m))).map (fun q => G.src (m, q))

def outList (G : Drw F S) (m : Nat) : List (Nat × Nat) := (rng 0 (nOut (G.kind m))).map (fun p => (m, p))

/-! ## sorted lists -/

section L

variable {α : Type} (key : α → F.K)

theorem incr_cons {a : α} {l : List α} (hl : Incr F key l) (h : ∀ x, x ∈ l → F.lt (key a) (key x)) : Incr F key (a :: l) :=
  match l, hl, h with
  | [], _, _ => trivial
  | b :: _, hl, h => ⟨h b (.head _), hl⟩

theorem incr_app : (l1 l2 : List α) → Incr F key l1 → Incr F key l2 → (∀ a b, a ∈ l1 → b ∈ l2 → F.lt (key a) (key b)) →
    Incr F key (l1 ++ l2)
  | [], _, _, h2, _ => h2
  | a :: l1, l2, h1, h2, h => incr_cons key (incr_app l1 l2 (incr_tail F key h1) h2 (fun x y mx my => h x y (.tail _ mx) my))
      (fun x m => ((mem_app_gen l1 l2).1 m).elim (fun mx => incr_head F key h1 x mx) (fun my => h a x (.head _) my))
where
  mem_app_gen : (l1 l2 : List α) → ∀ {x : α}, (x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2)
    | [], _, _ => ⟨fun m => .inr m, fun h => h.elim (fun m => nomatch m) id⟩
    | _ :: l1, l2, _ => ⟨fun m => match m with
        | .head _ => .inl (.head _)
        | .tail _ m' => ((mem_app_gen l1 l2).1 m').elim (fun h => .inl (.tail _ h)) .inr,
      fun h => h.elim (fun m => match m with
          | .head _ => .head _
          | .tail _ m' => .tail _ ((mem_app_gen l1 l2).2 (.inl m')))
        (fun m => .tail _ ((mem_app_gen l1 l2).2 (.inr m)))⟩

theorem mem_appG {l1 l2 : List α} {x : α} : x ∈ l1 ++ l2 ↔ x ∈ l1 ∨ x ∈ l2 := incr_app.mem_app_gen l1 l2

theorem incr_transfer (key2 : α → F.K) : (l : List α) → (∀ a b, a ∈ l → b ∈ l → F.lt (key a) (key b) → F.lt (key2 a) (key2 b)) →
    Incr F key l → Incr F key2 l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, h, hi => ⟨h a b (.head _) (.tail _ (.head _)) hi.1,
      incr_transfer key2 (b :: l) (fun x y mx my => h x y (.tail _ mx) (.tail _ my)) hi.2⟩

/-- a sorted enumeration of A ∪ B with A before B splits -/
theorem blocks2 : (l : List α) → ∀ {A B : α → Prop}, (∀ a b, A a → B b → F.lt (key a) (key b)) →
    Enum (fun e => A e ∨ B e) l → Incr F key l →
    ∃ la lb, l = la ++ lb ∧ Enum A la ∧ Incr F key la ∧ Enum B lb ∧ Incr F key lb
  | [], A, B, _, hE, _ => ⟨[], [], rfl,
      ⟨trivial, fun x => ⟨(fun m => nomatch m), fun h => absurd ((hE.2 x).2 (.inl h)) (fun m => nomatch m)⟩⟩, trivial,
      ⟨trivial, fun x => ⟨(fun m => nomatch m), fun h => absurd ((hE.2 x).2 (.inr h)) (fun m => nomatch m)⟩⟩, trivial⟩
  | h :: t, A, B, hAB, hE, hI =>
    have hnt : ¬ h ∈ t := hE.1.1
    have notboth : ∀ x, A x → B x → False := fun x a b => F.irr _ (hAB x x a b)
    match (hE.2 h).1 (.head _) with
    | .inl ha =>
      have hE' : Enum (fun e => (A e ∧ e ≠ h) ∨ B e) t := ⟨hE.1.2, fun x =>
        ⟨fun m => ((hE.2 x).1 (.tail _ m)).elim (fun a => .inl ⟨a, fun e => hnt (e ▸ m)⟩) .inr,
         fun hx => hx.elim
          (fun ⟨a, ne⟩ => match (hE.2 x).2 (.inl a) with
            | .head _ => absurd rfl ne
            | .tail _ m => m)
          (fun b => match (hE.2 x).2 (.inr b) with
            | .head _ => (notboth _ ha b).elim
            | .tail _ m => m)⟩⟩
      match blocks2 t (A := fun e => A e ∧ e ≠ h) (B := B) (fun a b ha' hb => hAB a b ha'.1 hb) hE' (incr_tail F key hI) with
      | ⟨la, lb, e, hla, ila, hlb, ilb⟩ =>
        have sub : ∀ x, x ∈ la → x ∈ t := fun x m => by rw [e]; exact mem_appG.2 (.inl m)
        ⟨h :: la, lb, by rw [e]; rfl,
         ⟨⟨fun m => hnt (sub h m), hla.1⟩, fun x => ⟨fun m => match m with
            | .head _ => ha
            | .tail _ m' => ((hla.2 x).1 m').1,
           fun a => match (hE.2 x).2 (.inl a) with
            | .head _ => .head _
            | .tail _ m => .tail _ ((hla.2 x).2 ⟨a, fun ex => hnt (ex ▸ m)⟩)⟩⟩,
         incr_cons key ila (fun x m => incr_head F key hI x (sub x m)), hlb, ilb⟩
    | .inr hb =>
      have noA : ∀ x, A x → False := fun x a => match (hE.2 x).2 (.inl a) with
        | .head _ => notboth _ a hb
        | .tail _ m => lt_asymm F (incr_head F key hI x m) (hAB x h a hb)
      ⟨[], h :: t, rfl, ⟨trivial, fun x => ⟨(fun m => nomatch m), fun a => (noA x a).elim⟩⟩, trivial,
       ⟨hE.1, fun x => ⟨fun m => ((hE.2 x).1 m).elim (fun a => (noA x a).elim) id, fun b => (hE.2 x).2 (.inr b)⟩⟩, hI⟩

end L

/-! ## port lists -/

theorem memC {α : Type} {x b : α} {l : List α} (h : x ∈ b :: l) : x = b ∨ x ∈ l :=
  match h with
  | .head _ => .inl rfl
  | .tail _ m => .inr m

theorem mem_mapG {α β : Type} (f : α → β) {y : β} : (l : List α) → (y ∈ l.map f ↔ ∃ x, x ∈ l ∧ f x = y)
  | [] => ⟨(fun m => nomatch m), (fun ⟨_, m, _⟩ => nomatch m)⟩
  | a :: l => ⟨fun m => (memC (show y ∈ f a :: l.map f from m)).elim (fun e => ⟨a, .head _, e.symm⟩)
      (fun m' => match (mem_mapG f l).1 m' with
        | ⟨x, hx, e⟩ => ⟨x, .tail _ hx, e⟩),
    fun ⟨x, hx, e⟩ => show y ∈ f a :: l.map f from match hx with
      | .head _ => e ▸ .head _
      | .tail _ m => .tail _ ((mem_mapG f l).2 ⟨x, m, e⟩)⟩

theorem nd_map_rng {β : Type} (f : Nat → β) : (a n : Nat) → (∀ q q', a ≤ q → q < a + n → a ≤ q' → q' < a + n → f q = f q' → q = q') →
    NdG ((rng a n).map f)
  | _, 0, _ => trivial
  | a, n + 1, hinj => ⟨fun m => match (mem_mapG f _).1 m with
      | ⟨q, hq, e⟩ =>
        have hq' := (mem_rng (a + 1) n q).1 hq
        have := hinj a q (Nat.le_refl a) (Nat.lt_succ_of_le (Nat.le_add_right a n)) (Nat.le_of_succ_le hq'.1)
          (by rw [Nat.add_right_comm] at hq'; exact hq'.2) e.symm
        absurd hq'.1 (by rw [← this]; exact Nat.lt_irrefl a),
    nd_map_rng f (a + 1) n (fun q q' h1 h2 h3 h4 e => hinj q q' (Nat.le_of_succ_le h1)
      (by rw [Nat.add_right_comm] at h2; exact h2) (Nat.le_of_succ_le h3) (by rw [Nat.add_right_comm] at h4; exact h4) e)⟩

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : (l : List α) → (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | a :: l => congrArg (List.cons (g (f a))) (map_map' f g l)

theorem map_congr' {α β : Type} {f g : α → β} : (l : List α) → (∀ x, x ∈ l → f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | a :: l, h => by
    show f a :: l.map f = g a :: l.map g
    rw [h a (.head _), map_congr' l (fun x m => h x (.tail _ m))]

section P

variable {G : Drw F S} (hv : Valid G)
include hv

theorem enum_in {m : Nat} (hm : m < G.nn) : Enum (InN G m) (inList G m) := by
  refine ⟨nd_map_rng _ 0 _ (fun q q' _ h2 _ h4 e => ?_), fun e => ⟨fun me => ?_, fun ⟨hs, hh⟩ => ?_⟩⟩
  · have a := (hv.srcOk m q hm (by rw [Nat.zero_add] at h2; exact h2)).2
    have b := (hv.srcOk m q' hm (by rw [Nat.zero_add] at h4; exact h4)).2
    rw [e] at a; rw [a] at b; exact (Prod.mk.inj b).2
  · match (mem_mapG _ _).1 me with
    | ⟨q, hq, eq⟩ =>
      have hq' := (mem_rng 0 _ q).1 hq
      have so := hv.srcOk m q hm (by rw [Nat.zero_add] at hq'; exact hq'.2)
      rw [← eq]
      exact ⟨so.1, by unfold hiN; rw [so.2]⟩
  · have to := hv.tgtOk e hs
    unfold hiN at hh
    have et : G.tgt e = (m, (G.tgt e).2) := by rw [← hh]
    refine (mem_mapG _ _).2 ⟨(G.tgt e).2, (mem_rng 0 _ _).2 ⟨Nat.zero_le _, by rw [Nat.zero_add, ← hh]; exact to.2.1⟩, ?_⟩
    rw [← et]; exact to.2.2.2

theorem incr_in {m : Nat} (hm : m < G.nn) (y : F.K) (ho : ∀ q, q < nIn (G.kind m) → Open G (G.src (m, q)) y) :
    Incr F (fun e => X G e y) (inList G m) := by
  have gen : ∀ a n, a + n ≤ nIn (G.kind m) → Incr F (fun e => X G e y) ((rng a n).map (fun q => G.src (m, q))) := by
    intro a n
    induction n generalizing a with
    | zero => intro _; trivial
    | succ n ih =>
      intro h
      match n, ih with
      | 0, _ => exact trivial
      | n + 1, ih' =>
        have h1 : a + 1 < nIn (G.kind m) := Nat.lt_of_lt_of_le (by
          rw [Nat.add_succ, Nat.add_succ]; exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right _ _))) h
        exact ⟨hv.inOrd m a (a + 1) y hm (Nat.lt_succ_self a) h1 (ho a (Nat.lt_trans (Nat.lt_succ_self a) h1)) (ho _ h1),
          ih' (a + 1) (by rw [Nat.add_right_comm]; exact h)⟩
  exact gen 0 _ (by rw [Nat.zero_add]; exact Nat.le_refl _)

theorem incr_out {m : Nat} (hm : m < G.nn) (y : F.K) (ho : ∀ p, p < nOut (G.kind m) → Open G (m, p) y) :
    Incr F (fun e => X G e y) (outList G m) := by
  have gen : ∀ a n, a + n ≤ nOut (G.kind m) → Incr F (fun e => X G e y) ((rng a n).map (fun p => (m, p))) := by
    intro a n
    induction n generalizing a with
    | zero => intro _; trivial
    | succ n ih =>
      intro h
      match n, ih with
      | 0, _ => exact trivial
      | n + 1, ih' =>
        have h1 : a + 1 < nOut (G.kind m) := Nat.lt_of_lt_of_le (by
          rw [Nat.add_succ, Nat.add_succ]; exact Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right _ _))) h
        exact ⟨hv.outOrd m a (a + 1) y hm (Nat.lt_succ_self a) h1 (ho a (Nat.lt_trans (Nat.lt_succ_self a) h1)) (ho _ h1),
          ih' (a + 1) (by rw [Nat.add_right_comm]; exact h)⟩
  exact gen 0 _ (by rw [Nat.zero_add]; exact Nat.le_refl _)

theorem labs_in {m : Nat} (hm : m < G.nn) {g : S.G} (hk : G.kind m = .box g) : labs G (inList G m) = S.dom g := by
  unfold labs inList
  rw [map_map']
  have e : ∀ q, q ∈ rng 0 (nIn (G.kind m)) → lab G (G.src (m, q)) = getD (S.dom g) q := fun q hq => by
    have hq' := (mem_rng 0 _ q).1 hq
    have so := hv.srcOk m q hm (by rw [Nat.zero_add] at hq'; exact hq'.2)
    have to := (hv.tgtOk _ so.1).2.2.1
    rw [so.2] at to
    rw [← to]; show inLab (G.kind m) q = _; rw [hk]; rfl
  rw [map_congr' _ e, hk]
  exact getD_rng _

end P

theorem enum_out {G : Drw F S} {m : Nat} (hm : m < G.nn) : Enum (OutN G m) (outList G m) := by
  refine ⟨nd_map_rng _ 0 _ (fun _ _ _ _ _ _ e => (Prod.mk.inj e).2), fun e => ⟨fun me => ?_, fun ⟨hs, hh⟩ => ?_⟩⟩
  · match (mem_mapG _ _).1 me with
    | ⟨p, hp, eq⟩ =>
      have hp' := (mem_rng 0 _ p).1 hp
      rw [← eq]
      exact ⟨⟨hm, by rw [Nat.zero_add] at hp'; exact hp'.2⟩, rfl⟩
  · refine (mem_mapG _ _).2 ⟨e.2, (mem_rng 0 _ _).2 ⟨Nat.zero_le _, by rw [Nat.zero_add, ← hh]; exact hs.2⟩, ?_⟩
    rw [← hh]

theorem labs_out {G : Drw F S} {m : Nat} {g : S.G} (hk : G.kind m = .box g) : labs G (outList G m) = S.cod g := by
  unfold labs outList
  rw [map_map']
  have e : ∀ p, p ∈ rng 0 (nOut (G.kind m)) → lab G (m, p) = getD (S.cod g) p := fun p _ => by
    show outLab (G.kind m) p = _; rw [hk]; rfl
  rw [map_congr' _ e, hk]
  exact getD_rng _


end TP

end Found

#print axioms Found.TP.getD_rng
#print axioms Found.TP.incr_app
#print axioms Found.TP.blocks2
#print axioms Found.TP.enum_in
#print axioms Found.TP.enum_out
#print axioms Found.TP.incr_in
#print axioms Found.TP.incr_out
#print axioms Found.TP.labs_in
#print axioms Found.TP.labs_out
#print axioms Found.TP.mem_rng
#print axioms Found.TP.incr_cons
#print axioms Found.TP.mem_appG
#print axioms Found.TP.incr_transfer
#print axioms Found.TP.memC
#print axioms Found.TP.mem_mapG
#print axioms Found.TP.nd_map_rng
#print axioms Found.TP.map_map'
#print axioms Found.TP.map_congr'
