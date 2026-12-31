/-
  T179, sequentialization, part 5. found/Seq5 — list tools for the parsing
  state (picking a block out of the list, disjointness, lists without
  repetition) and the initial state: one block per axiom link.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Seq4

namespace Found

namespace SQ

open PN

variable (N : Net)

/-! ## lists without repetition -/

theorem nd_app_l : (a b : List Nat) → Nd (a ++ b) → Nd a
  | [], _, _ => trivial
  | _ :: a, b, h => ⟨fun m => h.1 ((mem_app_iff a b).2 (.inl m)), nd_app_l a b h.2⟩

theorem nd_app_r : (a b : List Nat) → Nd (a ++ b) → Nd b
  | [], _, h => h
  | _ :: a, b, h => nd_app_r a b h.2

theorem nd_app_disj : (a b : List Nat) → Nd (a ++ b) → ∀ x, x ∈ a → ¬ x ∈ b
  | _ :: a, b, h, _, .head _ => fun m => h.1 ((mem_app_iff a b).2 (.inr m))
  | _ :: a, b, h, x, .tail _ m => nd_app_disj a b h.2 x m

theorem nd_app : (a b : List Nat) → Nd a → Nd b → (∀ x, x ∈ a → ¬ x ∈ b) → Nd (a ++ b)
  | [], _, _, hb, _ => hb
  | y :: a, b, ha, hb, hd => ⟨fun m => ((mem_app_iff a b).1 m).elim ha.1 (hd y (.head _)),
      nd_app a b ha.2 hb (fun x m => hd x (.tail _ m))⟩

theorem nd_single (x : Nat) : Nd [x] := ⟨(fun m => nomatch m), trivial⟩

/-! ## picking a block -/

theorem split_blk {B : Blk N} : {Bs : List (Blk N)} → B ∈ Bs → ∃ A C, Bs = A ++ B :: C
  | _ :: C, .head _ => ⟨[], C, rfl⟩
  | D :: _, .tail _ m => match split_blk m with
    | ⟨A, C, e⟩ => ⟨D :: A, C, by rw [e]; rfl⟩

theorem inAny_app (x : Nat) : (A C : List (Blk N)) → inAny N x (A ++ C) = (inAny N x A || inAny N x C)
  | [], _ => rfl
  | D :: A, C => by
    show (inl x D.vs || inAny N x (A ++ C)) = ((inl x D.vs || inAny N x A) || inAny N x C)
    rw [inAny_app x A C]
    cases inl x D.vs <;> rfl

theorem inAny_pick (x : Nat) (A C : List (Blk N)) (B : Blk N) :
    inAny N x (A ++ B :: C) = (inl x B.vs || inAny N x (A ++ C)) := by
  rw [inAny_app, inAny_app]
  show (inAny N x A || (inl x B.vs || inAny N x C)) = (inl x B.vs || (inAny N x A || inAny N x C))
  cases inAny N x A <;> cases inl x B.vs <;> rfl

theorem or_false_l {a b : Bool} (h : (a || b) = false) : a = false := by
  cases a with
  | false => rfl
  | true => exact absurd h (fun e => Bool.noConfusion e)

theorem or_false_r {a b : Bool} (h : (a || b) = false) : b = false := by
  cases a with
  | false => exact h
  | true => exact absurd h (fun e => Bool.noConfusion e)

theorem disj_pick (B : Blk N) : (A C : List (Blk N)) → Disj N (A ++ B :: C) →
    (∀ x, x ∈ B.vs → inAny N x (A ++ C) = false) ∧ Disj N (A ++ C)
  | [], _, h => h
  | D :: A, C, h =>
    have ih := disj_pick B A C h.2
    ⟨fun x hx => by
      show (inl x D.vs || inAny N x (A ++ C)) = false
      rw [ih.1 x hx]
      match hd : inl x D.vs with
      | false => rfl
      | true =>
        have this : inAny N x (A ++ B :: C) = false := h.1 x (mem_of_inl hd)
        rw [inAny_pick, inl_of_mem hx] at this
        exact absurd this (fun e => Bool.noConfusion e),
     fun x hx => by
      have this : inAny N x (A ++ B :: C) = false := h.1 x hx
      rw [inAny_pick] at this
      exact or_false_r this, ih.2⟩

theorem mem_pick {B D : Blk N} : (A C : List (Blk N)) → D ∈ A ++ B :: C → D = B ∨ D ∈ A ++ C
  | [], C, m => match (show D ∈ B :: C from m) with
    | .head _ => .inl rfl
    | .tail _ m' => .inr m'
  | E :: A, C, m => match (show D ∈ E :: (A ++ B :: C) from m) with
    | .head _ => .inr (.head _)
    | .tail _ m' => (mem_pick A C m').elim .inl (fun m'' => .inr (.tail _ m''))

theorem mem_of_pick {B D : Blk N} : (A C : List (Blk N)) → D ∈ A ++ C → D ∈ A ++ B :: C
  | [], _, m => .tail _ m
  | E :: A, C, m => match (show D ∈ E :: (A ++ C) from m) with
    | .head _ => .head _
    | .tail _ m' => .tail _ (mem_of_pick A C m')

theorem len_pick (B : Blk N) : (A C : List (Blk N)) → (A ++ B :: C).length = (A ++ C).length + 1
  | [], _ => rfl
  | _ :: A, C => by
    show (A ++ B :: C).length + 1 = (A ++ C).length + 1 + 1
    rw [len_pick B A C]

/-! ## the initial state: one block per axiom link -/

theorem lab_ax (hw : WF N) {u k : Nat} (hu : u < N.n) (hk : N.kd u = .atm) (hl : N.lab u = .pos k) :
    N.lab (N.ax u) = .neg k := by
  rw [(hw.axw u hu hk).2.2.2.2, hl]; rfl

def isPosAt (m : Nat) : Bool :=
  match Nat.decLt m N.n with
  | isFalse _ => false
  | isTrue _ =>
    match N.kd m with
    | .ten => false
    | .par => false
    | .atm =>
      match N.lab m with
      | .pos _ => true
      | .neg _ => false
      | .tensor _ _ => false
      | .par _ _ => false

theorem isPosAt_true {m : Nat} (h : isPosAt N m = true) : m < N.n ∧ N.kd m = .atm ∧ ∃ k, N.lab m = .pos k := by
  revert h
  unfold isPosAt
  match Nat.decLt m N.n with
  | isFalse _ => exact fun h => Bool.noConfusion h
  | isTrue hm =>
    match hk : N.kd m with
    | .ten => exact fun h => Bool.noConfusion h
    | .par => exact fun h => Bool.noConfusion h
    | .atm =>
      match hl : N.lab m with
      | .pos k => exact fun _ => ⟨hm, rfl, k, rfl⟩
      | .neg _ => exact fun h => Bool.noConfusion h
      | .tensor _ _ => exact fun h => Bool.noConfusion h
      | .par _ _ => exact fun h => Bool.noConfusion h

theorem isPosAt_false {m k : Nat} (h : isPosAt N m = false) (hm : m < N.n) (hk : N.kd m = .atm) (hl : N.lab m = .pos k) :
    False := by
  revert h
  unfold isPosAt
  match Nat.decLt m N.n with
  | isFalse h' => exact absurd hm h'
  | isTrue _ =>
    rw [hk]
    show (match N.lab m with
      | .pos _ => true
      | .neg _ => false
      | .tensor _ _ => false
      | .par _ _ => false) = false → False
    rw [hl]
    exact fun h => Bool.noConfusion h

def initB : Nat → List (Blk N)
  | 0 => []
  | m + 1 =>
    match isPosAt N m with
    | true => ⟨[m, N.ax m], [m, N.ax m]⟩ :: initB m
    | false => initB m

theorem initB_t {m : Nat} (h : isPosAt N m = true) : initB N (m + 1) = ⟨[m, N.ax m], [m, N.ax m]⟩ :: initB N m := by
  show (match isPosAt N m with
    | true => (⟨[m, N.ax m], [m, N.ax m]⟩ : Blk N) :: initB N m
    | false => initB N m) = _
  rw [h]

theorem initB_f {m : Nat} (h : isPosAt N m = false) : initB N (m + 1) = initB N m := by
  show (match isPosAt N m with
    | true => (⟨[m, N.ax m], [m, N.ax m]⟩ : Blk N) :: initB N m
    | false => initB N m) = _
  rw [h]

theorem mem2 {x a b : Nat} (h : x ∈ [a, b]) : x = a ∨ x = b :=
  match h with
  | .head _ => .inl rfl
  | .tail _ (.head _) => .inr rfl
  | .tail _ (.tail _ m) => nomatch m

def ISpec (m : Nat) : Prop :=
  (∀ B, B ∈ initB N m → ∃ u k, u < m ∧ u < N.n ∧ N.kd u = .atm ∧ N.lab u = .pos k ∧ B.vs = [u, N.ax u] ∧
      B.ds = [u, N.ax u]) ∧ Disj N (initB N m) ∧
    (∀ v k, v < N.n → N.kd v = .atm → ((N.lab v = .pos k ∧ v < m) ∨ (N.lab v = .neg k ∧ N.ax v < m)) →
      inAny N v (initB N m) = true)

theorem keep {m : Nat} (ih : ISpec N m) (L : List (Blk N)) (e : L = initB N m)
    (hno : ∀ v k, v < N.n → N.kd v = .atm → ¬ ((N.lab v = .pos k ∧ v = m) ∨ (N.lab v = .neg k ∧ N.ax v = m))) :
    (∀ B, B ∈ L → ∃ u k, u < m + 1 ∧ u < N.n ∧ N.kd u = .atm ∧ N.lab u = .pos k ∧ B.vs = [u, N.ax u] ∧
      B.ds = [u, N.ax u]) ∧ Disj N L ∧
    (∀ v k, v < N.n → N.kd v = .atm → ((N.lab v = .pos k ∧ v < m + 1) ∨ (N.lab v = .neg k ∧ N.ax v < m + 1)) →
      inAny N v L = true) := by
  rw [e]
  refine ⟨fun B hB => match ih.1 B hB with
    | ⟨u, k, h1, h2⟩ => ⟨u, k, Nat.lt_succ_of_lt h1, h2⟩, ih.2.1, fun v k hv hk h => ih.2.2 v k hv hk ?_⟩
  cases h with
  | inl h' => cases Nat.lt_or_ge v m with
    | inl hl => exact .inl ⟨h'.1, hl⟩
    | inr hg => exact absurd (.inl ⟨h'.1, Nat.le_antisymm (Nat.le_of_lt_succ h'.2) hg⟩) (hno v k hv hk)
  | inr h' => cases Nat.lt_or_ge (N.ax v) m with
    | inl hl => exact .inr ⟨h'.1, hl⟩
    | inr hg => exact absurd (.inr ⟨h'.1, Nat.le_antisymm (Nat.le_of_lt_succ h'.2) hg⟩) (hno v k hv hk)

theorem fresh (hw : WF N) {m k : Nat} (ih : ISpec N m) (hm : m < N.n) (hk : N.kd m = .atm) (hl : N.lab m = .pos k)
    (x : Nat) (hx : x ∈ [m, N.ax m]) : inAny N x (initB N m) = false := by
  match hb : inAny N x (initB N m) with
  | false => rfl
  | true =>
    match inAny_mem N hb with
    | ⟨B, hB, hxB⟩ =>
    match ih.1 B hB with
    | ⟨u, j, hum, hun, huk, hul, hvs, _⟩ =>
    rw [hvs] at hxB
    have hlax := lab_ax N hw hm hk hl
    have hulax := lab_ax N hw hun huk hul
    exact (mem2 hx).elim
      (fun ex => (mem2 hxB).elim
        (fun eu => by have e : u = m := eu.symm.trans ex; rw [e] at hum; exact absurd hum (Nat.lt_irrefl m))
        (fun eu => by rw [ex] at eu; rw [eu, hulax] at hl; exact F.noConfusion hl))
      (fun ex => (mem2 hxB).elim
        (fun eu => by rw [ex] at eu; rw [← eu, hlax] at hul; exact F.noConfusion hul)
        (fun eu => by
          rw [ex] at eu
          have e2 : m = u := by
            rw [← (hw.axw m hm hk).2.2.1, eu, (hw.axw u hun huk).2.2.1]
          exact absurd (e2 ▸ hum) (Nat.lt_irrefl m)))

theorem initB_spec (hw : WF N) : (m : Nat) → ISpec N m
  | 0 => ⟨(fun _ m => nomatch m), trivial, fun _ _ _ _ h => h.elim (fun h' => absurd h'.2 (Nat.not_lt_zero _))
      (fun h' => absurd h'.2 (Nat.not_lt_zero _))⟩
  | m + 1 => by
    have ih := initB_spec hw m
    unfold ISpec
    match hp : isPosAt N m with
    | false =>
      rw [initB_f N hp]
      exact keep N ih _ rfl (fun v k hv hkv h => h.elim
        (fun h' => isPosAt_false N hp (h'.2 ▸ hv) (h'.2 ▸ hkv) (h'.2 ▸ h'.1))
        (fun h' => by
          have hax := hw.axw v hv hkv
          have hl2 : N.lab (N.ax v) = .pos k := by rw [hax.2.2.2.2, h'.1]; rfl
          exact isPosAt_false N hp (h'.2 ▸ hax.1) (h'.2 ▸ hax.2.2.2.1) (h'.2 ▸ hl2)))
    | true =>
      rw [initB_t N hp]
      match isPosAt_true N hp with
      | ⟨hm, hk, k, hl⟩ =>
      refine ⟨fun B hB => ?_, ⟨fresh N hw ih hm hk hl, ih.2.1⟩, fun v j hv hkv h => ?_⟩
      · cases hB with
        | head => exact ⟨m, k, Nat.lt_succ_self m, hm, hk, hl, rfl, rfl⟩
        | tail _ m' => match ih.1 B m' with
          | ⟨u, k', h1, h2⟩ => exact ⟨u, k', Nat.lt_succ_of_lt h1, h2⟩
      · show (inl v [m, N.ax m] || inAny N v (initB N m)) = true
        cases h with
        | inl h' => cases Nat.lt_or_ge v m with
          | inl hlt => rw [ih.2.2 v j hv hkv (.inl ⟨h'.1, hlt⟩)]; cases inl v [m, N.ax m] <;> rfl
          | inr hg =>
            have e : v = m := Nat.le_antisymm (Nat.le_of_lt_succ h'.2) hg
            rw [inl_of_mem (show v ∈ [m, N.ax m] from e ▸ .head _)]; rfl
        | inr h' => cases Nat.lt_or_ge (N.ax v) m with
          | inl hlt => rw [ih.2.2 v j hv hkv (.inr ⟨h'.1, hlt⟩)]; cases inl v [m, N.ax m] <;> rfl
          | inr hg =>
            have e : N.ax v = m := Nat.le_antisymm (Nat.le_of_lt_succ h'.2) hg
            have e' : v = N.ax m := by rw [← e, (hw.axw v hv hkv).2.2.1]
            rw [inl_of_mem (show v ∈ [m, N.ax m] from e' ▸ .tail _ (.head _))]; rfl

theorem w_atm {v : Nat} (hk : N.kd v = .atm) (h : v < N.ax v) : w N v = 1 := by
  unfold w; rw [hk]
  show (match Nat.decLt v (N.ax v) with
    | isTrue _ => 1
    | isFalse _ => 0) = 1
  match Nat.decLt v (N.ax v) with
  | isTrue _ => rfl
  | isFalse h' => exact absurd h h'

theorem w_atm0 {v : Nat} (hk : N.kd v = .atm) (h : ¬ v < N.ax v) : w N v = 0 := by
  unfold w; rw [hk]
  show (match Nat.decLt v (N.ax v) with
    | isTrue _ => 1
    | isFalse _ => 0) = 0
  match Nat.decLt v (N.ax v) with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

theorem mem_one {x a : Nat} (h : x ∈ [a]) : x = a :=
  match h with
  | .head _ => rfl

theorem axblk_inv (hw : WF N) {u k : Nat} (hu : u < N.n) (hk : N.kd u = .atm) (hl : N.lab u = .pos k) :
    BInv N ⟨[u, N.ax u], [u, N.ax u]⟩ :=
  have hax := hw.axw u hu hk
  have notc : ∀ v, v ∈ [u, N.ax u] → ¬ (N.kd v = .ten ∨ N.kd v = .par) := fun v hv hc => (mem2 hv).elim
    (fun e => by rw [e, hk] at hc; exact hc.elim (fun e' => Kd.noConfusion e') (fun e' => Kd.noConfusion e'))
    (fun e => by rw [e, hax.2.2.2.1] at hc; exact hc.elim (fun e' => Kd.noConfusion e') (fun e' => Kd.noConfusion e'))
  have ndp : Nd [u, N.ax u] := ⟨fun m => hax.2.1 (mem_one m).symm, (fun m => nomatch m), trivial⟩
  { rz := ⟨Rz.ax u (N.ax u) k hk rfl hl (lab_ax N hw hu hk hl)⟩
    nd := ndp
    dnd := ndp
    lt := fun x hx => (mem2 hx).elim (fun e => e ▸ hu) (fun e => e ▸ hax.1)
    clc := fun v hv hc => absurd hc (notc v hv)
    cax := fun v hv _ => (mem2 hv).elim (fun e => by rw [e]; exact .tail _ (.head _))
      (fun e => by rw [e, hax.2.2.1]; exact .head _)
    door := fun x => ⟨fun hx => ⟨hx, fun p hp hpm => notc p hpm hp.2.1⟩, fun h => h.1⟩
    cnt := by
      show w N u + (w N (N.ax u) + 0) + 1 = 1 + (1 + 0)
      cases Nat.lt_or_ge u (N.ax u) with
      | inl hlt =>
        rw [w_atm N hk hlt, w_atm0 N hax.2.2.2.1 (by rw [hax.2.2.1]; exact Nat.not_lt_of_gt hlt)]
      | inr hge =>
        have hgt : N.ax u < u := Nat.lt_of_le_of_ne hge hax.2.1
        rw [w_atm0 N hk (Nat.not_lt_of_gt hgt), w_atm N hax.2.2.2.1 (by rw [hax.2.2.1]; exact hgt)] }

theorem init_inv (hw : WF N) : Inv N (initB N N.n) :=
  have sp := initB_spec N hw N.n
  { blk := fun B hB => match sp.1 B hB with
      | ⟨u, k, _, hu, hk, hl, hvs, hds⟩ => by
        have e : B = ⟨[u, N.ax u], [u, N.ax u]⟩ := by
          match B, hvs, hds with
          | ⟨_, _⟩, rfl, rfl => rfl
        rw [e]; exact axblk_inv N hw hu hk hl
    disj := sp.2.1
    atoms := fun v hv hk => match hw.atl v hv hk with
      | ⟨k, .inl hl⟩ => sp.2.2 v k hv hk (.inl ⟨hl, hv⟩)
      | ⟨k, .inr hl⟩ => sp.2.2 v k hv hk (.inr ⟨hl, (hw.axw v hv hk).1⟩) }

end SQ

end Found

#print axioms Found.SQ.nd_app
#print axioms Found.SQ.inAny_pick
#print axioms Found.SQ.disj_pick
#print axioms Found.SQ.mem_pick
#print axioms Found.SQ.initB_spec
#print axioms Found.SQ.init_inv
#print axioms Found.SQ.nd_app_l
#print axioms Found.SQ.nd_app_r
#print axioms Found.SQ.nd_app_disj
#print axioms Found.SQ.nd_single
#print axioms Found.SQ.split_blk
#print axioms Found.SQ.inAny_app
#print axioms Found.SQ.or_false_l
#print axioms Found.SQ.or_false_r
#print axioms Found.SQ.mem_of_pick
#print axioms Found.SQ.len_pick
#print axioms Found.SQ.lab_ax
#print axioms Found.SQ.isPosAt_true
#print axioms Found.SQ.isPosAt_false
#print axioms Found.SQ.initB_t
#print axioms Found.SQ.initB_f
#print axioms Found.SQ.mem2
#print axioms Found.SQ.keep
#print axioms Found.SQ.fresh
#print axioms Found.SQ.w_atm
#print axioms Found.SQ.w_atm0
#print axioms Found.SQ.mem_one
#print axioms Found.SQ.axblk_inv
