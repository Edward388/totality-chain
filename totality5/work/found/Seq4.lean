/-
  T179, sequentialization, part 4. found/Seq4 — progress: in a correct net,
  a parsing state with two or more blocks, or with an unprocessed vertex,
  has a ready link: a ⊗ whose premises lie in different blocks, or a ⅋
  whose premises lie in one block.
  * one block: a lowest unprocessed vertex has processed premises; a ⊗ is
    impossible since #(unprocessed ⊗) + 1 = #blocks;
  * several blocks: if nothing is ready, every block B meets an unprocessed
    ⊗ (switch every ⅋ away from B; the switching graph is connected, so an
    edge leaves B), different blocks meet different ⊗, hence
    #(unprocessed ⊗) ≥ #blocks — impossible.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Seq3
import found.ClassicalPoint

namespace Found

namespace SQ

open PN

variable (N : Net)

/-! ## blocks and membership -/

theorem inAny_mem {x : Nat} : {Bs : List (Blk N)} → inAny N x Bs = true → ∃ B, B ∈ Bs ∧ x ∈ B.vs
  | [], h => Bool.noConfusion h
  | B :: Bs, h => by
    match hb : inl x B.vs with
    | true => exact ⟨B, .head _, mem_of_inl hb⟩
    | false =>
      have h' : inAny N x Bs = true := by
        have : (inl x B.vs || inAny N x Bs) = true := h
        rw [hb] at this; exact this
      match inAny_mem h' with
      | ⟨C, hC, hx⟩ => exact ⟨C, .tail _ hC, hx⟩

theorem mem_inAny {x : Nat} : {Bs : List (Blk N)} → {B : Blk N} → B ∈ Bs → x ∈ B.vs → inAny N x Bs = true
  | _ :: _, _, .head _, hx => by show (inl x _ || _) = true; rw [inl_of_mem hx]; rfl
  | C :: _, _, .tail _ m, hx => by
    show (inl x C.vs || _) = true
    rw [mem_inAny m hx]
    cases inl x C.vs <;> rfl

theorem disj_same {x : Nat} : {Bs : List (Blk N)} → Disj N Bs → {B C : Blk N} → B ∈ Bs → C ∈ Bs →
    x ∈ B.vs → x ∈ C.vs → B = C
  | _ :: _, _, _, _, .head _, .head _, _, _ => rfl
  | _ :: _, hd, _, _, .head _, .tail _ mC, hB, hC => absurd (mem_inAny N mC hC) (by rw [hd.1 _ hB]; exact fun e => Bool.noConfusion e)
  | _ :: _, hd, _, _, .tail _ mB, .head _, hB, hC => absurd (mem_inAny N mB hB) (by rw [hd.1 _ hC]; exact fun e => Bool.noConfusion e)
  | _ :: _, hd, _, _, .tail _ mB, .tail _ mC, hB, hC => disj_same hd.2 mB mC hB hC

/-! ## sums -/

theorem sumR_mono {f g : Nat → Nat} : (n : Nat) → (∀ v, v < n → f v ≤ g v) → sumR f n ≤ sumR g n
  | 0, _ => Nat.le_refl 0
  | k + 1, h => Nat.add_le_add (sumR_mono k (fun v hv => h v (Nat.lt_succ_of_lt hv))) (h k (Nat.lt_succ_self k))

theorem sumL_const (L : List Nat) : sumL (fun _ => 1) L = L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => show 1 + sumL _ L = L.length + 1; rw [ih, Nat.add_comm]

/-- a list without repetitions inside {v | g v = 1} is at most Σ g -/
theorem nd_le (g : Nat → Nat) (n : Nat) (L : List Nat) (hd : Nd L) (hl : AllLt n L)
    (h1 : ∀ x, x ∈ L → g x = 1) : L.length ≤ sumR g n := by
  have e1 : sumR (fun v => cond (inl v L) (g v) 0) n = L.length := by
    rw [sumR_mem g n L hd hl, ← sumL_const L]
    induction L with
    | nil => rfl
    | cons a L ih =>
      show g a + sumL g L = 1 + sumL _ L
      rw [h1 a (.head _), ih hd.2 (fun x m => hl x (.tail _ m)) (fun x m => h1 x (.tail _ m))]
  rw [← e1]
  exact sumR_mono n (fun v _ => by
    cases inl v L with
    | true => exact Nat.le_refl _
    | false => exact Nat.zero_le _)

theorem single_le (g : Nat → Nat) {x : Nat} : (n : Nat) → x < n → g x ≤ sumR g n
  | 0, h => absurd h (Nat.not_lt_zero x)
  | k + 1, h => by
    show g x ≤ sumR g k + g k
    cases Nat.lt_or_ge x k with
    | inl hl => exact Nat.le_trans (single_le g k hl) (Nat.le_add_right _ _)
    | inr hg =>
      have e : x = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]; exact Nat.le_add_left _ _

/-! ## ready links -/

def ReadyT (Bs : List (Blk N)) (T : Nat) : Prop :=
  T < N.n ∧ inAny N T Bs = false ∧ N.kd T = .ten ∧ inAny N (N.lc T) Bs = true ∧ inAny N (N.rc T) Bs = true ∧
    ¬ ∃ B, B ∈ Bs ∧ N.lc T ∈ B.vs ∧ N.rc T ∈ B.vs

def ReadyP (Bs : List (Blk N)) (P : Nat) : Prop :=
  P < N.n ∧ inAny N P Bs = false ∧ N.kd P = .par ∧ ∃ B, B ∈ Bs ∧ N.lc P ∈ B.vs ∧ N.rc P ∈ B.vs

def fsz : F → Nat
  | .pos _ => 0
  | .neg _ => 0
  | .tensor a b => fsz a + fsz b + 1
  | .par a b => fsz a + fsz b + 1

theorem unproc_comp {Bs : List (Blk N)} (hi : Inv N Bs) {v : Nat} (hv : v < N.n)
    (hu : inAny N v Bs = false) : N.kd v = .ten ∨ N.kd v = .par := by
  match hk : N.kd v with
  | .atm => exact absurd (hi.atoms v hv hk) (by rw [hu]; exact fun e => Bool.noConfusion e)
  | .ten => exact .inl rfl
  | .par => exact .inr rfl

/-- a lowest unprocessed vertex -/
theorem frontier (hw : WF N) {Bs : List (Blk N)} (hi : Inv N Bs) : (m : Nat) → ∀ v, v < N.n → inAny N v Bs = false →
    fsz (N.lab v) ≤ m → ∃ u, u < N.n ∧ inAny N u Bs = false ∧ inAny N (N.lc u) Bs = true ∧ inAny N (N.rc u) Bs = true
  | m, v, hv, hu, hm => by
    have hc := unproc_comp N hi hv hu
    have hch := hw.ch v hv hc
    have hsz : fsz (N.lab (N.lc v)) < fsz (N.lab v) ∧ fsz (N.lab (N.rc v)) < fsz (N.lab v) := by
      cases hc with
      | inl ht =>
        rw [hw.labT v hv ht]
        exact ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _), Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩
      | inr hp =>
        rw [hw.labP v hv hp]
        exact ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _), Nat.lt_succ_of_le (Nat.le_add_left _ _)⟩
    match m with
    | 0 => exact absurd (Nat.lt_of_lt_of_le hsz.1 hm) (Nat.not_lt_zero _)
    | m + 1 =>
      match hl : inAny N (N.lc v) Bs with
      | false => exact frontier hw hi m (N.lc v) hch.1 hl (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsz.1 hm))
      | true =>
        match hr : inAny N (N.rc v) Bs with
        | false => exact frontier hw hi m (N.rc v) hch.2.1 hr (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hsz.2 hm))
        | true => exact ⟨v, hv, hu, hl, hr⟩

/-! ## pigeonhole over blocks -/

def NEB (Bs : List (Blk N)) : Prop := ∀ B, B ∈ Bs → ∃ x, x ∈ B.vs

theorem pig (R : Blk N → Nat → Prop) (Q : Nat → Prop) (hQ : ∀ B t, R B t → Q t) : (Bs : List (Blk N)) →
    Disj N Bs → NEB N Bs → (∀ B, B ∈ Bs → ∃ t, R B t) →
    (∀ B C t, B ∈ Bs → C ∈ Bs → R B t → R C t → B = C) →
    ∃ L : List Nat, Nd L ∧ L.length = Bs.length ∧ ∀ x, x ∈ L → Q x ∧ ∃ C, C ∈ Bs ∧ R C x
  | [], _, _, _, _ => ⟨[], trivial, rfl, fun _ m => nomatch m⟩
  | B :: Bs, hd, hn, ex, inj =>
    match pig R Q hQ Bs hd.2 (fun C m => hn C (.tail _ m)) (fun C m => ex C (.tail _ m))
        (fun C D t mC mD => inj C D t (.tail _ mC) (.tail _ mD)) with
    | ⟨L, hL, hlen, hx⟩ => match ex B (.head _) with
      | ⟨t, ht⟩ => ⟨t :: L, ⟨fun m => match hx t m with
          | ⟨_, C, hC, hCt⟩ =>
            have e : B = C := inj B C t (.head _) (.tail _ hC) ht hCt
            match hn B (.head _) with
            | ⟨y, hy⟩ => absurd (mem_inAny N hC (e ▸ hy)) (by rw [hd.1 y hy]; exact fun e => Bool.noConfusion e), hL⟩,
        by show L.length + 1 = Bs.length + 1; rw [hlen],
        fun x m => match m with
          | .head _ => ⟨hQ B _ ht, B, .head _, ht⟩
          | .tail _ m' => match hx x m' with
            | ⟨q, C, hC, hCx⟩ => ⟨q, C, .tail _ hC, hCx⟩⟩

theorem other_vertex : {Bs : List (Blk N)} → Disj N Bs → NEB N Bs → 2 ≤ Bs.length → {B : Blk N} → B ∈ Bs →
    ∃ y, inAny N y Bs = true ∧ inl y B.vs = false
  | B1 :: B2 :: rest, hd, hn, _, _, .head _ => match hn B2 (.tail _ (.head _)) with
    | ⟨y, hy⟩ => ⟨y, mem_inAny N (.tail _ (.head _)) hy, inl_false (fun hyB => absurd (mem_inAny N (.head _) hy)
        (by rw [hd.1 y hyB]; exact fun e => Bool.noConfusion e))⟩
  | B1 :: _ :: _, hd, hn, _, _, .tail _ m => match hn B1 (.head _) with
    | ⟨y, hy⟩ => ⟨y, mem_inAny N (.head _) hy, inl_false (fun hyB => absurd (mem_inAny N m hyB)
        (by rw [hd.1 y hy]; exact fun e => Bool.noConfusion e))⟩
  | [], _, _, h, _, _ => absurd h (by exact Nat.not_succ_le_zero 1)
  | [_], _, _, h, _, _ => absurd h (by exact Nat.not_succ_le_self 1)

theorem neb_of {Bs : List (Blk N)} (hi : Inv N Bs) : NEB N Bs := fun B m => by
  have hc := (hi.blk B m).cnt
  match hv : B.vs with
  | [] => rw [hv] at hc; exact absurd hc (fun e => Nat.noConfusion e)
  | x :: _ => exact ⟨x, .head _⟩

theorem one_block {α : Type} : {Bs : List α} → Bs.length < 2 → {a b : α} → a ∈ Bs → b ∈ Bs → a = b
  | [_], _, _, _, .head _, .head _ => rfl
  | [_], _, _, _, .head _, .tail _ m => nomatch m
  | [_], _, _, _, .tail _ m, _ => nomatch m
  | _ :: _ :: _, h, _, _, _, _ => absurd h (Nat.not_lt_of_le (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))))

/-! ## progress -/

def Adj (T : Nat) (B : Blk N) (Bs : List (Blk N)) : Prop :=
  T < N.n ∧ inAny N T Bs = false ∧ N.kd T = .ten ∧ (N.lc T ∈ B.vs ∨ N.rc T ∈ B.vs)

def swB (B : Blk N) (y : Nat) : Bool := !inl (N.lc y) B.vs

theorem progress (K : CP.Classical') (hw : WF N) (hc : Correct N) {Bs : List (Blk N)} (hi : Inv N Bs)
    (hne : 2 ≤ Bs.length ∨ ∃ v, v < N.n ∧ inAny N v Bs = false) :
    (∃ T, ReadyT N Bs T) ∨ (∃ P, ReadyP N Bs P) :=
  (K.lem (∃ T, ReadyT N Bs T)).elim .inl (fun nT => (K.lem (∃ P, ReadyP N Bs P)).elim .inr (fun nP => by
    have hcnt := count_ten N hc hi
    have hn := neb_of N hi
    let ind : Nat → Nat := fun v => cond (!inAny N v Bs) (cond (isTen N v) 1 0) 0
    have ind1 : ∀ v, inAny N v Bs = false → N.kd v = .ten → ind v = 1 := fun v hu ht => by
      show cond (!inAny N v Bs) (cond (isTen N v) 1 0) 0 = 1
      rw [hu]; unfold isTen; rw [ht]; rfl
    cases Nat.lt_or_ge Bs.length 2 with
    | inl hk =>
      -- at most one block: a lowest unprocessed vertex is ready
      have hv : ∃ v, v < N.n ∧ inAny N v Bs = false := hne.elim (fun h => absurd h (Nat.not_le_of_gt hk)) id
      match hv with
      | ⟨v, hvn, hvu⟩ =>
      match frontier N hw hi (fsz (N.lab v)) v hvn hvu (Nat.le_refl _) with
      | ⟨u, hun, huu, hl, hr⟩ =>
      match inAny_mem N hl, inAny_mem N hr with
      | ⟨B1, hB1, hlB⟩, ⟨B2, hB2, hrB⟩ =>
      have e12 : B1 = B2 := one_block hk hB1 hB2
      cases unproc_comp N hi hun huu with
      | inl ht =>
        have h1 : 1 ≤ sumR ind N.n := by
          have := single_le ind N.n hun
          rw [ind1 u huu ht] at this; exact this
        exact absurd (hcnt ▸ Nat.succ_le_succ h1 : 2 ≤ Bs.length) (Nat.not_le_of_gt hk)
      | inr hp => exact (nP ⟨u, hun, huu, hp, B1, hB1, hlB, e12 ▸ hrB⟩).elim
    | inr hk =>
      -- several blocks: each meets its own unprocessed ⊗
      have adj : ∀ B, B ∈ Bs → ∃ T, Adj N T B Bs := fun B hB => by
        match hn B hB, other_vertex N hi.disj hn hk hB with
        | ⟨x, hx⟩, ⟨y, hy, hyB⟩ =>
        match inAny_mem N hy with
        | ⟨C, hC, hyC⟩ =>
        have hxn : x < N.n := (hi.blk B hB).lt x hx
        have hyn : y < N.n := (hi.blk C hC).lt y hyC
        match exit N (swB N B) (fun v => inl v B.vs) (hc.conn (swB N B) x y hxn hyn) (inl_of_mem hx) hyB with
        | ⟨a, b, ha, hb, e⟩ =>
        have haB : a ∈ B.vs := mem_of_inl ha
        have hbB : ¬ b ∈ B.vs := fun m => absurd (inl_of_mem m) (by rw [hb]; exact fun e => Bool.noConfusion e)
        cases e with
        | inl e =>
          cases e with
          | inl e =>
            have hbu : inAny N b Bs = false := by
              match hbp : inAny N b Bs with
              | false => rfl
              | true =>
                match inAny_mem N hbp with
                | ⟨D, hD, hbD⟩ =>
                  have hcl := (hi.blk D hD).clc b hbD e.1.2.1
                  have haD : a ∈ D.vs := e.1.2.2.elim (fun h => h ▸ hcl.1) (fun h => h ▸ hcl.2)
                  exact absurd (disj_same N hi.disj hB hD haB haD ▸ hbD) hbB
            cases e.2 with
            | inl ht => exact ⟨b, e.1.1, hbu, ht, e.1.2.2.elim (fun h => .inl (h ▸ haB)) (fun h => .inr (h ▸ haB))⟩
            | inr hp =>
              have hsel : a = cond (!inl (N.lc b) B.vs) (N.lc b) (N.rc b) := hp.2
              match hlb : inl (N.lc b) B.vs with
              | true =>
                rw [hlb] at hsel
                have hsel' : a = N.rc b := hsel
                exact absurd ⟨b, e.1.1, hbu, hp.1, B, hB, mem_of_inl hlb, hsel' ▸ haB⟩ nP
              | false =>
                rw [hlb] at hsel
                have hsel' : a = N.lc b := hsel
                exact absurd (hlb.symm.trans (inl_of_mem (hsel' ▸ haB))) (fun e => Bool.noConfusion e)
          | inr e => exact absurd (e.2.2 ▸ (hi.blk B hB).cax a haB e.2.1) hbB
        | inr e =>
          cases e with
          | inl e =>
            have hcl := (hi.blk B hB).clc a haB e.1.2.1
            exact absurd (e.1.2.2.elim (fun h => h ▸ hcl.1) (fun h => h ▸ hcl.2)) hbB
          | inr e =>
            match inAny_mem N (hi.atoms b e.1 e.2.1) with
            | ⟨D, hD, hbD⟩ =>
              have haD : a ∈ D.vs := e.2.2 ▸ (hi.blk D hD).cax b hbD e.2.1
              exact absurd (disj_same N hi.disj hD hB haD haB ▸ hbD) hbB
      have uniq : ∀ B C T, B ∈ Bs → C ∈ Bs → Adj N T B Bs → Adj N T C Bs → B = C := fun B C T hB hC h1 h2 => by
        have two : ∀ X Y, X ∈ Bs → Y ∈ Bs → N.lc T ∈ X.vs → N.rc T ∈ Y.vs → X = Y := fun X Y hX hY hl hr =>
          match K.lem (∃ D, D ∈ Bs ∧ N.lc T ∈ D.vs ∧ N.rc T ∈ D.vs) with
          | .inl ⟨D, hD, hlD, hrD⟩ => (disj_same N hi.disj hX hD hl hlD).trans (disj_same N hi.disj hD hY hrD hr)
          | .inr hno => absurd ⟨T, h1.1, h1.2.1, h1.2.2.1, mem_inAny N hX hl, mem_inAny N hY hr, hno⟩ nT
        cases h1.2.2.2 with
        | inl hl => cases h2.2.2.2 with
          | inl hl' => exact disj_same N hi.disj hB hC hl hl'
          | inr hr' => exact two B C hB hC hl hr'
        | inr hr => cases h2.2.2.2 with
          | inl hl' => exact (two C B hC hB hl' hr).symm
          | inr hr' => exact disj_same N hi.disj hB hC hr hr'
      match pig N (fun B T => Adj N T B Bs) (fun t => t < N.n ∧ ind t = 1)
          (fun _ t h => ⟨h.1, ind1 t h.2.1 h.2.2.1⟩) Bs hi.disj hn adj uniq with
      | ⟨L, hL, hlen, hx⟩ =>
        have hle := nd_le ind N.n L hL (fun x m => (hx x m).1.1) (fun x m => (hx x m).1.2)
        rw [hlen] at hle
        exact absurd (hcnt ▸ hle) (Nat.not_succ_le_self _)))

end SQ

end Found

#print axioms Found.SQ.disj_same
#print axioms Found.SQ.nd_le
#print axioms Found.SQ.frontier
#print axioms Found.SQ.pig
#print axioms Found.SQ.progress
#print axioms Found.SQ.inAny_mem
#print axioms Found.SQ.mem_inAny
#print axioms Found.SQ.sumR_mono
#print axioms Found.SQ.sumL_const
#print axioms Found.SQ.single_le
#print axioms Found.SQ.unproc_comp
#print axioms Found.SQ.other_vertex
#print axioms Found.SQ.neb_of
#print axioms Found.SQ.one_block
