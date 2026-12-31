/-
  T179, sequentialization, part 6. found/Seq6 — the parsing steps and
  Danos–Regnier sequentialization: every correct MLL proof structure is the
  proof net of a derivation. A ready ⅋ joins its block; a ready ⊗ merges
  the two blocks of its premises; by the progress lemma (found/Seq4) the
  parse goes on until one block holds every vertex; its realization is a
  derivation built from exactly the links of the net, whose conclusions
  are the vertices with no link below.

  Lean 4 core only, hand-written proofs, no axioms.
  Classical point: K (case distinctions of the progress lemma), as a parameter.
-/
import found.Seq5

namespace Found

namespace SQ

open PN

variable (N : Net)

/-! ## list tools -/

theorem sumL_app (f : Nat → Nat) : (a b : List Nat) → sumL f (a ++ b) = sumL f a + sumL f b
  | [], b => (Nat.zero_add _).symm
  | x :: a, b => by
    show f x + sumL f (a ++ b) = f x + sumL f a + sumL f b
    rw [sumL_app f a b, Nat.add_assoc]

theorem mem_swap_end (a b : List Nat) (x z : Nat) : z ∈ a ++ b ++ [x] ↔ z ∈ a ++ [x] ++ b :=
  ⟨fun h => ((mem_app_iff _ _).1 h).elim
      (fun h' => ((mem_app_iff a b).1 h').elim (fun m => (mem_app_iff _ _).2 (.inl ((mem_app_iff _ _).2 (.inl m))))
        (fun m => (mem_app_iff _ _).2 (.inr m)))
      (fun m => (mem_app_iff _ _).2 (.inl ((mem_app_iff _ _).2 (.inr m)))),
   fun h => ((mem_app_iff _ _).1 h).elim
      (fun h' => ((mem_app_iff a [x]).1 h').elim (fun m => (mem_app_iff _ _).2 (.inl ((mem_app_iff _ _).2 (.inl m))))
        (fun m => (mem_app_iff _ _).2 (.inr m)))
      (fun m => (mem_app_iff _ _).2 (.inl ((mem_app_iff _ _).2 (.inr m))))⟩

theorem nd_toEnd (x : Nat) : (a b : List Nat) → Nd (a ++ [x] ++ b) → Nd (a ++ b ++ [x])
  | [], b, h => nd_app b [x] h.2 (nd_single x) (fun _ hy hyx => h.1 ((mem_one hyx) ▸ hy))
  | y :: a, b, h => ⟨fun m => h.1 ((mem_swap_end a b x y).1 m), nd_toEnd x a b h.2⟩

/-- move one conclusion to the end, keeping track of membership and repetition -/
theorem mv {B ds : List Nat} (r : Nonempty (Rz N B ds)) {x : Nat} (hx : x ∈ ds) (hnd : Nd ds) :
    ∃ Γ, (∀ y, y ∈ Γ ++ [x] ↔ y ∈ ds) ∧ Nd (Γ ++ [x]) ∧ Nonempty (Rz N B (Γ ++ [x])) :=
  match split_mem hx, r with
  | ⟨a, b, e⟩, ⟨r'⟩ => ⟨a ++ b, fun y => (mem_swap_end a b x y).trans (by rw [e]),
      nd_toEnd x a b (e ▸ hnd), ⟨toEnd N a x b (castR N e r')⟩⟩

/-- move two conclusions to the end, in this order -/
theorem mv2 {B ds : List Nat} (r : Nonempty (Rz N B ds)) {x y : Nat} (hx : x ∈ ds) (hy : y ∈ ds) (hxy : x ≠ y)
    (hnd : Nd ds) : ∃ Γ, (∀ z, z ∈ Γ ++ [x, y] ↔ z ∈ ds) ∧ Nd (Γ ++ [x, y]) ∧ Nonempty (Rz N B (Γ ++ [x, y])) :=
  match mv N r hx hnd with
  | ⟨Γ1, hm1, hn1, ⟨r1⟩⟩ =>
    have hy1 : y ∈ Γ1 := ((mem_app_iff Γ1 [x]).1 ((hm1 y).2 hy)).elim id (fun m => absurd (mem_one m).symm hxy)
    match split_mem hy1 with
    | ⟨a, b, e⟩ =>
      have e2 : Γ1 ++ [x] = a ++ [y] ++ (b ++ [x]) := by rw [e, app_assocN (a ++ [y]) b [x]]
      have e3 : a ++ (b ++ [x]) ++ [y] = (a ++ b) ++ [x, y] := by
        rw [app_assocN a (b ++ [x]) [y], app_assocN a b [x, y], app_assocN b [x] [y]]; rfl
      ⟨a ++ b, fun z => by
          rw [← e3]
          exact (mem_swap_end a (b ++ [x]) y z).trans (by rw [← e2]; exact hm1 z),
        by rw [← e3]; exact nd_toEnd y a (b ++ [x]) (e2 ▸ hn1),
        ⟨castR N e3 (toEnd N a y (b ++ [x]) (castR N e2 r1))⟩⟩

/-! ## the count of unprocessed vertices -/

def UC (Bs : List (Blk N)) : Nat := sumR (fun v => cond (!inAny N v Bs) 1 0) N.n

theorem uc_step {Bs Bs' : List (Blk N)} {P : Nat} (hP : P < N.n) (hu : inAny N P Bs = false)
    (h : ∀ v, inAny N v Bs' = (inAny N v Bs || eqB v P)) : UC N Bs = UC N Bs' + 1 := by
  have e : sumR (fun v => cond (!inAny N v Bs) 1 0) N.n =
      sumR (fun v => cond (!inAny N v Bs') 1 0 + cond (eqB v P) 1 0) N.n :=
    sumR_congr N.n (fun v _ => by
      rw [h v]
      match he : eqB v P with
      | true => rw [eqB_eq he, hu]; rfl
      | false => cases inAny N v Bs <;> rfl)
  unfold UC
  rw [e, sumR_add, sumR_single (fun _ => 1) P N.n hP]

theorem mem_cons' {x a : Nat} {l : List Nat} (h : x ∈ a :: l) : x = a ∨ x ∈ l :=
  match h with
  | .head _ => .inl rfl
  | .tail _ m => .inr m

theorem memB {D E : Blk N} {l : List (Blk N)} (h : D ∈ E :: l) : D = E ∨ D ∈ l :=
  match h with
  | .head _ => .inl rfl
  | .tail _ m => .inr m

theorem cond_tt (b c : Bool) : cond b true c = (b || c) := by cases b <;> rfl

/-! ## a ready ⅋ joins its block -/

theorem step_par (hw : WF N) {Bs : List (Blk N)} (hi : Inv N Bs) {P : Nat} (hr : ReadyP N Bs P) :
    ∃ Bs', Inv N Bs' ∧ UC N Bs = UC N Bs' + 1 := by
  match hr with
  | ⟨hPn, hPu, hPk, B, hB, hlB, hrB⟩ =>
  match split_blk N hB with
  | ⟨A, C, eBs⟩ =>
  have bi := hi.blk B hB
  have hPB : ¬ P ∈ B.vs := fun m => absurd (mem_inAny N hB m) (by rw [hPu]; exact fun e => Bool.noConfusion e)
  have chP : ∀ c, (c = N.lc P ∨ c = N.rc P) → Child N c P := fun c hc => ⟨hPn, .inr hPk, hc⟩
  have pdoor : ∀ c, (c = N.lc P ∨ c = N.rc P) → c ∈ B.vs → c ∈ B.ds := fun c hc hcB =>
    (bi.door c).2 ⟨hcB, fun u hu huB => hPB ((hw.par1 c u P hu (chP c hc)) ▸ huB)⟩
  have hne : N.lc P ≠ N.rc P := (hw.ch P hPn (.inr hPk)).2.2
  match mv2 N bi.rz (pdoor _ (.inl rfl) hlB) (pdoor _ (.inr rfl) hrB) hne bi.dnd with
  | ⟨Γ, hmΓ, hnΓ, ⟨r⟩⟩ =>
  have inΓ : ∀ x, x ∈ Γ → x ∈ B.ds ∧ x ≠ N.lc P ∧ x ≠ N.rc P := fun x hx =>
    ⟨(hmΓ x).1 ((mem_app_iff _ _).2 (.inl hx)),
     fun e => nd_app_disj Γ [N.lc P, N.rc P] hnΓ x hx (e ▸ .head _),
     fun e => nd_app_disj Γ [N.lc P, N.rc P] hnΓ x hx (e ▸ .tail _ (.head _))⟩
  have parentP : ∀ u, Child N P u → ¬ u ∈ P :: B.vs := fun u hu hm => match hm with
    | .head _ => hPB (hu.2.2.elim (fun e => by rw [e]; exact hlB) (fun e => by rw [e]; exact hrB))
    | .tail _ m => hPB (hu.2.2.elim (fun e => by rw [e]; exact (bi.clc u m hu.2.1).1)
        (fun e => by rw [e]; exact (bi.clc u m hu.2.1).2))
  have bi' : BInv N ⟨P :: B.vs, Γ ++ [P]⟩ :=
    { rz := ⟨Rz.par P hPk (hw.labP P hPn hPk) r⟩
      nd := ⟨hPB, bi.nd⟩
      dnd := nd_app Γ [P] (nd_app_l Γ _ hnΓ) (nd_single P) (fun x hx hxP => hPB ((mem_one hxP) ▸ (bi.door x).1 (inΓ x hx).1 |>.1))
      lt := fun x (hx : x ∈ P :: B.vs) => match hx with
        | .head _ => hPn
        | .tail _ m => bi.lt x m
      clc := fun v (hv : v ∈ P :: B.vs) hc => match hv with
        | .head _ => ⟨.tail _ hlB, .tail _ hrB⟩
        | .tail _ m => ⟨.tail _ (bi.clc v m hc).1, .tail _ (bi.clc v m hc).2⟩
      cax := fun v (hv : v ∈ P :: B.vs) hk => match hv with
        | .head _ => absurd (hPk.symm.trans hk) (fun e => Kd.noConfusion e)
        | .tail _ m => .tail _ (bi.cax v m hk)
      door := fun x => ⟨fun (hx : x ∈ Γ ++ [P]) => ((mem_app_iff Γ [P]).1 hx).elim
          (fun hxΓ =>
            have hd := (bi.door x).1 (inΓ x hxΓ).1
            ⟨.tail _ hd.1, fun u hu (hm : u ∈ P :: B.vs) => match hm with
              | .head _ => hu.2.2.elim (inΓ x hxΓ).2.1 (inΓ x hxΓ).2.2
              | .tail _ m => hd.2 u hu m⟩)
          (fun hxP => by rw [mem_one hxP]; exact ⟨.head _, parentP⟩),
        fun ⟨(hm : x ∈ P :: B.vs), hpar⟩ => (mem_cons' hm).elim
          (fun e => by rw [e]; exact (mem_app_iff Γ [P]).2 (.inr (.head _)))
          (fun m =>
            have hd : x ∈ B.ds := (bi.door x).2 ⟨m, fun u hu huB => hpar u hu (.tail _ huB)⟩
            ((mem_app_iff Γ [N.lc P, N.rc P]).1 ((hmΓ x).2 hd)).elim (fun h => (mem_app_iff Γ [P]).2 (.inl h))
              (fun h => absurd (.head _) (hpar P (chP x ((mem2 h).elim .inl .inr)))))⟩
      cnt := by
        show w N P + sumL (w N) B.vs + 1 = 1 + sumL (fun _ => 1) B.vs
        have hwP : w N P = 1 := by unfold w; rw [hPk]
        rw [hwP, ← bi.cnt, Nat.add_assoc] }
  have dp := disj_pick N B A C (eBs ▸ hi.disj)
  have hPAC : inAny N P (A ++ C) = false := by
    have := hPu; rw [eBs, inAny_pick] at this; exact or_false_r this
  refine ⟨⟨P :: B.vs, Γ ++ [P]⟩ :: (A ++ C), ⟨fun D hD => (memB N hD).elim (fun e => by rw [e]; exact bi')
      (fun m => hi.blk D (eBs ▸ mem_of_pick N A C m)),
    ⟨fun x (hx : x ∈ P :: B.vs) => match hx with
      | .head _ => hPAC
      | .tail _ m => dp.1 x m, dp.2⟩,
    fun v hv hk => by
      have h0 := hi.atoms v hv hk
      rw [eBs, inAny_pick] at h0
      show (cond (eqB v P) true (inl v B.vs) || inAny N v (A ++ C)) = true
      rw [cond_tt]
      cases hb : inl v B.vs with
      | true => cases eqB v P <;> rfl
      | false =>
        rw [hb] at h0
        have h0' : inAny N v (A ++ C) = true := h0
        rw [h0']; cases eqB v P <;> rfl⟩, ?_⟩
  exact uc_step N hPn hPu (fun v => by
    show (cond (eqB v P) true (inl v B.vs) || inAny N v (A ++ C)) = (inAny N v Bs || eqB v P)
    rw [eBs, inAny_pick, cond_tt]
    cases eqB v P <;> cases inl v B.vs <;> cases inAny N v (A ++ C) <;> rfl)

/-! ## a ready ⊗ merges two blocks -/

theorem inl_app (v : Nat) : (a b : List Nat) → inl v (a ++ b) = (inl v a || inl v b)
  | [], _ => rfl
  | x :: a, b => by
    show cond (eqB v x) true (inl v (a ++ b)) = (cond (eqB v x) true (inl v a) || inl v b)
    rw [inl_app v a b]
    cases eqB v x <;> rfl

theorem ar3 (s1 s2 l1 l2 : Nat) (h1 : s1 + 1 = l1) (h2 : s2 + 1 = l2) : 2 + (s1 + s2) + 1 = 1 + (l1 + l2) := by
  rw [← h1, ← h2, Nat.add_comm 2, Nat.add_assoc, Nat.add_comm 1 (s1 + 1 + (s2 + 1)), Nat.add_assoc (s1 + 1),
    Nat.add_assoc s1 1, Nat.add_comm 1 (s2 + 1 + 1), Nat.add_assoc s2 1 1, Nat.add_assoc s1 s2]

theorem step_ten (hw : WF N) {Bs : List (Blk N)} (hi : Inv N Bs) {T : Nat} (hr : ReadyT N Bs T) :
    ∃ Bs', Inv N Bs' ∧ UC N Bs = UC N Bs' + 1 := by
  match hr with
  | ⟨hTn, hTu, hTk, hl, hr', hno⟩ =>
  match inAny_mem N hl, inAny_mem N hr' with
  | ⟨B1, hB1, hlB1⟩, ⟨B2, hB2, hrB2⟩ =>
  match split_blk N hB1 with
  | ⟨A, C, eBs⟩ =>
  have hB2AC : B2 ∈ A ++ C := (mem_pick N A C (eBs ▸ hB2)).elim
    (fun e => absurd ⟨B1, hB1, hlB1, by rw [← e]; exact hrB2⟩ hno) id
  match split_blk N hB2AC with
  | ⟨A', C', e2⟩ =>
  have bi1 := hi.blk B1 hB1
  have bi2 := hi.blk B2 hB2
  have dp1 := disj_pick N B1 A C (eBs ▸ hi.disj)
  have dp2 := disj_pick N B2 A' C' (e2 ▸ dp1.2)
  have d12 : ∀ x, x ∈ B1.vs → ¬ x ∈ B2.vs := fun x h1 h2 =>
    absurd (mem_inAny N hB2AC h2) (by rw [dp1.1 x h1]; exact fun e => Bool.noConfusion e)
  have sub' : ∀ x, inAny N x (A' ++ C') = true → inAny N x (A ++ C) = true := fun x h => by
    rw [e2, inAny_pick, h]; cases inl x B2.vs <;> rfl
  have hTB1 : ¬ T ∈ B1.vs := fun m => absurd (mem_inAny N hB1 m) (by rw [hTu]; exact fun e => Bool.noConfusion e)
  have hTB2 : ¬ T ∈ B2.vs := fun m => absurd (mem_inAny N hB2 m) (by rw [hTu]; exact fun e => Bool.noConfusion e)
  have chT : ∀ c, (c = N.lc T ∨ c = N.rc T) → Child N c T := fun c hc => ⟨hTn, .inl hTk, hc⟩
  have ld : N.lc T ∈ B1.ds := (bi1.door _).2 ⟨hlB1, fun u hu huB => hTB1 ((hw.par1 _ u T hu (chT _ (.inl rfl))) ▸ huB)⟩
  have rd : N.rc T ∈ B2.ds := (bi2.door _).2 ⟨hrB2, fun u hu huB => hTB2 ((hw.par1 _ u T hu (chT _ (.inr rfl))) ▸ huB)⟩
  match mv N bi1.rz ld bi1.dnd, mv N bi2.rz rd bi2.dnd with
  | ⟨Γ, hm1, hn1, ⟨r1⟩⟩, ⟨Δ, hm2, hn2, ⟨r2⟩⟩ =>
  have inΓ : ∀ x, x ∈ Γ → x ∈ B1.ds ∧ x ≠ N.lc T := fun x hx =>
    ⟨(hm1 x).1 ((mem_app_iff _ _).2 (.inl hx)), fun e => nd_app_disj Γ [N.lc T] hn1 x hx (e ▸ .head _)⟩
  have inΔ : ∀ x, x ∈ Δ → x ∈ B2.ds ∧ x ≠ N.rc T := fun x hx =>
    ⟨(hm2 x).1 ((mem_app_iff _ _).2 (.inl hx)), fun e => nd_app_disj Δ [N.rc T] hn2 x hx (e ▸ .head _)⟩
  have inV : ∀ x, x ∈ T :: (B1.vs ++ B2.vs) → x = T ∨ x ∈ B1.vs ∨ x ∈ B2.vs := fun x hx =>
    (mem_cons' hx).elim .inl (fun m => .inr ((mem_app_iff _ _).1 m))
  have parentT : ∀ u, Child N T u → ¬ u ∈ T :: (B1.vs ++ B2.vs) := fun u hu hm =>
    (inV u hm).elim
      (fun e => by
        rw [e] at hu
        exact hu.2.2.elim (fun e' => hTB1 (by rw [e']; exact hlB1)) (fun e' => hTB2 (by rw [e']; exact hrB2)))
      (fun h => h.elim
        (fun m => hTB1 (hu.2.2.elim (fun e => by rw [e]; exact (bi1.clc u m hu.2.1).1)
          (fun e => by rw [e]; exact (bi1.clc u m hu.2.1).2)))
        (fun m => hTB2 (hu.2.2.elim (fun e => by rw [e]; exact (bi2.clc u m hu.2.1).1)
          (fun e => by rw [e]; exact (bi2.clc u m hu.2.1).2))))
  have bi' : BInv N ⟨T :: (B1.vs ++ B2.vs), Γ ++ Δ ++ [T]⟩ :=
    { rz := ⟨Rz.ten T hTk (hw.labT T hTn hTk) r1 r2⟩
      nd := ⟨fun m => ((mem_app_iff _ _).1 m).elim hTB1 hTB2, nd_app _ _ bi1.nd bi2.nd d12⟩
      dnd := nd_app (Γ ++ Δ) [T]
        (nd_app Γ Δ (nd_app_l Γ _ hn1) (nd_app_l Δ _ hn2)
          (fun x hx hxD => d12 x ((bi1.door x).1 (inΓ x hx).1).1 ((bi2.door x).1 (inΔ x hxD).1).1))
        (nd_single T)
        (fun x hx hxT => ((mem_app_iff Γ Δ).1 hx).elim
          (fun h => hTB1 ((mem_one hxT) ▸ ((bi1.door x).1 (inΓ x h).1).1))
          (fun h => hTB2 ((mem_one hxT) ▸ ((bi2.door x).1 (inΔ x h).1).1)))
      lt := fun x (hx : x ∈ T :: (B1.vs ++ B2.vs)) => (inV x hx).elim (fun e => e ▸ hTn)
        (fun h => h.elim (bi1.lt x) (bi2.lt x))
      clc := fun v (hv : v ∈ T :: (B1.vs ++ B2.vs)) hc => (inV v hv).elim
        (fun e => by
          rw [e]
          exact ⟨.tail _ ((mem_app_iff _ _).2 (.inl hlB1)), .tail _ ((mem_app_iff _ _).2 (.inr hrB2))⟩)
        (fun h => h.elim
          (fun m => ⟨.tail _ ((mem_app_iff _ _).2 (.inl (bi1.clc v m hc).1)),
            .tail _ ((mem_app_iff _ _).2 (.inl (bi1.clc v m hc).2))⟩)
          (fun m => ⟨.tail _ ((mem_app_iff _ _).2 (.inr (bi2.clc v m hc).1)),
            .tail _ ((mem_app_iff _ _).2 (.inr (bi2.clc v m hc).2))⟩))
      cax := fun v (hv : v ∈ T :: (B1.vs ++ B2.vs)) hk => (inV v hv).elim
        (fun e => absurd (hTk.symm.trans (e ▸ hk)) (fun e' => Kd.noConfusion e'))
        (fun h => h.elim (fun m => .tail _ ((mem_app_iff _ _).2 (.inl (bi1.cax v m hk))))
          (fun m => .tail _ ((mem_app_iff _ _).2 (.inr (bi2.cax v m hk)))))
      door := fun x => ⟨fun (hx : x ∈ Γ ++ Δ ++ [T]) => ((mem_app_iff (Γ ++ Δ) [T]).1 hx).elim
          (fun h => ((mem_app_iff Γ Δ).1 h).elim
            (fun hxΓ =>
              have hd := (bi1.door x).1 (inΓ x hxΓ).1
              ⟨.tail _ ((mem_app_iff _ _).2 (.inl hd.1)), fun u hu (hm : u ∈ T :: (B1.vs ++ B2.vs)) =>
                (inV u hm).elim
                  (fun e => (e ▸ hu).2.2.elim (inΓ x hxΓ).2 (fun e' => d12 x hd.1 (by rw [e']; exact hrB2)))
                  (fun h' => h'.elim (hd.2 u hu)
                    (fun m => d12 x hd.1 (hu.2.2.elim (fun e => by rw [e]; exact (bi2.clc u m hu.2.1).1)
                      (fun e => by rw [e]; exact (bi2.clc u m hu.2.1).2))))⟩)
            (fun hxΔ =>
              have hd := (bi2.door x).1 (inΔ x hxΔ).1
              ⟨.tail _ ((mem_app_iff _ _).2 (.inr hd.1)), fun u hu (hm : u ∈ T :: (B1.vs ++ B2.vs)) =>
                (inV u hm).elim
                  (fun e => (e ▸ hu).2.2.elim (fun e' => d12 x (by rw [e']; exact hlB1) hd.1) (inΔ x hxΔ).2)
                  (fun h' => h'.elim
                    (fun m => d12 x (hu.2.2.elim (fun e => by rw [e]; exact (bi1.clc u m hu.2.1).1)
                      (fun e => by rw [e]; exact (bi1.clc u m hu.2.1).2)) hd.1)
                    (hd.2 u hu))⟩))
          (fun hxT => by rw [mem_one hxT]; exact ⟨.head _, parentT⟩),
        fun ⟨(hm : x ∈ T :: (B1.vs ++ B2.vs)), hpar⟩ => (inV x hm).elim
          (fun e => by rw [e]; exact (mem_app_iff _ _).2 (.inr (.head _)))
          (fun h => h.elim
            (fun m =>
              have hd : x ∈ B1.ds := (bi1.door x).2 ⟨m, fun u hu huB => hpar u hu (.tail _ ((mem_app_iff _ _).2 (.inl huB)))⟩
              ((mem_app_iff Γ [N.lc T]).1 ((hm1 x).2 hd)).elim
                (fun h' => (mem_app_iff _ _).2 (.inl ((mem_app_iff _ _).2 (.inl h'))))
                (fun h' => absurd (.head _) (hpar T (chT x (.inl (mem_one h'))))))
            (fun m =>
              have hd : x ∈ B2.ds := (bi2.door x).2 ⟨m, fun u hu huB => hpar u hu (.tail _ ((mem_app_iff _ _).2 (.inr huB)))⟩
              ((mem_app_iff Δ [N.rc T]).1 ((hm2 x).2 hd)).elim
                (fun h' => (mem_app_iff _ _).2 (.inl ((mem_app_iff _ _).2 (.inr h'))))
                (fun h' => absurd (.head _) (hpar T (chT x (.inr (mem_one h')))))))⟩
      cnt := by
        show w N T + sumL (w N) (B1.vs ++ B2.vs) + 1 = 1 + sumL (fun _ => 1) (B1.vs ++ B2.vs)
        have hwT : w N T = 2 := by unfold w; rw [hTk]
        rw [hwT, sumL_app, sumL_app]
        exact ar3 _ _ _ _ bi1.cnt bi2.cnt }
  have hTAC : inAny N T (A' ++ C') = false := by
    match h : inAny N T (A' ++ C') with
    | false => rfl
    | true =>
      have h1 := sub' T h
      have h2 := hTu
      rw [eBs, inAny_pick, h1] at h2
      revert h2
      cases inl T B1.vs <;> exact fun e => Bool.noConfusion e
  have nB1 : ∀ x, x ∈ B1.vs → inAny N x (A' ++ C') = false := fun x hx => by
    match h : inAny N x (A' ++ C') with
    | false => rfl
    | true => exact absurd (sub' x h) (by rw [dp1.1 x hx]; exact fun e => Bool.noConfusion e)
  refine ⟨⟨T :: (B1.vs ++ B2.vs), Γ ++ Δ ++ [T]⟩ :: (A' ++ C'), ⟨fun D hD => (memB N hD).elim
      (fun e => by rw [e]; exact bi')
      (fun m => hi.blk D (eBs ▸ mem_of_pick N A C (e2 ▸ mem_of_pick N A' C' m))),
    ⟨fun x (hx : x ∈ T :: (B1.vs ++ B2.vs)) => (inV x hx).elim (fun e => e ▸ hTAC)
      (fun h => h.elim (nB1 x) (dp2.1 x)), dp2.2⟩,
    fun v hv hk => by
      have h0 := hi.atoms v hv hk
      rw [eBs, inAny_pick, e2, inAny_pick] at h0
      show (cond (eqB v T) true (inl v (B1.vs ++ B2.vs)) || inAny N v (A' ++ C')) = true
      rw [cond_tt, inl_app]
      revert h0
      cases eqB v T <;> cases inl v B1.vs <;> cases inl v B2.vs <;> cases inAny N v (A' ++ C') <;>
        (intro h; first | rfl | exact h)⟩, ?_⟩
  exact uc_step N hTn hTu (fun v => by
    show (cond (eqB v T) true (inl v (B1.vs ++ B2.vs)) || inAny N v (A' ++ C')) = (inAny N v Bs || eqB v T)
    rw [eBs, inAny_pick, e2, inAny_pick, cond_tt, inl_app]
    cases eqB v T <;> cases inl v B1.vs <;> cases inl v B2.vs <;> cases inAny N v (A' ++ C') <;> rfl)

/-! ## the parse and sequentialization -/

theorem fin_state (hc : Correct N) {Bs : List (Blk N)} (hi : Inv N Bs)
    (hno : ¬ (2 ≤ Bs.length ∨ ∃ v, v < N.n ∧ inAny N v Bs = false)) :
    ∃ B, BInv N B ∧ ∀ v, v < N.n → v ∈ B.vs := by
  have hall : ∀ v, v < N.n → inAny N v Bs = true := fun v hv => by
    match h : inAny N v Bs with
    | true => rfl
    | false => exact absurd (.inr ⟨v, hv, h⟩) hno
  have hn : 0 < N.n := by
    have hcnt := hc.count
    match hN : N.n with
    | 0 => rw [hN] at hcnt; exact absurd hcnt (fun e => Nat.noConfusion e)
    | k + 1 => exact Nat.zero_lt_succ k
  have hlen : Bs.length < 2 := Nat.lt_of_not_le (fun h => hno (.inl h))
  match inAny_mem N (hall 0 hn) with
  | ⟨B, hB, _⟩ => exact ⟨B, hi.blk B hB, fun v hv => match inAny_mem N (hall v hv) with
    | ⟨D, hD, hvD⟩ => (one_block hlen hD hB) ▸ hvD⟩

theorem run (K : CP.Classical') (hw : WF N) (hc : Correct N) : (m : Nat) → ∀ Bs : List (Blk N), Inv N Bs →
    UC N Bs ≤ m → ∃ B, BInv N B ∧ ∀ v, v < N.n → v ∈ B.vs
  | m, Bs, hi, hm => (K.lem (2 ≤ Bs.length ∨ ∃ v, v < N.n ∧ inAny N v Bs = false)).elim
    (fun hne =>
      have next : ∀ Bs', Inv N Bs' → UC N Bs = UC N Bs' + 1 → ∃ B, BInv N B ∧ ∀ v, v < N.n → v ∈ B.vs :=
        fun Bs' hi' he => match m, hm with
          | 0, hm => absurd (by rw [he] at hm; exact hm) (Nat.not_succ_le_zero _)
          | m' + 1, hm => run K hw hc m' Bs' hi' (Nat.le_of_succ_le_succ (by rw [he] at hm; exact hm))
      match progress N K hw hc hi hne with
      | .inl ⟨_, hT⟩ => match step_ten N hw hi hT with
        | ⟨Bs', hi', he⟩ => next Bs' hi' he
      | .inr ⟨_, hP⟩ => match step_par N hw hi hP with
        | ⟨Bs', hi', he⟩ => next Bs' hi' he)
    (fun hno => fin_state N hc hi hno)

theorem uc_le (Bs : List (Blk N)) : UC N Bs ≤ N.n := by
  have h : sumR (fun _ => 1) N.n = N.n := by
    have : ∀ k, sumR (fun _ => 1) k = k := fun k => by
      induction k with
      | zero => rfl
      | succ k ih => show sumR (fun _ => 1) k + 1 = k + 1; rw [ih]
    exact this N.n
  have e := sumR_mono (f := fun v => cond (!inAny N v Bs) 1 0) (g := fun _ => 1) N.n (fun v _ => by
    cases inAny N v Bs with
    | true => exact Nat.zero_le _
    | false => exact Nat.le_refl _)
  rw [h] at e
  exact e

/-- Danos–Regnier sequentialization: a correct proof structure is realized by a derivation built from
    exactly its links, with the vertices without a link below as conclusions -/
theorem sequentialization (K : CP.Classical') (hw : WF N) (hc : Correct N) :
    ∃ vs ds : List Nat, (∀ v, v ∈ vs ↔ v < N.n) ∧ (∀ x, x ∈ ds ↔ x < N.n ∧ ∀ u, ¬ Child N x u) ∧
      Nonempty (Rz N vs ds) :=
  match run N K hw hc N.n (initB N N.n) (init_inv N hw) (uc_le N _) with
  | ⟨B, bi, hall⟩ => ⟨B.vs, B.ds, fun v => ⟨bi.lt v, hall v⟩,
    fun x => (bi.door x).trans ⟨fun ⟨hx, hp⟩ => ⟨bi.lt x hx, fun u hu => hp u hu (hall u hu.1)⟩,
      fun ⟨hx, hp⟩ => ⟨hall x hx, fun u hu _ => hp u hu⟩⟩, bi.rz⟩

/-- in particular the conclusions are derivable in MLL -/
theorem derivable (K : CP.Classical') (hw : WF N) (hc : Correct N) :
    ∃ ds : List Nat, (∀ x, x ∈ ds ↔ x < N.n ∧ ∀ u, ¬ Child N x u) ∧ Nonempty (D (mapF N.lab ds)) :=
  match sequentialization N K hw hc with
  | ⟨_, ds, _, hd, ⟨r⟩⟩ => ⟨ds, hd, ⟨toD N r⟩⟩

end SQ

end Found

#print axioms Found.SQ.mv2
#print axioms Found.SQ.uc_step
#print axioms Found.SQ.step_par
#print axioms Found.SQ.step_ten
#print axioms Found.SQ.run
#print axioms Found.SQ.sequentialization
#print axioms Found.SQ.derivable
#print axioms Found.SQ.sumL_app
#print axioms Found.SQ.mem_swap_end
#print axioms Found.SQ.nd_toEnd
#print axioms Found.SQ.mv
#print axioms Found.SQ.mem_cons'
#print axioms Found.SQ.memB
#print axioms Found.SQ.cond_tt
#print axioms Found.SQ.inl_app
#print axioms Found.SQ.ar3
#print axioms Found.SQ.fin_state
#print axioms Found.SQ.uc_le
