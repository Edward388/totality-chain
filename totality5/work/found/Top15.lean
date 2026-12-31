/-
  T193 (topological), part 15. found/Top15 — every valid generic drawing
  has a reading (filter and sort, in the classical point K); time reversal
  of linear families; so a swap of two boxes changes the reading by an
  interchange whichever box is on the left at the meeting.

  Lean 4 core only, hand-written proofs (lib_ring for ring identities), no axioms.
  Classical point: K (filtering by a property), as a parameter.
-/
import found.Top14
import found.ClassicalPoint

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## filtering and sorting -/

theorem filt (K : CP.Classical') {α : Type} (P : α → Prop) : (l : List α) → NdG l →
    ∃ l', NdG l' ∧ ∀ x, x ∈ l' ↔ x ∈ l ∧ P x
  | [], _ => ⟨[], trivial, fun _ => ⟨(fun m => nomatch m), (fun ⟨m, _⟩ => nomatch m)⟩⟩
  | a :: l, hd => match filt K P l hd.2 with
    | ⟨l', hn, hm⟩ => (K.lem (P a)).elim
      (fun hp => ⟨a :: l', ⟨fun m => hd.1 ((hm a).1 m).1, hn⟩, fun x => ⟨fun m => match m with
          | .head _ => ⟨.head _, hp⟩
          | .tail _ m' => ⟨.tail _ ((hm x).1 m').1, ((hm x).1 m').2⟩,
        fun ⟨m, px⟩ => match m with
          | .head _ => .head _
          | .tail _ m' => .tail _ ((hm x).2 ⟨m', px⟩)⟩⟩)
      (fun hn' => ⟨l', hn, fun x => ⟨fun m => ⟨.tail _ ((hm x).1 m).1, ((hm x).1 m).2⟩,
        fun ⟨m, px⟩ => match m with
          | .head _ => absurd px hn'
          | .tail _ m' => (hm x).2 ⟨m', px⟩⟩⟩)

theorem ins_sorted {α : Type} (k : α → F.K) (a : α) : (l : List α) → Incr F k l → (∀ x, x ∈ l → k x ≠ k a) →
    ∃ l', (∀ x, x ∈ l' ↔ x = a ∨ x ∈ l) ∧ Incr F k l' ∧ l'.length = l.length + 1
  | [], _, _ => ⟨[a], fun x => ⟨fun m => match m with
      | .head _ => .inl rfl, fun h => h.elim (fun e => e ▸ .head _) (fun m => nomatch m)⟩, trivial, rfl⟩
  | b :: l, hi, hne => match F.tri (k a) (k b) with
    | .inl h => ⟨a :: b :: l, fun x => ⟨fun m => match m with
          | .head _ => .inl rfl
          | .tail _ m' => .inr m', fun h' => h'.elim (fun e => e ▸ .head _) (fun m => .tail _ m)⟩,
        incr_cons k hi (fun x m => match m with
          | .head _ => h
          | .tail _ m' => F.trans _ _ _ h (incr_head F k hi x m')), rfl⟩
    | .inr (.inl e) => absurd e.symm (hne b (.head _))
    | .inr (.inr h) => match ins_sorted k a l (incr_tail F k hi) (fun x m => hne x (.tail _ m)) with
      | ⟨l', hm, hi', hl⟩ => ⟨b :: l', fun x => ⟨fun m => match m with
            | .head _ => .inr (.head _)
            | .tail _ m' => ((hm x).1 m').elim .inl (fun m'' => .inr (.tail _ m'')),
          fun h' => h'.elim (fun e => .tail _ ((hm x).2 (.inl e))) (fun m => match m with
            | .head _ => .head _
            | .tail _ m' => .tail _ ((hm x).2 (.inr m')))⟩,
        incr_cons k hi' (fun x m => ((hm x).1 m).elim (fun e => e ▸ h) (fun m' => incr_head F k hi x m')),
        by show l'.length + 1 = l.length + 1 + 1; rw [hl]⟩

theorem nd_of_incr {α : Type} (k : α → F.K) : (l : List α) → Incr F k l → NdG l
  | [], _ => trivial
  | a :: l, hi => ⟨fun m => F.irr _ (by have := incr_head F k hi a m; exact this), nd_of_incr k l (incr_tail F k hi)⟩

theorem sort_ex {α : Type} (k : α → F.K) : (l : List α) → NdG l → (∀ x y, x ∈ l → y ∈ l → x ≠ y → k x ≠ k y) →
    ∃ l', Enum (fun x => x ∈ l) l' ∧ Incr F k l'
  | [], _, _ => ⟨[], ⟨trivial, fun _ => Iff.rfl⟩, trivial⟩
  | a :: l, hd, hk => match sort_ex k l hd.2 (fun x y mx my => hk x y (.tail _ mx) (.tail _ my)) with
    | ⟨l', he, hi⟩ => match ins_sorted k a l' hi (fun x m e => hk x a (.tail _ ((he.2 x).1 m)) (.head _)
        (fun ex => hd.1 (ex ▸ (he.2 x).1 m)) e) with
      | ⟨l'', hm, hi', _⟩ => ⟨l'', ⟨nd_of_incr k l'' hi', fun x => (hm x).trans ⟨fun h => h.elim (fun e => e ▸ .head _)
          (fun m => .tail _ ((he.2 x).1 m)), fun m => match m with
          | .head _ => .inl rfl
          | .tail _ m' => .inr ((he.2 x).2 m')⟩⟩, hi'⟩

theorem nd_rng : (a n : Nat) → NdG (rng a n)
  | _, 0 => trivial
  | a, n + 1 => ⟨fun m => absurd ((mem_rng (a + 1) n a).1 m).1 (Nat.not_succ_le_self a), nd_rng (a + 1) n⟩

/-! ## all segments -/

def segsFrom (G : Drw F S) : List Nat → List (Nat × Nat)
  | [] => []
  | n :: l => (rng 0 (nOut (G.kind n))).map (fun p => (n, p)) ++ segsFrom G l

theorem mem_segsFrom (G : Drw F S) (e : Nat × Nat) : (l : List Nat) → (e ∈ segsFrom G l ↔ e.1 ∈ l ∧ e.2 < nOut (G.kind e.1))
  | [] => ⟨(fun m => nomatch m), (fun ⟨m, _⟩ => nomatch m)⟩
  | n :: l => ⟨fun m => (mem_appG.1 m).elim
      (fun m' => match (mem_mapG _ _).1 m' with
        | ⟨p, hp, ep⟩ => by
          rw [← ep]
          have := (mem_rng 0 _ p).1 hp
          exact ⟨.head _, by rw [Nat.zero_add] at this; exact this.2⟩)
      (fun m' => ⟨.tail _ ((mem_segsFrom G e l).1 m').1, ((mem_segsFrom G e l).1 m').2⟩),
    fun ⟨m, hp⟩ => match m with
      | .head _ => mem_appG.2 (.inl ((mem_mapG _ _).2 ⟨e.2, (mem_rng 0 _ _).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact hp⟩, rfl⟩))
      | .tail _ m' => mem_appG.2 (.inr ((mem_segsFrom G e l).2 ⟨m', hp⟩))⟩

theorem nd_segsFrom (G : Drw F S) : (l : List Nat) → NdG l → NdG (segsFrom G l)
  | [], _ => trivial
  | n :: l, hd => ndG_app _ _ (nd_map_rng _ 0 _ (fun _ _ _ _ _ _ e => (Prod.mk.inj e).2)) (nd_segsFrom G l hd.2)
      (fun x hx hy => match (mem_mapG _ _).1 hx with
        | ⟨_, _, ex⟩ => hd.1 (by have := ((mem_segsFrom G x l).1 hy).1; rw [← ex] at this; exact this))

theorem seg_all (G : Drw F S) (e : Nat × Nat) : Seg G e ↔ e ∈ segsFrom G (rng 0 G.nn) :=
  ⟨fun ⟨h1, h2⟩ => (mem_segsFrom G e _).2 ⟨(mem_rng 0 _ _).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact h1⟩, h2⟩,
   fun m => match (mem_segsFrom G e _).1 m with
    | ⟨h1, h2⟩ => ⟨by have := ((mem_rng 0 _ _).1 h1).2; rw [Nat.zero_add] at this; exact this, h2⟩⟩

/-- every valid generic drawing has a reading -/
theorem reads_ex (K : CP.Classical') {G : Drw F S} (hv : Valid G) (hg : Generic G) : ∃ D, Reads G D := by
  have allS := nd_segsFrom G (rng 0 G.nn) (nd_rng 0 _)
  -- a sorted list of segments with property P at height y
  have side : ∀ (j : Nat), j < G.nn → ∀ (P : Nat × Nat → Prop), (∀ e, P e → Seg G e ∧ Open G e (G.py j)) →
      ∃ l, Enum P l ∧ Incr F (fun e => X G e (G.py j)) l := fun j _ P hP =>
    match filt K P _ allS with
    | ⟨l0, hn, hm⟩ => match sort_ex (fun e => X G e (G.py j)) l0 hn (fun x y mx my hne =>
        have px := ((hm x).1 mx).2
        have py := ((hm y).1 my).2
        hv.segs x y (hP x px).1 (hP y py).1 hne _ (hP x px).2 (hP y py).2) with
      | ⟨l, he, hi⟩ => ⟨l, ⟨he.1, fun x => (he.2 x).trans ((hm x).trans ⟨fun h => h.2, fun h => ⟨(seg_all G x).1 (hP x h).1, h⟩⟩)⟩, hi⟩
  have lay : ∀ j, j < G.nn → IsBox (G.kind j) → ∃ ly, LayerOf G j ly := fun j hj hb => by
    match hk : G.kind j with
    | .box g =>
      match side j hj (Lft G j) (fun e h => ⟨h.1, h.2.1⟩), side j hj (Rgt G j) (fun e h => ⟨h.1, h.2.1⟩) with
      | ⟨Ls, hL, iL⟩, ⟨Rs, hR, iR⟩ => exact ⟨_, g, Ls, Rs, hk, hL, iL, hR, iR, rfl⟩
    | .bend _ => rw [hk] at hb; exact hb.elim
    | .src _ => rw [hk] at hb; exact hb.elim
    | .snk _ => rw [hk] at hb; exact hb.elim
  match filt K (fun j => IsBox (G.kind j)) (rng 0 G.nn) (nd_rng 0 _) with
  | ⟨b0, hn, hm⟩ =>
  have inb : ∀ j, j ∈ b0 ↔ j < G.nn ∧ IsBox (G.kind j) := fun j => (hm j).trans
    ⟨fun ⟨m, h⟩ => ⟨by have := ((mem_rng 0 _ _).1 m).2; rw [Nat.zero_add] at this; exact this, h⟩,
     fun ⟨h1, h⟩ => ⟨(mem_rng 0 _ _).2 ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact h1⟩, h⟩⟩
  match sort_ex G.py b0 hn (fun x y mx my hne => hg x y ((inb x).1 mx).1 ((inb y).1 my).1 ((inb x).1 mx).2 hne) with
  | ⟨bl, he, hi⟩ =>
  have hbl : ∀ j, j ∈ bl → j < G.nn ∧ IsBox (G.kind j) := fun j m => (inb j).1 ((he.2 j).1 m)
  have go : ∀ (l : List Nat), (∀ j, j ∈ l → j < G.nn ∧ IsBox (G.kind j)) → ∃ D, Fa2 (LayerOf G) l D := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨[], .nil⟩
    | cons j l ih =>
      intro h'
      match lay j (h' j (.head _)).1 (h' j (.head _)).2, ih (fun x m => h' x (.tail _ m)) with
      | ⟨ly, hly⟩, ⟨D, hD⟩ => exact ⟨ly :: D, .cons hly hD⟩
  match go bl hbl with
  | ⟨D, hD⟩ => exact ⟨D, bl, ⟨he.1, fun j => (he.2 j).trans (inb j)⟩, hi, hD⟩

/-! ## time reversal -/

def revF (Fm : F.K → Drw F S) (t : F.K) : Drw F S := Fm (sub F.R F.R.one t)

theorem rev_in {t : F.K} (ht : In01 F t) : In01 F (sub F.R F.R.one t) :=
  ⟨ht.2.elim (fun h => .inl (sub_pos F h)) (fun e => .inr (by rw [e]; lib_ring)),
   ht.1.elim (fun h => .inl (pos_sub F (by rw [show sub F.R F.R.one (sub F.R F.R.one t) = t by lib_ring]; exact h)))
     (fun e => .inr (by rw [← e]; lib_ring))⟩

theorem lin_rev (a b t : F.K) : lin F a b (sub F.R F.R.one t) = lin F b a t := by unfold lin; lib_ring

theorem fam_rev {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm) : LinFam G1 G0 (revF Fm) where
  nn t := (h.nn _).trans h.nn1.symm
  kind t := (h.kind _).trans h.kind1.symm
  px t := (h.px _).trans h.px1.symm
  tgt t := (h.tgt _).trans h.tgt1.symm
  wd t := (h.wd _).trans h.wd1.symm
  ox t := (h.ox _).trans h.ox1.symm
  ix t := (h.ix _).trans h.ix1.symm
  nn1 := h.nn1.symm
  kind1 := h.kind1.symm
  px1 := h.px1.symm
  tgt1 := h.tgt1.symm
  wd1 := h.wd1.symm
  ox1 := h.ox1.symm
  ix1 := h.ix1.symm
  py t k := by unfold revF; rw [h.py, lin_rev]
  X t e Q he := by
    unfold revF
    have he0 : Seg G0 e := (seg1 h e).1 he
    rw [h.X _ e Q he0, lin_rev]
  valid t ht := h.valid _ (rev_in ht)

theorem swap_rev {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q) :
    Swap G1 G0 (revF Fm) Q P where
  fam := fam_rev sw.fam
  hP := by rw [sw.fam.nn1]; exact sw.hQ
  hQ := by rw [sw.fam.nn1]; exact sw.hP
  bP := by rw [sw.fam.kind1]; exact sw.bQ
  bQ := by rw [sw.fam.kind1]; exact sw.bP
  ne := fun e => sw.ne e.symm
  gP t ht k hk h1 h2 := sw.gQ _ (rev_in ht) k (by rw [← sw.fam.nn1]; exact hk) h2 h1
  gQ t ht k hk h1 h2 := sw.gP _ (rev_in ht) k (by rw [← sw.fam.nn1]; exact hk) h2 h1
  lo0 := sw.hi1
  hi1 := sw.lo0

/-! ## the reading across a swap -/

/-- two boxes passing each other's height change the reading by an interchange -/
theorem swap_reads (K : CP.Classical') {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q)
    (hv0 : Valid G0) (hv1 : Valid G1) (hg1 : Generic G1)
    (hgen : ∀ R, R < G0.nn → IsBox (G0.kind R) → R ≠ P → R ≠ Q → BoxGen Fm G0.nn R)
    {D : List (Ly S)} (h : Reads G0 D) : ∃ D', Reads G1 D' ∧ DEq D D' :=
  match tstar sw with
  | ⟨ts, t0, t1, hmt⟩ => match bars sw t0 t1 hmt with
    | .inl hA => match swapA_reads sw t0 t1 hmt hA hv0 hv1 hgen h with
      | ⟨D', h', st⟩ => ⟨D', h', .step st⟩
    | .inr hB =>
      have sr := swap_rev sw
      have t0' : F.lt F.R.zero (sub F.R F.R.one ts) := sub_pos F t1
      have t1' : F.lt (sub F.R F.R.one ts) F.R.one := pos_sub F (by
        rw [show sub F.R F.R.one (sub F.R F.R.one ts) = ts by lib_ring]; exact t0)
      have hmt' : (revF Fm (sub F.R F.R.one ts)).py Q = (revF Fm (sub F.R F.R.one ts)).py P := by
        unfold revF; rw [show sub F.R F.R.one (sub F.R F.R.one ts) = ts by lib_ring]; exact hmt.symm
      have hA' : F.lt (xr G1 Q) (G1.px P) := by rw [xr1F sw.fam, sw.fam.px1]; exact hB
      have hgen' : ∀ R, R < G1.nn → IsBox (G1.kind R) → R ≠ Q → R ≠ P → BoxGen (revF Fm) G1.nn R :=
        fun R hR hb h1 h2 t ht k hk hne => by
          rw [sw.fam.nn1] at hR hk; rw [sw.fam.kind1] at hb
          exact hgen R hR hb h2 h1 _ (rev_in ht) k hk hne
      match reads_ex K hv1 hg1 with
      | ⟨D1, hD1⟩ => match swapA_reads sr t0' t1' hmt' hA' hv1 hv0 hgen' hD1 with
        | ⟨D0, hD0, st⟩ => ⟨D1, hD1, by rw [reads_uniq G0 h hD0]; exact .symm (.step st)⟩

/-- a linear family in which no box height meets another node keeps the reading -/
theorem fam_reads0 {G0 G1 : Drw F S} {Fm : F.K → Drw F S} (h : LinFam G0 G1 Fm)
    (hgen : ∀ R, R < G0.nn → IsBox (G0.kind R) → BoxGen Fm G0.nn R) {D : List (Ly S)} (hr : Reads G0 D) : Reads G1 D :=
  match hr with
  | ⟨bl, he, hi, hf⟩ =>
    have hbl : ∀ j, j ∈ bl → j < G0.nn ∧ IsBox (G0.kind j) := fun j m => (he.2 j).1 m
    ⟨bl, ⟨he.1, fun j => (he.2 j).trans (by rw [h.nn1, h.kind1])⟩,
     incr_transfer G0.py G1.py bl (fun x y mx my hxy => by
        have := (hh_keepF h (hgen x (hbl x mx).1 (hbl x mx).2) (hbl y my).1
          (fun e => F.irr _ (by rw [e] at hxy; exact hxy))).2 hxy F.R.one in1
        rw [pyF1 h, pyF1 h] at this; exact this) hi,
     fa2_mono (fun x y m r => layer_keep h (hbl x m).1 (hgen x (hbl x m).1 (hbl x m).2) r) hf⟩

end TP

end Found

#print axioms Found.TP.filt
#print axioms Found.TP.sort_ex
#print axioms Found.TP.reads_ex
#print axioms Found.TP.fam_rev
#print axioms Found.TP.swap_reads
#print axioms Found.TP.fam_reads0
#print axioms Found.TP.ins_sorted
#print axioms Found.TP.nd_of_incr
#print axioms Found.TP.nd_rng
#print axioms Found.TP.mem_segsFrom
#print axioms Found.TP.nd_segsFrom
#print axioms Found.TP.seg_all
#print axioms Found.TP.rev_in
#print axioms Found.TP.lin_rev
#print axioms Found.TP.swap_rev
