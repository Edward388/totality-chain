/-
  T193 (topological), part 16. found/Top16 — renumbering the nodes of a
  drawing (σ, τ mutually inverse on the node indices, every datum carried
  along pointwise) keeps validity, genericity and the reading. With σ = τ =
  id this also says that pointwise equal drawings are interchangeable.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top15

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-- G' is G with node n renamed σ n -/
structure IsRn (σ τ : Nat → Nat) (G G' : Drw F S) : Prop where
  nn : G'.nn = G.nn
  st : ∀ n, n < G.nn → σ n < G.nn ∧ τ (σ n) = n
  ts : ∀ n, n < G.nn → τ n < G.nn ∧ σ (τ n) = n
  kind : ∀ n, n < G.nn → G'.kind (σ n) = G.kind n
  px : ∀ n, n < G.nn → G'.px (σ n) = G.px n
  py : ∀ n, n < G.nn → G'.py (σ n) = G.py n
  wd : ∀ n, n < G.nn → G'.wd (σ n) = G.wd n
  ox : ∀ n p, n < G.nn → p < nOut (G.kind n) → G'.ox (σ n) p = G.ox n p
  ix : ∀ n q, n < G.nn → q < nIn (G.kind n) → G'.ix (σ n) q = G.ix n q
  tgt : ∀ e, Seg G e → G'.tgt (σ e.1, e.2) = (σ (G.tgt e).1, (G.tgt e).2)
  src : ∀ m q, m < G.nn → q < nIn (G.kind m) → G'.src (σ m, q) = (σ (G.src (m, q)).1, (G.src (m, q)).2)

def sg (σ : Nat → Nat) (e : Nat × Nat) : Nat × Nat := (σ e.1, e.2)

/-! ## list tools -/

theorem nd_map_inj {α β : Type} (f : α → β) : (l : List α) → (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) →
    NdG l → NdG (l.map f)
  | [], _, _ => trivial
  | a :: l, hi, hn => ⟨fun m => match (mem_mapG f l).1 m with
      | ⟨x, hx, e⟩ => hn.1 (by rw [← hi x a (.tail _ hx) (.head _) e]; exact hx),
    nd_map_inj f l (fun x y mx my e => hi x y (.tail _ mx) (.tail _ my) e) hn.2⟩

theorem incr_map {α β : Type} (k : β → F.K) (f : α → β) : (l : List α) → Incr F (fun x => k (f x)) l → Incr F k (l.map f)
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: b :: l, h => ⟨h.1, incr_map k f (b :: l) h.2⟩

theorem incr_eqk {α : Type} {k k' : α → F.K} : (l : List α) → (∀ x, x ∈ l → k x = k' x) → Incr F k l → Incr F k' l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | a :: b :: l, he, h => ⟨by rw [← he a (.head _), ← he b (.tail _ (.head _))]; exact h.1,
      incr_eqk (b :: l) (fun x m => he x (.tail _ m)) h.2⟩

theorem fa2_map {α β : Type} {R R' : α → β → Prop} (f : α → α) : {l : List α} → {m : List β} →
    (∀ x y, x ∈ l → R x y → R' (f x) y) → Fa2 R l m → Fa2 R' (l.map f) m
  | _, _, _, .nil => .nil
  | _, _, h, .cons r t => .cons (h _ _ (.head _) r) (fa2_map f (fun x y m r => h x y (.tail _ m) r) t)

section R

variable {σ τ : Nat → Nat} {G G' : Drw F S} (h : IsRn σ τ G G') (hv : Valid G)
include h

theorem seg_rn {e : Nat × Nat} (he : Seg G e) : Seg G' (sg σ e) :=
  ⟨by rw [h.nn]; exact (h.st e.1 he.1).1, by show e.2 < nOut (G'.kind (σ e.1)); rw [h.kind e.1 he.1]; exact he.2⟩

theorem seg_back {e : Nat × Nat} (he : Seg G' e) : Seg G (τ e.1, e.2) ∧ sg σ (τ e.1, e.2) = e := by
  have hn : e.1 < G.nn := by rw [← h.nn]; exact he.1
  have k := h.ts e.1 hn
  refine ⟨⟨k.1, ?_⟩, by unfold sg; rw [k.2]⟩
  have := he.2; rw [← k.2, h.kind _ k.1] at this; exact this

theorem node_back {k : Nat} (hk : k < G'.nn) : τ k < G.nn ∧ σ (τ k) = k := h.ts k (by rw [← h.nn]; exact hk)

include hv

omit hv in
theorem hi_rn {e : Nat × Nat} (he : Seg G e) : hiN G' (sg σ e) = σ (hiN G e) := by
  unfold hiN sg; rw [h.tgt e he]

theorem X_rn {e : Nat × Nat} (he : Seg G e) (y : F.K) : X G' (sg σ e) y = X G e y := by
  have hi := (hv.tgtOk e he).1
  rw [X_eq, X_eq]
  show Xf (G'.px (σ e.1)) (G'.ox (σ e.1) e.2) (G'.px (G'.tgt (σ e.1, e.2)).1) (G'.ix (G'.tgt (σ e.1, e.2)).1 (G'.tgt (σ e.1, e.2)).2)
    (G'.py (σ e.1)) (G'.py (G'.tgt (σ e.1, e.2)).1) y = _
  rw [h.tgt e he]
  show Xf (G'.px (σ e.1)) (G'.ox (σ e.1) e.2) (G'.px (σ (G.tgt e).1)) (G'.ix (σ (G.tgt e).1) (G.tgt e).2)
    (G'.py (σ e.1)) (G'.py (σ (G.tgt e).1)) y = _
  rw [h.px _ he.1, h.ox _ _ he.1 he.2, h.px _ hi, h.ix _ _ hi (hv.tgtOk e he).2.1, h.py _ he.1, h.py _ hi]

theorem open_rn {e : Nat × Nat} (he : Seg G e) (y : F.K) : Open G' (sg σ e) y ↔ Open G e y := by
  unfold Open
  have e2 := h.py (hiN G e) (hv.tgtOk e he).1
  rw [hi_rn h he, show (sg σ e).1 = σ e.1 from rfl, h.py _ he.1, e2]

omit hv in
theorem xr_rn {n : Nat} (hn : n < G.nn) : xr G' (σ n) = xr G n := by unfold xr; rw [h.px n hn, h.wd n hn]

omit hv in
theorem lab_rn {e : Nat × Nat} (he : Seg G e) : lab G' (sg σ e) = lab G e := by
  unfold lab sg; rw [h.kind _ he.1]

theorem valid_rn : Valid G' where
  tgtOk e he := by
    have b := seg_back h he
    have hs := b.1
    rw [← b.2]
    have t := hv.tgtOk _ hs
    rw [show sg σ (τ e.1, e.2) = (σ (τ e.1, e.2).1, (τ e.1, e.2).2) from rfl, h.tgt _ hs]
    refine ⟨by rw [h.nn]; exact (h.st _ t.1).1, ?_, ?_, ?_⟩
    · show _ < nIn (G'.kind (σ _)); rw [h.kind _ t.1]; exact t.2.1
    · show inLab (G'.kind (σ _)) _ = lab G' (sg σ (τ e.1, e.2)); rw [h.kind _ t.1, lab_rn h hs]; exact t.2.2.1
    · show G'.src (σ (G.tgt (τ e.1, e.2)).1, (G.tgt (τ e.1, e.2)).2) = sg σ (τ e.1, e.2)
      rw [h.src _ _ t.1 t.2.1, t.2.2.2]; rfl
  srcOk m q hm hq := by
    have b := node_back h hm
    rw [← b.2] at hq ⊢
    rw [h.kind _ b.1] at hq
    have s := hv.srcOk _ q b.1 hq
    rw [h.src _ _ b.1 hq]
    refine ⟨seg_rn h s.1, ?_⟩
    show G'.tgt (sg σ (G.src (τ m, q))) = _
    unfold sg; rw [h.tgt _ s.1, s.2]
  prog e he := by
    have b := seg_back h he
    rw [← b.2, hi_rn h b.1]
    have e2 := h.py (hiN G _) (hv.tgtOk _ b.1).1
    show F.lt (G'.py (σ (τ e.1))) _
    rw [h.py _ b.1.1, e2]; exact hv.prog _ b.1
  segs e e' he he' hne y ho ho' := by
    have b := seg_back h he
    have b' := seg_back h he'
    rw [← b.2] at ho; rw [← b'.2] at ho'; rw [← b.2, ← b'.2]
    rw [X_rn h hv b.1, X_rn h hv b'.1]
    exact hv.segs _ _ b.1 b'.1 (fun e2 => hne (by rw [← b.2, ← b'.2, e2])) y
      ((open_rn h hv b.1 y).1 ho) ((open_rn h hv b'.1 y).1 ho')
  nodes e k he hk ho := by
    have b := seg_back h he
    have bk := node_back h hk
    rw [← b.2, ← bk.2] at ho ⊢
    rw [X_rn h hv b.1, h.py _ bk.1, h.px _ bk.1, xr_rn h bk.1]
    rw [h.py _ bk.1] at ho
    exact hv.nodes _ _ b.1 bk.1 ((open_rn h hv b.1 _).1 ho)
  outOrd n p p' y hn hpp hp' ho ho' := by
    have bn := node_back h hn
    rw [← bn.2] at ho ho' hp' ⊢
    rw [h.kind _ bn.1] at hp'
    have s1 : Seg G (τ n, p) := ⟨bn.1, Nat.lt_trans hpp hp'⟩
    have s2 : Seg G (τ n, p') := ⟨bn.1, hp'⟩
    have e1 := X_rn h hv s1 y
    have e2 := X_rn h hv s2 y
    unfold sg at e1 e2
    rw [e1, e2]
    have o1 := (open_rn h hv s1 y).1 ho
    have o2 := (open_rn h hv s2 y).1 ho'
    exact hv.outOrd _ p p' y bn.1 hpp hp' o1 o2
  inOrd m q q' y hm hqq hq' ho ho' := by
    have bm := node_back h hm
    rw [← bm.2] at ho ho' hq' ⊢
    rw [h.kind _ bm.1] at hq'
    have hq : q < nIn (G.kind (τ m)) := Nat.lt_trans hqq hq'
    rw [h.src _ _ bm.1 hq] at ho ⊢
    rw [h.src _ _ bm.1 hq'] at ho' ⊢
    have s1 := (hv.srcOk _ q bm.1 hq).1
    have s2 := (hv.srcOk _ q' bm.1 hq').1
    have e1 := X_rn h hv s1 y
    have e2 := X_rn h hv s2 y
    unfold sg at e1 e2
    rw [e1, e2]
    exact hv.inOrd _ q q' y bm.1 hqq hq' ((open_rn h hv s1 y).1 ho) ((open_rn h hv s2 y).1 ho')
  pts k k' hk hk' hne he := by
    have b := node_back h hk
    have b' := node_back h hk'
    rw [← b.2, ← b'.2] at he ⊢
    rw [h.py _ b.1, h.py _ b'.1] at he
    rw [xr_rn h b.1, xr_rn h b'.1, h.px _ b.1, h.px _ b'.1]
    exact hv.pts _ _ b.1 b'.1 (fun e => hne (by rw [← b.2, ← b'.2, e])) he
  wd0 k hk := by
    have b := node_back h hk
    rw [← b.2, h.wd _ b.1]; exact hv.wd0 _ b.1
  oxIn n p hn hp := by
    have b := node_back h hn
    rw [← b.2] at hp ⊢
    rw [h.kind _ b.1] at hp
    rw [h.ox _ _ b.1 hp, h.wd _ b.1]; exact hv.oxIn _ _ b.1 hp
  ixIn m q hm hq := by
    have b := node_back h hm
    rw [← b.2] at hq ⊢
    rw [h.kind _ b.1] at hq
    rw [h.ix _ _ b.1 hq, h.wd _ b.1]; exact hv.ixIn _ _ b.1 hq

omit hv in
theorem generic_rn (hg : Generic G) : Generic G' := fun j k hj hk hb hne => by
  have b := node_back h hj
  have b' := node_back h hk
  rw [← b.2] at hb; rw [← b.2, ← b'.2]
  rw [h.kind _ b.1] at hb
  rw [h.py _ b.1, h.py _ b'.1]
  exact hg _ _ b.1 b'.1 hb (fun e => hne (by rw [← b.2, ← b'.2, e]))

theorem lft_rn {j : Nat} (hj : j < G.nn) (e : Nat × Nat) (he : Seg G e) : Lft G' (σ j) (sg σ e) ↔ Lft G j e := by
  unfold Lft
  rw [h.py _ hj, h.px _ hj, X_rn h hv he]
  exact ⟨fun ⟨_, o, l⟩ => ⟨he, (open_rn h hv he _).1 o, l⟩, fun ⟨_, o, l⟩ => ⟨seg_rn h he, (open_rn h hv he _).2 o, l⟩⟩

theorem rgt_rn {j : Nat} (hj : j < G.nn) (e : Nat × Nat) (he : Seg G e) : Rgt G' (σ j) (sg σ e) ↔ Rgt G j e := by
  unfold Rgt
  rw [h.py _ hj, xr_rn h hj, X_rn h hv he]
  exact ⟨fun ⟨_, o, l⟩ => ⟨he, (open_rn h hv he _).1 o, l⟩, fun ⟨_, o, l⟩ => ⟨seg_rn h he, (open_rn h hv he _).2 o, l⟩⟩

omit hv in
theorem sg_inj {e e' : Nat × Nat} (he : Seg G e) (he' : Seg G e') (q : sg σ e = sg σ e') : e = e' := by
  have a0 := congrArg Prod.fst q
  have b0 := congrArg Prod.snd q
  have a : σ e.1 = σ e'.1 := a0
  have b : e.2 = e'.2 := b0
  have c : e.1 = e'.1 := by rw [← (h.st _ he.1).2, a, (h.st _ he'.1).2]
  revert c b
  cases e with
  | mk a1 b1 => cases e' with
    | mk a2 b2 =>
      intro b c
      have c' : a1 = a2 := c
      have b' : b1 = b2 := b
      rw [c', b']

omit hv in
theorem enum_side {P : Nat × Nat → Prop} {P' : Nat × Nat → Prop} (hP : ∀ e, P e → Seg G e)
    (hP' : ∀ e, P' e → Seg G' e) (hiff : ∀ e, Seg G e → (P' (sg σ e) ↔ P e)) {l : List (Nat × Nat)} (hl : Enum P l) :
    Enum P' (l.map (sg σ)) :=
  ⟨nd_map_inj _ l (fun x y mx my q => sg_inj h (hP x ((hl.2 x).1 mx)) (hP y ((hl.2 y).1 my)) q) hl.1,
   fun x => ⟨fun m => match (mem_mapG _ l).1 m with
      | ⟨y, hy, e⟩ => by rw [← e]; exact (hiff y (hP y ((hl.2 y).1 hy))).2 ((hl.2 y).1 hy),
    fun hx => by
      have b := seg_back h (hP' x hx)
      rw [← b.2] at hx ⊢
      exact (mem_mapG _ l).2 ⟨_, (hl.2 _).2 ((hiff _ b.1).1 hx), rfl⟩⟩⟩

theorem layer_rn {j : Nat} (hj : j < G.nn) {ly : Ly S} (hl : LayerOf G j ly) : LayerOf G' (σ j) ly :=
  match hl with
  | ⟨g, Ls, Rs, hk, eL, iL, eR, iR, e⟩ =>
    have sL : ∀ x, x ∈ Ls → Seg G x := fun x m => ((eL.2 x).1 m).1
    have sR : ∀ x, x ∈ Rs → Seg G x := fun x m => ((eR.2 x).1 m).1
    ⟨g, Ls.map (sg σ), Rs.map (sg σ), by rw [h.kind _ hj]; exact hk,
     enum_side h (fun e he => he.1) (fun e he => he.1) (fun e he => lft_rn h hv hj e he) eL,
     incr_map _ _ Ls (incr_eqk Ls (fun x m => by
        show X G x (G.py j) = X G' (sg σ x) (G'.py (σ j)); rw [h.py _ hj, X_rn h hv (sL x m)]) iL),
     enum_side h (fun e he => he.1) (fun e he => he.1) (fun e he => rgt_rn h hv hj e he) eR,
     incr_map _ _ Rs (incr_eqk Rs (fun x m => by
        show X G x (G.py j) = X G' (sg σ x) (G'.py (σ j)); rw [h.py _ hj, X_rn h hv (sR x m)]) iR),
     by
      rw [e]
      unfold labs
      rw [map_map', map_map', map_congr' Ls (fun x m => (lab_rn h (sL x m)).symm),
        map_congr' Rs (fun x m => (lab_rn h (sR x m)).symm)]⟩

/-- renumbering keeps the reading -/
theorem reads_rn {D : List (Ly S)} (hr : Reads G D) : Reads G' D :=
  match hr with
  | ⟨bl, he, hi, hf⟩ =>
    have hbl : ∀ j, j ∈ bl → j < G.nn ∧ IsBox (G.kind j) := fun j m => (he.2 j).1 m
    ⟨bl.map σ,
     ⟨nd_map_inj σ bl (fun x y mx my q => by
        rw [← (h.st x (hbl x mx).1).2, q, (h.st y (hbl y my).1).2]) he.1,
      fun j => ⟨fun m => match (mem_mapG σ bl).1 m with
        | ⟨x, hx, e⟩ => by
          rw [← e]
          show σ x < G'.nn ∧ IsBox (G'.kind (σ x))
          rw [h.nn, h.kind _ (hbl x hx).1]; exact ⟨(h.st x (hbl x hx).1).1, (hbl x hx).2⟩,
       fun ⟨hj, hb⟩ => by
        have b := node_back h hj
        rw [← b.2] at hb ⊢
        rw [h.kind _ b.1] at hb
        exact (mem_mapG σ bl).2 ⟨_, (he.2 _).2 ⟨b.1, hb⟩, rfl⟩⟩⟩,
     incr_map _ _ bl (incr_eqk bl (fun x m => (h.py x (hbl x m).1).symm) hi),
     fa2_map σ (fun x y m r => layer_rn h hv (hbl x m).1 r) hf⟩

end R

end TP

end Found

#print axioms Found.TP.nd_map_inj
#print axioms Found.TP.valid_rn
#print axioms Found.TP.generic_rn
#print axioms Found.TP.reads_rn
#print axioms Found.TP.incr_map
#print axioms Found.TP.incr_eqk
#print axioms Found.TP.fa2_map
#print axioms Found.TP.seg_rn
#print axioms Found.TP.seg_back
#print axioms Found.TP.node_back
#print axioms Found.TP.hi_rn
#print axioms Found.TP.X_rn
#print axioms Found.TP.open_rn
#print axioms Found.TP.xr_rn
#print axioms Found.TP.lab_rn
#print axioms Found.TP.lft_rn
#print axioms Found.TP.rgt_rn
#print axioms Found.TP.sg_inj
#print axioms Found.TP.enum_side
#print axioms Found.TP.layer_rn
