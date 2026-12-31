/-
  T193 (topological), part 2. found/Top2 — progressive plane drawings over
  an ordered field and their reading:
  * nodes (boxes labelled by generators, bends, input and output points):
    a node is a horizontal bar from (x, y) to (x + w, y) (w ≥ 0; a point when
    w = 0), each port at its own offset on the bar; every output port
    starts one straight segment ending at an input port (tgt/src inverse);
    x of a segment at height y by interpolation;
  * validity: progressive (segments go up), planar (two segments, or a
    segment and a node bar, never meet at a height strictly inside the
    segments; distinct nodes at one height have disjoint bars), ports in
    left-to-right order, port offsets on the bar;
  * reading: boxes listed by height, each box read as the layer
    ⟨wires on its left, g, wires on its right⟩, the wires at its height
    listed by x — a relation; it is unique (sorted enumerations are unique).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top1
import found.StrDiag2

namespace Found

namespace TP

open DetChain LibRing SD

/-! ## sorted enumerations -/

section E

variable {α : Type} (F : OF)

def NdG : List α → Prop
  | [] => True
  | a :: l => ¬ a ∈ l ∧ NdG l

def Enum (P : α → Prop) (l : List α) : Prop := NdG l ∧ ∀ e, e ∈ l ↔ P e

def Incr (k : α → F.K) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => F.lt (k a) (k b) ∧ Incr k (b :: l)

theorem incr_head (k : α → F.K) : {a : α} → {l : List α} → Incr F k (a :: l) → ∀ x, x ∈ l → F.lt (k a) (k x)
  | _, _ :: _, h, _, .head _ => h.1
  | _, _ :: _, h, x, .tail _ m => F.trans _ _ _ h.1 (incr_head k h.2 x m)

theorem incr_tail (k : α → F.K) {a : α} : {l : List α} → Incr F k (a :: l) → Incr F k l
  | [], _ => trivial
  | _ :: _, h => h.2

/-- sorted enumerations of the same set are equal -/
theorem enum_uniq (k : α → F.K) : (l l' : List α) → (P : α → Prop) → Enum P l → Incr F k l → Enum P l' → Incr F k l' → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], a :: _, _, h, _, h', _ => absurd ((h.2 a).2 ((h'.2 a).1 (.head _))) (fun m => nomatch m)
  | a :: _, [], _, h, _, h', _ => absurd ((h'.2 a).2 ((h.2 a).1 (.head _))) (fun m => nomatch m)
  | a :: l, a' :: l', P, h, hi, h', hi' => by
    have ha'l : a' ∈ a :: l := (h.2 a').2 ((h'.2 a').1 (.head _))
    have hal' : a ∈ a' :: l' := (h'.2 a).2 ((h.2 a).1 (.head _))
    have e : a = a' := by
      cases ha'l with
      | head => rfl
      | tail _ m1 =>
        cases hal' with
        | head => rfl
        | tail _ m2 => exact absurd (incr_head F k hi' a m2) (lt_asymm F (incr_head F k hi a' m1))
    subst e
    have ih := enum_uniq k l l' (fun x => P x ∧ x ≠ a)
      ⟨h.1.2, fun x => ⟨fun m => ⟨(h.2 x).1 (.tail _ m), fun ex => h.1.1 (ex ▸ m)⟩,
        fun ⟨hp, hne⟩ => match (h.2 x).2 hp with
          | .head _ => absurd rfl hne
          | .tail _ m => m⟩⟩ (incr_tail F k hi)
      ⟨h'.1.2, fun x => ⟨fun m => ⟨(h'.2 x).1 (.tail _ m), fun ex => h'.1.1 (ex ▸ m)⟩,
        fun ⟨hp, hne⟩ => match (h'.2 x).2 hp with
          | .head _ => absurd rfl hne
          | .tail _ m => m⟩⟩ (incr_tail F k hi')
    rw [ih]

end E

/-! ## drawings -/

variable (F : OF) (S : Sig)

inductive NK where
  | box (g : S.G) : NK
  | bend (o : Nat) : NK
  | src (o : Nat) : NK
  | snk (o : Nat) : NK

variable {S}

def getD : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => getD l i

def nOut : NK S → Nat
  | .box g => (S.cod g).length
  | .bend _ => 1
  | .src _ => 1
  | .snk _ => 0

def nIn : NK S → Nat
  | .box g => (S.dom g).length
  | .bend _ => 1
  | .src _ => 0
  | .snk _ => 1

def outLab : NK S → Nat → Nat
  | .box g, p => getD (S.cod g) p
  | .bend o, _ => o
  | .src o, _ => o
  | .snk _, _ => 0

def inLab : NK S → Nat → Nat
  | .box g, q => getD (S.dom g) q
  | .bend o, _ => o
  | .src _, _ => 0
  | .snk o, _ => o

def IsBox : NK S → Prop
  | .box _ => True
  | .bend _ => False
  | .src _ => False
  | .snk _ => False

variable (S)

structure Drw where
  nn : Nat
  kind : Nat → NK S
  px : Nat → F.K
  py : Nat → F.K
  tgt : Nat × Nat → Nat × Nat
  src : Nat × Nat → Nat × Nat
  wd : Nat → F.K
  ox : Nat → Nat → F.K
  ix : Nat → Nat → F.K

variable {F S} (G : Drw F S)

/-- e = (node, output port) is a segment -/
def Seg (e : Nat × Nat) : Prop := e.1 < G.nn ∧ e.2 < nOut (G.kind e.1)

def hiN (e : Nat × Nat) : Nat := (G.tgt e).1

/-- height strictly inside the segment -/
def Open (e : Nat × Nat) (y : F.K) : Prop := F.lt (G.py e.1) y ∧ F.lt y (G.py (hiN G e))

/-- the right end of a node's bar -/
def xr (k : Nat) : F.K := F.R.add (G.px k) (G.wd k)

/-- x of the start and end points of a segment -/
def xs (e : Nat × Nat) : F.K := F.R.add (G.px e.1) (G.ox e.1 e.2)
def xt (e : Nat × Nat) : F.K := F.R.add (G.px (hiN G e)) (G.ix (hiN G e) (G.tgt e).2)

/-- x of the segment at height y -/
def X (e : Nat × Nat) (y : F.K) : F.K :=
  F.R.add (xs G e) (F.R.mul (F.R.mul (sub F.R y (G.py e.1)) (sub F.R (xt G e) (xs G e)))
    (F.inv (sub F.R (G.py (hiN G e)) (G.py e.1))))

def lab (e : Nat × Nat) : Nat := outLab (G.kind e.1) e.2

structure Valid : Prop where
  tgtOk : ∀ e, Seg G e → (G.tgt e).1 < G.nn ∧ (G.tgt e).2 < nIn (G.kind (G.tgt e).1) ∧
    inLab (G.kind (G.tgt e).1) (G.tgt e).2 = lab G e ∧ G.src (G.tgt e) = e
  srcOk : ∀ m q, m < G.nn → q < nIn (G.kind m) → Seg G (G.src (m, q)) ∧ G.tgt (G.src (m, q)) = (m, q)
  prog : ∀ e, Seg G e → F.lt (G.py e.1) (G.py (hiN G e))
  segs : ∀ e e', Seg G e → Seg G e' → e ≠ e' → ∀ y, Open G e y → Open G e' y → X G e y ≠ X G e' y
  nodes : ∀ e k, Seg G e → k < G.nn → Open G e (G.py k) → F.lt (X G e (G.py k)) (G.px k) ∨ F.lt (xr G k) (X G e (G.py k))
  outOrd : ∀ n p p' y, n < G.nn → p < p' → p' < nOut (G.kind n) → Open G (n, p) y → Open G (n, p') y →
    F.lt (X G (n, p) y) (X G (n, p') y)
  inOrd : ∀ m q q' y, m < G.nn → q < q' → q' < nIn (G.kind m) → Open G (G.src (m, q)) y → Open G (G.src (m, q')) y →
    F.lt (X G (G.src (m, q)) y) (X G (G.src (m, q')) y)
  pts : ∀ k k', k < G.nn → k' < G.nn → k ≠ k' → G.py k = G.py k' → F.lt (xr G k) (G.px k') ∨ F.lt (xr G k') (G.px k)
  wd0 : ∀ k, k < G.nn → le F F.R.zero (G.wd k)
  oxIn : ∀ n p, n < G.nn → p < nOut (G.kind n) → le F F.R.zero (G.ox n p) ∧ le F (G.ox n p) (G.wd n)
  ixIn : ∀ m q, m < G.nn → q < nIn (G.kind m) → le F F.R.zero (G.ix m q) ∧ le F (G.ix m q) (G.wd m)

/-- box heights differ from the heights of all other nodes -/
def Generic : Prop := ∀ j k, j < G.nn → k < G.nn → IsBox (G.kind j) → j ≠ k → G.py j ≠ G.py k

/-! ## reading -/

def Lft (j : Nat) (e : Nat × Nat) : Prop := Seg G e ∧ Open G e (G.py j) ∧ F.lt (X G e (G.py j)) (G.px j)

def Rgt (j : Nat) (e : Nat × Nat) : Prop := Seg G e ∧ Open G e (G.py j) ∧ F.lt (xr G j) (X G e (G.py j))

def labs (l : List (Nat × Nat)) : List Nat := l.map (lab G)

def LayerOf (j : Nat) (ly : Ly S) : Prop :=
  ∃ g Ls Rs, G.kind j = .box g ∧ Enum (Lft G j) Ls ∧ Incr F (fun e => X G e (G.py j)) Ls ∧
    Enum (Rgt G j) Rs ∧ Incr F (fun e => X G e (G.py j)) Rs ∧ ly = ⟨labs G Ls, g, labs G Rs⟩

inductive Fa2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Fa2 R [] []
  | cons {a : α} {b : β} {l : List α} {m : List β} : R a b → Fa2 R l m → Fa2 R (a :: l) (b :: m)

def Reads (D : List (Ly S)) : Prop :=
  ∃ bl : List Nat, Enum (fun j => j < G.nn ∧ IsBox (G.kind j)) bl ∧ Incr F G.py bl ∧ Fa2 (LayerOf G) bl D

theorem box_inj {g g' : S.G} (h : (NK.box g : NK S) = .box g') : g = g' := by
  cases h; rfl

theorem layer_uniq {j : Nat} {ly ly' : Ly S} (h : LayerOf G j ly) (h' : LayerOf G j ly') : ly = ly' :=
  match h, h' with
  | ⟨g, Ls, Rs, hk, hL, iL, hR, iR, e⟩, ⟨g', Ls', Rs', hk', hL', iL', hR', iR', e'⟩ => by
    rw [e, e', enum_uniq F _ Ls Ls' _ hL iL hL' iL', enum_uniq F _ Rs Rs' _ hR iR hR' iR',
      box_inj (hk.symm.trans hk')]

theorem fa2_uniq {α β : Type} {R : α → β → Prop} (hR : ∀ a b b', R a b → R a b' → b = b') :
    {l : List α} → {m m' : List β} → Fa2 R l m → Fa2 R l m' → m = m'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 t1, .cons h2 t2 => by rw [hR _ _ _ h1 h2, fa2_uniq hR t1 t2]

/-- the reading is unique -/
theorem reads_uniq {D D' : List (Ly S)} (h : Reads G D) (h' : Reads G D') : D = D' :=
  match h, h' with
  | ⟨bl, he, hi, hf⟩, ⟨bl', he', hi', hf'⟩ => by
    have e : bl = bl' := enum_uniq F G.py bl bl' _ he hi he' hi'
    subst e
    exact fa2_uniq (R := LayerOf G) (fun _ _ _ h1 h2 => layer_uniq G h1 h2) hf hf'

/-! ## bars -/

theorem px_le_xr {G : Drw F S} (hv : Valid G) {k : Nat} (hk : k < G.nn) : le F (G.px k) (xr G k) := by
  match hv.wd0 k hk with
  | .inl h => exact .inl (by have := F.add_lt _ _ (G.px k) h; unfold xr; rw [F.R.add_comm (G.px k)]
                             rw [show F.R.add F.R.zero (G.px k) = G.px k by lib_ring] at this; exact this)
  | .inr e => exact .inr (by unfold xr; rw [← e]; lib_ring)

theorem node_ne_px {G : Drw F S} (hv : Valid G) {e : Nat × Nat} {k : Nat} (he : Seg G e) (hk : k < G.nn)
    (ho : Open G e (G.py k)) : X G e (G.py k) ≠ G.px k := fun h =>
  (hv.nodes e k he hk ho).elim (fun h' => F.irr _ (by rw [h] at h'; exact h'))
    (fun h' => (px_le_xr hv hk).elim (fun h'' => F.irr _ (F.trans _ _ _ (by rw [h] at h'; exact h') h''))
      (fun e' => F.irr _ (by rw [h, e'] at h'; exact h')))

theorem node_ne_xr {G : Drw F S} (hv : Valid G) {e : Nat × Nat} {k : Nat} (he : Seg G e) (hk : k < G.nn)
    (ho : Open G e (G.py k)) : X G e (G.py k) ≠ xr G k := fun h =>
  (hv.nodes e k he hk ho).elim
    (fun h' => (px_le_xr hv hk).elim (fun h'' => F.irr _ (F.trans _ _ _ h'' (by rw [h] at h'; exact h')))
      (fun e' => F.irr _ (by rw [h, ← e'] at h'; exact h')))
    (fun h' => F.irr _ (by rw [h] at h'; exact h'))

theorem le_trans' {a b c : F.K} (h1 : le F a b) (h2 : le F b c) : le F a c :=
  h1.elim (fun l => .inl (lt_of_lt_of_le F l h2)) (fun e => by rw [e]; exact h2)

theorem le_add_l {a b : F.K} (c : F.K) (h : le F a b) : le F (F.R.add c a) (F.R.add c b) :=
  h.elim (fun l => .inl (by
      have := F.add_lt _ _ c l
      rw [F.R.add_comm a, F.R.add_comm b] at this; exact this))
    (fun e => .inr (by rw [e]))

theorem le_self_add {b a : F.K} (h : le F F.R.zero a) : le F b (F.R.add b a) := by
  have := le_add_l b h
  rw [show F.R.add b F.R.zero = b by lib_ring] at this; exact this

/-- a port offset lies on the bar -/
theorem on_bar {G : Drw F S} {k : Nat} {o : F.K} (h : le F F.R.zero o ∧ le F o (G.wd k)) :
    le F (G.px k) (F.R.add (G.px k) o) ∧ le F (F.R.add (G.px k) o) (xr G k) :=
  ⟨le_self_add h.1, le_add_l (G.px k) h.2⟩

theorem xs_in {G : Drw F S} (hv : Valid G) {e : Nat × Nat} (he : Seg G e) :
    le F (G.px e.1) (xs G e) ∧ le F (xs G e) (xr G e.1) := on_bar (hv.oxIn e.1 e.2 he.1 he.2)

theorem xt_in {G : Drw F S} (hv : Valid G) {e : Nat × Nat} (he : Seg G e) :
    le F (G.px (hiN G e)) (xt G e) ∧ le F (xt G e) (xr G (hiN G e)) :=
  on_bar (hv.ixIn _ _ (hv.tgtOk e he).1 (hv.tgtOk e he).2.1)

/-- a point of one bar is off a disjoint bar -/
theorem off_bar {G : Drw F S} {P Q : Nat} {v : F.K}
    (h1 : le F (G.px Q) v) (h2 : le F v (xr G Q))
    (hd : F.lt (xr G P) (G.px Q) ∨ F.lt (xr G Q) (G.px P)) : F.lt v (G.px P) ∨ F.lt (xr G P) v :=
  hd.elim (fun h => .inr (lt_of_lt_of_le F h h1)) (fun h => .inl (lt_of_le_of_lt F h2 h))

theorem out_ne {a b v : F.K} (hab : le F a b) (h : F.lt v a ∨ F.lt b v) : v ≠ a ∧ v ≠ b :=
  h.elim (fun l => ⟨lt_ne F l, fun e => F.irr _ (by rw [e] at l; exact lt_of_lt_of_le F l hab)⟩)
    (fun l => ⟨fun e => F.irr _ (by rw [e] at l; exact lt_of_le_of_lt F hab l), fun e => F.irr _ (by rw [e] at l; exact l)⟩)

end TP

end Found

#print axioms Found.TP.enum_uniq
#print axioms Found.TP.layer_uniq
#print axioms Found.TP.reads_uniq
#print axioms Found.TP.incr_head
#print axioms Found.TP.incr_tail
#print axioms Found.TP.box_inj
#print axioms Found.TP.fa2_uniq
#print axioms Found.TP.px_le_xr
#print axioms Found.TP.node_ne_px
#print axioms Found.TP.node_ne_xr
#print axioms Found.TP.le_trans'
#print axioms Found.TP.le_add_l
#print axioms Found.TP.le_self_add
#print axioms Found.TP.on_bar
#print axioms Found.TP.xs_in
#print axioms Found.TP.xt_in
#print axioms Found.TP.off_bar
#print axioms Found.TP.out_ne
