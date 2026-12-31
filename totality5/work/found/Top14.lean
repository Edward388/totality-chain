/-
  T193 (topological), part 14. found/Top14 — the reading after two boxes
  swap heights (lower box on the left at the meeting): the two boxes are
  adjacent in the height order, every other box keeps its layer, the two
  layers are replaced by an interchange; so the readings differ by one
  interchange move.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Top13

namespace Found

namespace TP

open DetChain LibRing SD

variable {F : OF} {S : Sig}

/-! ## lists -/

theorem fa2_app {α β : Type} {R : α → β → Prop} : (a : List α) → {l : List α} → {m : List β} → Fa2 R (a ++ l) m →
    ∃ ma mb, m = ma ++ mb ∧ Fa2 R a ma ∧ Fa2 R l mb
  | [], _, m, h => ⟨[], m, rfl, .nil, h⟩
  | _ :: a, _, _, .cons h t => match fa2_app a t with
    | ⟨ma, mb, e, ha, hb⟩ => ⟨_ :: ma, mb, by rw [e]; rfl, .cons h ha, hb⟩

theorem fa2_join {α β : Type} {R : α → β → Prop} : {a : List α} → {ma : List β} → Fa2 R a ma → {l : List α} → {mb : List β} →
    Fa2 R l mb → Fa2 R (a ++ l) (ma ++ mb)
  | _, _, .nil, _, _, h => h
  | _, _, .cons h t, _, _, h' => .cons h (fa2_join t h')

theorem istep_pre (DA : List (Ly S)) {D D' : List (Ly S)} (h : IStep D D') : IStep (DA ++ D) (DA ++ D') := by
  induction DA with
  | nil => exact h
  | cons l DA ih => exact .cons l ih

theorem split_nat {x : Nat} : {l : List Nat} → x ∈ l → ∃ a b, l = a ++ x :: b
  | _ :: b, .head _ => ⟨[], b, rfl⟩
  | y :: _, .tail _ m => match split_nat m with
    | ⟨a, b, e⟩ => ⟨y :: a, b, by rw [e]; rfl⟩

theorem incr_app_inv {α : Type} (k : α → F.K) : (a : List α) → {b : List α} → Incr F k (a ++ b) →
    Incr F k a ∧ Incr F k b ∧ ∀ x y, x ∈ a → y ∈ b → F.lt (k x) (k y)
  | [], _, h => ⟨trivial, h, fun _ _ m => nomatch m⟩
  | x :: a, _, h =>
    have ih := incr_app_inv k a (incr_tail F k h)
    ⟨incr_cons k ih.1 (fun z m => incr_head F k h z (mem_appG.2 (.inl m))), ih.2.1,
     fun u v mu mv => match mu with
      | .head _ => incr_head F k h v (mem_appG.2 (.inr mv))
      | .tail _ m => ih.2.2 u v m mv⟩

/-- two keys adjacent in a sorted list -/
theorem adjacent {k : Nat → F.K} {l : List Nat} (hi : Incr F k l) {p q : Nat} (hp : p ∈ l) (hq : q ∈ l)
    (hpq : F.lt (k p) (k q)) (gap : ∀ x, x ∈ l → F.lt (k p) (k x) → F.lt (k x) (k q) → False) :
    ∃ a b, l = a ++ p :: q :: b := by
  match split_nat hp with
  | ⟨a, c, e⟩ =>
    rw [e] at hi hq
    have hi' := incr_app_inv k a hi
    match c, hi', hq with
    | [], _, hq' => exact match mem_appG.1 hq' with
      | .inl m => absurd (hi'.2.2 q p m (.head _)) (lt_asymm F hpq)
      | .inr m => match m with
        | .head _ => absurd hpq (F.irr _)
        | .tail _ m' => nomatch m'
    | c0 :: c, hi'', hq' =>
      have hc0 : F.lt (k p) (k c0) := incr_head F k hi''.2.1 c0 (.head _)
      refine ⟨a, c, ?_⟩
      rw [e]
      match mem_appG.1 hq' with
      | .inl m => exact absurd (hi''.2.2 q p m (.head _)) (lt_asymm F hpq)
      | .inr m =>
        match m with
        | .head _ => exact absurd hpq (F.irr _)
        | .tail _ m' =>
          match m' with
          | .head _ => rfl
          | .tail _ m'' =>
            exact (gap c0 (by rw [e]; exact mem_appG.2 (.inr (.tail _ (.head _)))) hc0
              (incr_head F k (incr_tail F k hi''.2.1) q m'')).elim

theorem fa2_mono {α β : Type} {R R' : α → β → Prop} : {l : List α} → {m : List β} → (∀ x y, x ∈ l → R x y → R' x y) →
    Fa2 R l m → Fa2 R' l m
  | _, _, _, .nil => .nil
  | _, _, h, .cons r t => .cons (h _ _ (.head _) r) (fa2_mono (fun x y m r => h x y (.tail _ m) r) t)

theorem nd_swap {α : Type} {p q : α} : (a : List α) → {b : List α} → NdG (a ++ p :: q :: b) → NdG (a ++ q :: p :: b)
  | [], _, h => ⟨fun m => match m with
      | .head _ => h.1 (.head _)
      | .tail _ m' => h.2.1 m', ⟨fun m => h.1 (.tail _ m), h.2.2⟩⟩
  | _ :: a, _, h => ⟨fun m => h.1 (mem_appG.2 ((mem_appG.1 m).elim .inl (fun m' => .inr (match m' with
      | .head _ => .tail _ (.head _)
      | .tail _ (.head _) => .head _
      | .tail _ (.tail _ m'') => .tail _ (.tail _ m''))))), nd_swap a h.2⟩

theorem mem_swap {α : Type} {p q x : α} (a b : List α) : x ∈ a ++ q :: p :: b ↔ x ∈ a ++ p :: q :: b :=
  ⟨fun m => mem_appG.2 ((mem_appG.1 m).elim .inl (fun m' => .inr (match m' with
      | .head _ => .tail _ (.head _)
      | .tail _ (.head _) => .head _
      | .tail _ (.tail _ m'') => .tail _ (.tail _ m'')))),
   fun m => mem_appG.2 ((mem_appG.1 m).elim .inl (fun m' => .inr (match m' with
      | .head _ => .tail _ (.head _)
      | .tail _ (.head _) => .head _
      | .tail _ (.tail _ m'') => .tail _ (.tail _ m''))))⟩

theorem nd_notin {α : Type} {p : α} : (a : List α) → {b : List α} → NdG (a ++ p :: b) → (¬ p ∈ a) ∧ ¬ p ∈ b
  | [], _, h => ⟨(fun m => nomatch m), h.1⟩
  | _ :: a, _, h => ⟨fun m => match m with
      | .head _ => h.1 (mem_appG.2 (.inr (.head _)))
      | .tail _ m' => (nd_notin a h.2).1 m', (nd_notin a h.2).2⟩

theorem nd_notin2 {α : Type} {p q : α} : (a : List α) → {b : List α} → NdG (a ++ p :: q :: b) → (¬ q ∈ a) ∧ ¬ q ∈ b
  | [], _, h => ⟨(fun m => nomatch m), h.2.1⟩
  | _ :: a, _, h => ⟨fun m => match m with
      | .head _ => h.1 (mem_appG.2 (.inr (.tail _ (.head _))))
      | .tail _ m' => (nd_notin2 a h.2).1 m', (nd_notin2 a h.2).2⟩

section Z

variable {G0 G1 : Drw F S} {Fm : F.K → Drw F S} {P Q : Nat} (sw : Swap G0 G1 Fm P Q)
include sw

/-- the reading after the swap (lower box on the left at the meeting) -/
theorem swapA_reads {ts : F.K} (t0 : F.lt F.R.zero ts) (t1 : F.lt ts F.R.one) (hmt : (Fm ts).py P = (Fm ts).py Q)
    (hA : F.lt (xr G0 P) (G0.px Q)) (hv0 : Valid G0) (hv1 : Valid G1)
    (hgen : ∀ R, R < G0.nn → IsBox (G0.kind R) → R ≠ P → R ≠ Q → BoxGen Fm G0.nn R)
    {D : List (Ly S)} (h : Reads G0 D) : ∃ D', Reads G1 D' ∧ IStep D D' := by
  match h with
  | ⟨bl, he, hi, hf⟩ =>
  have hPb : P ∈ bl := (he.2 P).2 ⟨sw.hP, sw.bP⟩
  have hQb : Q ∈ bl := (he.2 Q).2 ⟨sw.hQ, sw.bQ⟩
  match adjacent hi hPb hQb sw.lo0 (fun x m a b =>
      have hx := (he.2 x).1 m
      gap0 sw hx.1 (fun e => F.irr _ (by rw [e] at a; exact a)) (fun e => F.irr _ (by rw [e] at b; exact b)) a b) with
  | ⟨a, b, ebl⟩ =>
  rw [ebl] at hf he hi
  match fa2_app a hf with
  | ⟨ma, mb, eD, ha, hb⟩ =>
  match hb with
  | .cons (b := lyP) hlP (.cons (b := lyQ) hlQ (m := mb') hb') =>
  match swap_layers sw t0 t1 hmt hA hv0 hv1 hlP hlQ with
  | ⟨lyQ', lyP', LQ', LP', ist⟩ =>
  have nd := he.1
  have nP := nd_notin a nd
  have nQ := nd_notin2 a nd
  have inbl : ∀ x, x ∈ a ∨ x ∈ b → x < G0.nn ∧ IsBox (G0.kind x) := fun x h' => (he.2 x).1 (h'.elim
    (fun m => mem_appG.2 (.inl m)) (fun m => mem_appG.2 (.inr (.tail _ (.tail _ m)))))
  have neP : ∀ x, x ∈ a ∨ x ∈ b → x ≠ P := fun x h' e => h'.elim (fun m => nP.1 (e ▸ m)) (fun m => nP.2 (e ▸ (.tail _ m)))
  have neQ : ∀ x, x ∈ a ∨ x ∈ b → x ≠ Q := fun x h' e => h'.elim (fun m => nQ.1 (e ▸ m)) (fun m => nQ.2 (e ▸ m))
  -- heights of other boxes keep their order with everything
  have up : ∀ x y, x ∈ a ∨ x ∈ b → y < G0.nn → x ≠ y → F.lt (G0.py x) (G0.py y) → F.lt (G1.py x) (G1.py y) :=
    fun x y hx hy hne h' => by
      have := (hh_keepF sw.fam (hgen x (inbl x hx).1 (inbl x hx).2 (neP x hx) (neQ x hx)) hy hne).2 h' F.R.one in1
      rw [pyF1 sw.fam, pyF1 sw.fam] at this; exact this
  have upP : ∀ y, y ∈ b → F.lt (G0.py P) (G0.py y) → F.lt (G1.py P) (G1.py y) := fun y hy h' => by
    have := (keepP sw (inbl y (.inr hy)).1 (neP y (.inr hy)) (neQ y (.inr hy))).2 h' F.R.one in1
    rw [pyF1 sw.fam, pyF1 sw.fam] at this; exact this
  have upQ : ∀ y, y ∈ b → F.lt (G0.py Q) (G0.py y) → F.lt (G1.py Q) (G1.py y) := fun y hy h' => by
    have := (keepQ sw (inbl y (.inr hy)).1 (neP y (.inr hy)) (neQ y (.inr hy))).2 h' F.R.one in1
    rw [pyF1 sw.fam, pyF1 sw.fam] at this; exact this
  have hiA := incr_app_inv G0.py a hi
  have hiB : Incr F G0.py (Q :: b) := incr_tail F _ hiA.2.1
  have incrA : Incr F G1.py a := incr_transfer G0.py G1.py a (fun x y mx my h' =>
    up x y (.inl mx) (inbl y (.inl my)).1 (fun e => F.irr _ (by rw [e] at h'; exact h')) h') hiA.1
  have incrB : Incr F G1.py b := incr_transfer G0.py G1.py b (fun x y mx my h' =>
    up x y (.inr mx) (inbl y (.inr my)).1 (fun e => F.irr _ (by rw [e] at h'; exact h')) h') (incr_tail F _ hiB)
  have incrQPb : Incr F G1.py (Q :: P :: b) :=
    incr_cons _ (incr_cons _ incrB (fun y m => upP y m (incr_head F _ hiA.2.1 y (.tail _ m))))
      (fun y m => match m with
        | .head _ => sw.hi1
        | .tail _ m' => upQ y m' (incr_head F _ hiB y m'))
  have cross : ∀ x y, x ∈ a → y ∈ Q :: P :: b → F.lt (G1.py x) (G1.py y) := fun x y mx my =>
    have h0 := hiA.2.2 x y mx (match my with
      | .head _ => .tail _ (.head _)
      | .tail _ (.head _) => .head _
      | .tail _ (.tail _ m) => .tail _ (.tail _ m))
    have hy : y < G0.nn := (he.2 y).1 (mem_appG.2 (.inr (match my with
      | .head _ => .tail _ (.head _)
      | .tail _ (.head _) => .head _
      | .tail _ (.tail _ m) => .tail _ (.tail _ m)))) |>.1
    up x y (.inl mx) hy (fun e => F.irr _ (by rw [e] at h0; exact h0)) h0
  refine ⟨ma ++ lyQ' :: lyP' :: mb', ⟨a ++ Q :: P :: b,
    ⟨nd_swap a nd, fun x => (mem_swap a b).trans ((he.2 x).trans (by rw [sw.fam.nn1, sw.fam.kind1]))⟩,
    incr_app _ a _ incrA incrQPb cross,
    fa2_join (fa2_mono (fun x y m r => layer_keep sw.fam (inbl x (.inl m)).1
        (hgen x (inbl x (.inl m)).1 (inbl x (.inl m)).2 (neP x (.inl m)) (neQ x (.inl m))) r) ha)
      (.cons LQ' (.cons LP' (fa2_mono (fun x y m r => layer_keep sw.fam (inbl x (.inr m)).1
        (hgen x (inbl x (.inr m)).1 (inbl x (.inr m)).2 (neP x (.inr m)) (neQ x (.inr m))) r) hb')))⟩,
    by rw [eD]; exact istep_pre ma (ist mb')⟩

end Z

end TP

end Found

#print axioms Found.TP.fa2_app
#print axioms Found.TP.adjacent
#print axioms Found.TP.swapA_reads
#print axioms Found.TP.fa2_join
#print axioms Found.TP.istep_pre
#print axioms Found.TP.split_nat
#print axioms Found.TP.incr_app_inv
#print axioms Found.TP.fa2_mono
#print axioms Found.TP.nd_swap
#print axioms Found.TP.mem_swap
#print axioms Found.TP.nd_notin
#print axioms Found.TP.nd_notin2
