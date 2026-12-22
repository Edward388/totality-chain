/-
  lib/acc/AccNechED.lean — T46 shared library, P vs NP cell 5' (combination C2 of work/PNP_MAG.md): element
  distinctness needs many leaves in every ACC0 formula. ED with K+1 blocks of r = w + u bits (block j is
  x (r·j), …, x (r·j + r − 1)) is true iff the blocks are pairwise different. For block i, outside block j gets the
  value (w free bits from a seed s) ++ (j in u bits); different seeds give different subfunctions on block i
  (sub_diff), so by nech_count each block carries 2^(w·K) ≤ 4·(ndA g + 5)^(3·(leaves of g in block i)), and summed
  over blocks (leaves_sum):
    ed_lb   2^(w·K·(K+1)) ≤ 4^(K+1) · (ndA g + 5)^(3·(leaves of g))   for every ACC0 formula g computing ED.
  With w = u = log(K+1) and n = (K+1)(w+u) variables this is leaves ≥ n²/(12·log n·log(ndA g + 5)) − O(n).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNechCount
import lib.acc.AccHadAgree

namespace LibAccNechED
open Found.Pnp815 LibAccNechAF LibAccNechSep LibAccNechCount

def getB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, t + 1 => getB l t

def rdF (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => f 0 :: rdF (fun t => f (t + 1)) n

theorem rdF_congr : ∀ n (f g : Nat → Bool), (∀ t, t < n → f t = g t) → rdF f n = rdF g n
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    show f 0 :: rdF (fun t => f (t + 1)) n = g 0 :: rdF (fun t => g (t + 1)) n
    rw [h 0 (Nat.zero_lt_succ n), rdF_congr n _ _ (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))]

theorem len_rdF : ∀ n (f : Nat → Bool), (rdF f n).length = n
  | 0, _ => rfl
  | n + 1, f => congrArg Nat.succ (len_rdF n (fun t => f (t + 1)))

theorem rdF_get : ∀ (L : List Bool) (f : Nat → Bool), (∀ t, t < L.length → f t = getB L t) → rdF f L.length = L
  | [], _, _ => rfl
  | b :: L, f, h => by
    show f 0 :: rdF (fun t => f (t + 1)) L.length = b :: L
    rw [h 0 (Nat.zero_lt_succ _), rdF_get L (fun t => f (t + 1)) (fun t ht => h (t + 1) (Nat.succ_lt_succ ht))]
    rfl

theorem get_rdF : ∀ n (f : Nat → Bool) t, t < n → getB (rdF f n) t = f t
  | 0, _, t, h => absurd h (Nat.not_lt_zero t)
  | _ + 1, _, 0, _ => rfl
  | n + 1, f, t + 1, h => get_rdF n (fun t => f (t + 1)) t (Nat.lt_of_succ_lt_succ h)

theorem ne_get : ∀ a b : List Bool, a.length = b.length → a ≠ b → ∃ p, p < a.length ∧ getB a p ≠ getB b p
  | [], [], _, h => absurd rfl h
  | [], _ :: _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], hl, _ => Nat.noConfusion hl
  | x :: a, y :: b, hl, h => by
    cases x with
    | false => cases y with
      | true => exact ⟨0, Nat.zero_lt_succ _, fun e => Bool.noConfusion e⟩
      | false =>
        match ne_get a b (Nat.succ.inj hl) (fun e => h (by rw [e])) with
        | ⟨p, hp, hn⟩ => exact ⟨p + 1, Nat.succ_lt_succ hp, hn⟩
    | true => cases y with
      | false => exact ⟨0, Nat.zero_lt_succ _, fun e => Bool.noConfusion e⟩
      | true =>
        match ne_get a b (Nat.succ.inj hl) (fun e => h (by rw [e])) with
        | ⟨p, hp, hn⟩ => exact ⟨p + 1, Nat.succ_lt_succ hp, hn⟩

theorem lenApp {α : Type} : ∀ (a b : List α), (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = a.length + 1 + b.length
    rw [lenApp a b]
    generalize a.length = p; generalize b.length = q; lib_nat

theorem appS {α : Type} : ∀ (a1 a2 b1 b2 : List α), a1.length = a2.length → a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => Nat.noConfusion hl
  | _ :: _, [], _, _, hl, _ => Nat.noConfusion hl
  | _ :: a1, _ :: a2, b1, b2, hl, h => by
    have hc := List.cons.inj h
    have ih := appS a1 a2 b1 b2 (Nat.succ.inj hl) hc.2
    rw [hc.1, ih.1]; exact ⟨rfl, ih.2⟩

def beqL : List Bool → List Bool → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: l, b :: m => cond a b (!b) && beqL l m

theorem beqL_refl : ∀ a, beqL a a = true
  | [] => rfl
  | x :: l => by
    show (cond x x (!x) && beqL l l) = true
    rw [beqL_refl l]; cases x <;> rfl

theorem and_true_l {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · exact ⟨rfl, rfl⟩

theorem cond_eq {a b : Bool} (h : cond a b (!b) = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion h
  · exact Bool.noConfusion h
  · rfl

theorem beqL_eq : ∀ a b, beqL a b = true → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | x :: l, y :: m, h => by
    have h' := and_true_l (show (cond x y (!y) && beqL l m) = true from h)
    rw [cond_eq h'.1, beqL_eq l m h'.2]

def memL (a : List Bool) : List (List Bool) → Bool
  | [] => false
  | b :: l => beqL a b || memL a l

def dupB : List (List Bool) → Bool
  | [] => false
  | a :: l => memL a l || dupB l

def blk (x : Nat → Bool) (r j : Nat) : List Bool := rdF (fun t => x (r * j + t)) r

def blks (x : Nat → Bool) (r : Nat) : Nat → List (List Bool)
  | 0 => []
  | j + 1 => blk x r j :: blks x r j

/-- element distinctness on K + 1 blocks of r bits. -/
def edB (K r : Nat) (x : Nat → Bool) : Bool := !dupB (blks x r (K + 1))

theorem or_true_r (a : Bool) : (a || true) = true := by cases a <;> rfl

theorem mem_blks (x : Nat → Bool) (r : Nat) (a : List Bool) : ∀ k j, j < k → blk x r j = a → memL a (blks x r k) = true
  | 0, j, h, _ => absurd h (Nat.not_lt_zero j)
  | k + 1, j, h, e => by
    show (beqL a (blk x r k) || memL a (blks x r k)) = true
    match Nat.le.dest (Nat.le_of_lt_succ h) with
    | ⟨0, ed⟩ =>
      have e2 : blk x r k = a := by rw [← ed]; exact e
      rw [e2, beqL_refl]; rfl
    | ⟨d + 1, ed⟩ =>
      have hl : j < k := Nat.le.intro (show j + 1 + d = k by rw [← ed]; generalize j = c; generalize d = c'; lib_nat)
      rw [mem_blks x r a k j hl e]; exact or_true_r _

theorem dup_true (x : Nat → Bool) (r : Nat) : ∀ k j j', j < j' → j' < k → blk x r j = blk x r j' → dupB (blks x r k) = true
  | 0, _, j', _, h, _ => absurd h (Nat.not_lt_zero j')
  | k + 1, j, j', hjj, hj', e => by
    show (memL (blk x r k) (blks x r k) || dupB (blks x r k)) = true
    match Nat.le.dest (Nat.le_of_lt_succ hj') with
    | ⟨0, ed⟩ =>
      have h1 : j < k := by rw [← ed]; exact hjj
      have h2 : blk x r j = blk x r k := by rw [← ed]; exact e
      rw [mem_blks x r (blk x r k) k j h1 h2]; rfl
    | ⟨d + 1, ed⟩ =>
      have hl : j' < k := Nat.le.intro (show j' + 1 + d = k by rw [← ed]; generalize j' = c; generalize d = c'; lib_nat)
      rw [dup_true x r k j j' hjj hl e]; exact or_true_r _

theorem memL_false (x : Nat → Bool) (r : Nat) (a : List Bool) : ∀ k, (∀ j, j < k → blk x r j ≠ a) → memL a (blks x r k) = false
  | 0, _ => rfl
  | k + 1, h => by
    show (beqL a (blk x r k) || memL a (blks x r k)) = false
    have hb : beqL a (blk x r k) = false := by
      cases e : beqL a (blk x r k) with
      | false => rfl
      | true => exact absurd (beqL_eq _ _ e).symm (h k (Nat.lt_succ_self k))
    rw [hb, memL_false x r a k (fun j hj => h j (Nat.lt_succ_of_lt hj))]; rfl

theorem dup_false (x : Nat → Bool) (r : Nat) : ∀ k, (∀ j j', j < j' → j' < k → blk x r j ≠ blk x r j') → dupB (blks x r k) = false
  | 0, _ => rfl
  | k + 1, h => by
    show (memL (blk x r k) (blks x r k) || dupB (blks x r k)) = false
    rw [memL_false x r (blk x r k) k (fun j hj e => h j k hj (Nat.lt_succ_self k) e),
      dup_false x r k (fun j j' a b => h j j' a (Nat.lt_succ_of_lt b))]; rfl

theorem ne_lt (a b : Nat) (h : a ≠ b) : a < b ∨ b < a :=
  match Nat.lt_or_ge a b with
  | .inl l => .inl l
  | .inr g => match Nat.le.dest g with
    | ⟨0, e⟩ => absurd e.symm h
    | ⟨d + 1, e⟩ => .inr (Nat.le.intro (show b + 1 + d = a by rw [← e]; generalize b = c; generalize d = c'; lib_nat))

/-- two equal blocks: ED is false. -/
theorem ed_false (K r : Nat) (x : Nat → Bool) (a b : Nat) (ha : a < K + 1) (hb : b < K + 1) (hab : a ≠ b)
    (e : blk x r a = blk x r b) : edB K r x = false := by
  show (!dupB (blks x r (K + 1))) = false
  match ne_lt a b hab with
  | .inl l => rw [dup_true x r (K + 1) a b l hb e]; rfl
  | .inr l => rw [dup_true x r (K + 1) b a l ha e.symm]; rfl

/-- pairwise different blocks: ED is true. -/
theorem ed_true (K r : Nat) (x : Nat → Bool) (h : ∀ a b, a < b → b < K + 1 → blk x r a ≠ blk x r b) : edB K r x = true := by
  show (!dupB (blks x r (K + 1))) = true
  rw [dup_false x r (K + 1) h]; rfl

theorem pos_dv (r j t : Nat) (ht : t < r) : LibMod.dv r (r * j + t) = j :=
  (LibMod.md_unique (n := r) (a := r * j + t) (q := j) (r := t) ht rfl).2
theorem pos_md (r j t : Nat) (ht : t < r) : LibMod.md r (r * j + t) = t :=
  (LibMod.md_unique (n := r) (a := r * j + t) (q := j) (r := t) ht rfl).1

def inBi (r i : Nat) (p : Nat) : Bool := Nat.beq (LibMod.dv r p) i

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem blk_mix_in (r i : Nat) (y z : Nat → Bool) : blk (mix (inBi r i) y z) r i = blk y r i :=
  rdF_congr r _ _ (fun t ht => by
    show cond (Nat.beq (LibMod.dv r (r * i + t)) i) (y (r * i + t)) (z (r * i + t)) = y (r * i + t)
    rw [pos_dv r i t ht, LibMod.beq_self]; rfl)

theorem blk_mix_out (r i j : Nat) (y z : Nat → Bool) (hj : j ≠ i) : blk (mix (inBi r i) y z) r j = blk z r j :=
  rdF_congr r _ _ (fun t ht => by
    show cond (Nat.beq (LibMod.dv r (r * j + t)) i) (y (r * j + t)) (z (r * j + t)) = z (r * j + t)
    rw [pos_dv r j t ht, beq_ne hj]; rfl)

def asg (r : Nat) (V : Nat → List Bool) (p : Nat) : Bool := getB (V (LibMod.dv r p)) (LibMod.md r p)

theorem blk_asg (r : Nat) (V : Nat → List Bool) (j : Nat) (hl : (V j).length = r) : blk (asg r V) r j = V j := by
  have h := rdF_get (V j) (fun t => asg r V (r * j + t)) (fun t ht => by
    have ht' : t < r := by rw [← hl]; exact ht
    show getB (V (LibMod.dv r (r * j + t))) (LibMod.md r (r * j + t)) = getB (V j) t
    rw [pos_dv r j t ht', pos_md r j t ht'])
  rw [hl] at h; exact h

def seg (w : Nat) (s : List Bool) (q : Nat) : List Bool := rdF (fun t => getB s (w * q + t)) w

theorem len_seg (w : Nat) (s : List Bool) (q : Nat) : (seg w s q).length = w := len_rdF w _

def slot (i j : Nat) : Nat := cond (Nat.ble (j + 1) i) j (j - 1)
def unslot (i q : Nat) : Nat := cond (Nat.ble (q + 1) i) q (q + 1)

theorem slot_unslot (i q : Nat) : slot i (unslot i q) = q := by
  show slot i (cond (Nat.ble (q + 1) i) q (q + 1)) = q
  cases hq : Nat.ble (q + 1) i with
  | true => show cond (Nat.ble (q + 1) i) q (q - 1) = q; rw [hq]; rfl
  | false =>
    have h2 : Nat.ble (q + 1 + 1) i = false := by
      cases e : Nat.ble (q + 1 + 1) i with
      | false => rfl
      | true =>
        have := Nat.ble_eq_true_of_le (Nat.le_trans (Nat.le_succ (q + 1)) (Nat.le_of_ble_eq_true e))
        rw [hq] at this; exact Bool.noConfusion this
    show cond (Nat.ble (q + 1 + 1) i) (q + 1) (q + 1 - 1) = q
    rw [h2]; rfl

theorem unslot_ne (i q : Nat) : unslot i q ≠ i := by
  show cond (Nat.ble (q + 1) i) q (q + 1) ≠ i
  cases hq : Nat.ble (q + 1) i with
  | true =>
    intro e
    have hl := Nat.le_of_ble_eq_true hq
    rw [show cond true q (q + 1) = q from rfl] at e
    rw [e] at hl; exact Nat.lt_irrefl i hl
  | false =>
    intro e
    have : Nat.ble (q + 1) i = true := by
      rw [show cond false q (q + 1) = q + 1 from rfl] at e
      rw [e]; exact Nat.ble_eq_true_of_le (Nat.le_refl i)
    rw [hq] at this; exact Bool.noConfusion this

theorem unslot_lt (i q K : Nat) (h : q < K) : unslot i q < K + 1 := by
  show cond (Nat.ble (q + 1) i) q (q + 1) < K + 1
  cases Nat.ble (q + 1) i with
  | true => exact Nat.lt_succ_of_lt h
  | false => exact Nat.succ_lt_succ h

/-- the value of outside block j for seed s. -/
def V (w u i : Nat) (s : List Bool) (j : Nat) : List Bool := seg w s (slot i j) ++ LibAccHadAgree.binT u j

theorem len_V (w u i : Nat) (s : List Bool) (j : Nat) : (V w u i s j).length = w + u := by
  show (seg w s (slot i j) ++ LibAccHadAgree.binT u j).length = w + u
  rw [lenApp, len_seg, LibAccHadAgree.len_binT]

theorem V_id (w u i : Nat) (s1 s2 : List Bool) (a b : Nat) (ha : a < 2 ^ u) (hb : b < 2 ^ u)
    (e : V w u i s1 a = V w u i s2 b) : a = b :=
  LibAccHadAgree.binT_inj u a b ha hb
    (appS (seg w s1 (slot i a)) (seg w s2 (slot i b)) _ _ (by rw [len_seg, len_seg]) e).2

theorem V_seg (w u i : Nat) (s1 s2 : List Bool) (a : Nat) (e : V w u i s1 a = V w u i s2 a) :
    seg w s1 (slot i a) = seg w s2 (slot i a) :=
  (appS (seg w s1 (slot i a)) (seg w s2 (slot i a)) _ _ (by rw [len_seg, len_seg]) e).1

def zOf (w u i : Nat) (s : List Bool) : Nat → Bool := asg (w + u) (V w u i s)
def yOf (w u : Nat) (v : List Bool) : Nat → Bool := asg (w + u) (fun _ => v)

theorem blk_case (_K w u i : Nat) (v : List Bool) (hv : v.length = w + u) (s : List Bool) (a : Nat) :
    (a = i ∧ blk (mix (inBi (w + u) i) (yOf w u v) (zOf w u i s)) (w + u) a = v) ∨
    (a ≠ i ∧ blk (mix (inBi (w + u) i) (yOf w u v) (zOf w u i s)) (w + u) a = V w u i s a) := by
  cases e : Nat.beq a i with
  | true =>
    have ea := Nat.eq_of_beq_eq_true e
    refine .inl ⟨ea, ?_⟩
    rw [ea, blk_mix_in]; exact blk_asg (w + u) (fun _ => v) i hv
  | false =>
    have ha : a ≠ i := fun ea => by rw [ea, LibMod.beq_self] at e; exact Bool.noConfusion e
    refine .inr ⟨ha, ?_⟩
    rw [blk_mix_out _ _ _ _ _ ha]; exact blk_asg (w + u) (V w u i s) a (len_V w u i s a)

theorem lt_of_mul_lt (w q K t : Nat) (h : w * q + t < w * K) : q < K :=
  match Nat.lt_or_ge q K with
  | .inl l => l
  | .inr g => absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul_left w g) (Nat.le_add_right _ t))) (Nat.lt_irrefl _)

theorem lt_irr_of {a b : Nat} (h : a < b) (e : a = b) : False := by rw [e] at h; exact Nat.lt_irrefl b h

/-- **Different seeds give different subfunctions on block i.** -/
theorem sub_diff (K w u i : Nat) (hw : 0 < w) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1) (s s' : List Bool)
    (hs : s.length = w * K) (hs' : s'.length = w * K) (hne : s ≠ s') :
    ∃ y, edB K (w + u) (mix (inBi (w + u) i) y (zOf w u i s)) ≠ edB K (w + u) (mix (inBi (w + u) i) y (zOf w u i s')) := by
  match ne_get s s' (hs.trans hs'.symm) hne with
  | ⟨p, hp, hd⟩ =>
    have sp := LibMod.spec w p
    have ht := LibMod.md_lt hw p
    have hp' : w * LibMod.dv w p + LibMod.md w p < w * K := by rw [← sp, ← hs]; exact hp
    have hq := lt_of_mul_lt w _ K _ hp'
    have hsg : seg w s (LibMod.dv w p) ≠ seg w s' (LibMod.dv w p) := fun e => hd (by
      have e2 := congrArg (fun l => getB l (LibMod.md w p)) e
      have g1 := get_rdF w (fun t => getB s (w * LibMod.dv w p + t)) (LibMod.md w p) ht
      have g2 := get_rdF w (fun t => getB s' (w * LibMod.dv w p + t)) (LibMod.md w p) ht
      have e3 : getB s (w * LibMod.dv w p + LibMod.md w p) = getB s' (w * LibMod.dv w p + LibMod.md w p) :=
        g1.symm.trans (e2.trans g2)
      rw [← sp] at e3; exact e3)
    have hj : unslot i (LibMod.dv w p) ≠ i := unslot_ne i _
    have hjK : unslot i (LibMod.dv w p) < K + 1 := unslot_lt i _ K hq
    have hsl : slot i (unslot i (LibMod.dv w p)) = LibMod.dv w p := slot_unslot i _
    have hj2 : unslot i (LibMod.dv w p) < 2 ^ u := Nat.lt_of_lt_of_le hjK hu
    have hv := len_V w u i s (unslot i (LibMod.dv w p))
    refine ⟨yOf w u (V w u i s (unslot i (LibMod.dv w p))), fun e => ?_⟩
    have f1 : edB K (w + u) (mix (inBi (w + u) i) (yOf w u (V w u i s (unslot i (LibMod.dv w p)))) (zOf w u i s)) = false := by
      have bi := (blk_mix_in (w + u) i (yOf w u (V w u i s (unslot i (LibMod.dv w p)))) (zOf w u i s)).trans
        (blk_asg (w + u) (fun _ => V w u i s (unslot i (LibMod.dv w p))) i hv)
      have bj := (blk_mix_out (w + u) i _ (yOf w u (V w u i s (unslot i (LibMod.dv w p)))) (zOf w u i s) hj).trans
        (blk_asg (w + u) (V w u i s) _ (len_V w u i s _))
      exact ed_false K (w + u) _ i _ hi hjK (fun e => hj e.symm) (bi.trans bj.symm)
    have cross : ∀ b, b < K + 1 → V w u i s (unslot i (LibMod.dv w p)) ≠ V w u i s' b := fun b hb e2 =>
      match Nat.decEq b (unslot i (LibMod.dv w p)) with
      | isTrue hb' => by
        rw [hb'] at e2
        have := V_seg w u i s s' _ e2
        rw [hsl] at this; exact hsg this
      | isFalse hb' => hb' (V_id w u i s s' _ b hj2 (Nat.lt_of_lt_of_le hb hu) e2).symm
    have f2 : edB K (w + u) (mix (inBi (w + u) i) (yOf w u (V w u i s (unslot i (LibMod.dv w p)))) (zOf w u i s')) = true :=
      ed_true K (w + u) _ (fun a b hab hb e2 =>
        match blk_case K w u i _ hv s' a, blk_case K w u i _ hv s' b with
        | .inl ⟨ea, _⟩, .inl ⟨eb, _⟩ => lt_irr_of hab (ea.trans eb.symm)
        | .inl ⟨_, ba⟩, .inr ⟨_, bb⟩ => cross b hb (ba.symm.trans (e2.trans bb))
        | .inr ⟨_, ba⟩, .inl ⟨_, bb⟩ => cross a (Nat.lt_trans hab hb) (bb.symm.trans (e2.symm.trans ba))
        | .inr ⟨_, ba⟩, .inr ⟨_, bb⟩ =>
          lt_irr_of hab (V_id w u i s' s' a b (Nat.lt_of_lt_of_le (Nat.lt_trans hab hb) hu) (Nat.lt_of_lt_of_le hb hu)
            (ba.symm.trans (e2.trans bb))))
    rw [f1, f2] at e; exact Bool.noConfusion e

theorem nonconst (K w u i : Nat) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1) (s : List Bool) :
    edB K (w + u) (mix (inBi (w + u) i) (yOf w u (V w u i s (unslot i 0))) (zOf w u i s)) ≠
    edB K (w + u) (mix (inBi (w + u) i) (yOf w u (V w u i s i)) (zOf w u i s)) := by
  intro e
  have hj : unslot i 0 ≠ i := unslot_ne i 0
  have hjK : unslot i 0 < K + 1 := unslot_lt i 0 K hK
  have hv := len_V w u i s (unslot i 0)
  have f1 : edB K (w + u) (mix (inBi (w + u) i) (yOf w u (V w u i s (unslot i 0))) (zOf w u i s)) = false := by
    have bi := (blk_mix_in (w + u) i (yOf w u (V w u i s (unslot i 0))) (zOf w u i s)).trans
      (blk_asg (w + u) (fun _ => V w u i s (unslot i 0)) i hv)
    have bj := (blk_mix_out (w + u) i _ (yOf w u (V w u i s (unslot i 0))) (zOf w u i s) hj).trans
      (blk_asg (w + u) (V w u i s) _ (len_V w u i s _))
    exact ed_false K (w + u) _ i _ hi hjK (fun e => hj e.symm) (bi.trans bj.symm)
  have hi2 : i < 2 ^ u := Nat.lt_of_lt_of_le hi hu
  have f2 : edB K (w + u) (mix (inBi (w + u) i) (yOf w u (V w u i s i)) (zOf w u i s)) = true :=
    ed_true K (w + u) _ (fun a b hab hb e2 =>
      match blk_case K w u i _ (len_V w u i s i) s a, blk_case K w u i _ (len_V w u i s i) s b with
      | .inl ⟨ea, _⟩, .inl ⟨eb, _⟩ => lt_irr_of hab (ea.trans eb.symm)
      | .inl ⟨_, ba⟩, .inr ⟨hb', bb⟩ =>
        hb' (V_id w u i s s i b hi2 (Nat.lt_of_lt_of_le hb hu) (ba.symm.trans (e2.trans bb))).symm
      | .inr ⟨ha', ba⟩, .inl ⟨_, bb⟩ =>
        ha' (V_id w u i s s i a hi2 (Nat.lt_of_lt_of_le (Nat.lt_trans hab hb) hu) (bb.symm.trans (e2.symm.trans ba))).symm
      | .inr ⟨_, ba⟩, .inr ⟨_, bb⟩ =>
        lt_irr_of hab (V_id w u i s s a b (Nat.lt_of_lt_of_le (Nat.lt_trans hab hb) hu) (Nat.lt_of_lt_of_le hb hu)
          (ba.symm.trans (e2.trans bb))))
  rw [f1, f2] at e; exact Bool.noConfusion e

def allB : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => LibAccMcsp.mapB (fun a => false :: a) (allB n) ++ LibAccMcsp.mapB (fun a => true :: a) (allB n)

theorem len_allB : ∀ n, (allB n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show (LibAccMcsp.mapB (fun a => false :: a) (allB n) ++ LibAccMcsp.mapB (fun a => true :: a) (allB n)).length = 2 ^ n * 2
    rw [lenApp, len_map, len_map, len_allB n]
    generalize 2 ^ n = X; lib_nat

theorem allB_len : ∀ n (a : List Bool), LibAccMcsp.Mem a (allB n) → a.length = n
  | 0, a, h => match h with
    | Or.inl e => by rw [e]; rfl
    | Or.inr h' => nomatch h'
  | n + 1, a, h =>
    match LibAccMcsp.mem_app a _ _ h with
    | Or.inl h1 => match LibAccMcsp.mem_map_inv _ a _ h1 with
      | ⟨c, hc, e⟩ => by rw [e]; exact congrArg Nat.succ (allB_len n c hc)
    | Or.inr h1 => match LibAccMcsp.mem_map_inv _ a _ h1 with
      | ⟨c, hc, e⟩ => by rw [e]; exact congrArg Nat.succ (allB_len n c hc)

theorem pw_app {α : Type} (R : α → α → Prop) : ∀ l m : List α, PW R l → PW R m →
    (∀ a b, LibAccMcsp.Mem a l → LibAccMcsp.Mem b m → R a b) → PW R (l ++ m)
  | [], _, _, hm, _ => hm
  | a :: l, m, ⟨h1, h2⟩, hm, hx => ⟨fun b hb => (LibAccMcsp.mem_app b l m hb).elim (h1 b) (hx a b (Or.inl rfl)),
      pw_app R l m h2 hm (fun a b ha hb => hx a b (Or.inr ha) hb)⟩

theorem pw_imp {α : Type} (R S : α → α → Prop) : ∀ l : List α,
    (∀ a b, LibAccMcsp.Mem a l → LibAccMcsp.Mem b l → R a b → S a b) → PW R l → PW S l
  | [], _, _ => trivial
  | a :: l, h, ⟨h1, h2⟩ => ⟨fun b hb => h a b (Or.inl rfl) (Or.inr hb) (h1 b hb),
      pw_imp R S l (fun a b ha hb => h a b (Or.inr ha) (Or.inr hb)) h2⟩

theorem pw_allB : ∀ n, PW (fun a b : List Bool => a ≠ b) (allB n)
  | 0 => ⟨(fun _ h => nomatch h), trivial⟩
  | n + 1 => pw_app _ _ _
      (pw_map _ _ _ (fun a b h e => h (List.cons.inj e).2) _ (pw_allB n))
      (pw_map _ _ _ (fun a b h e => h (List.cons.inj e).2) _ (pw_allB n))
      (fun a b ha hb => match LibAccMcsp.mem_map_inv _ a _ ha, LibAccMcsp.mem_map_inv _ b _ hb with
        | ⟨_, _, ea⟩, ⟨_, _, eb⟩ => fun e => by rw [ea, eb] at e; exact Bool.noConfusion (List.cons.inj e).1)

/-- **Each block of ED carries 2^(w·K) subfunctions.** -/
theorem ed_block (K w u i : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u) (hi : i < K + 1)
    (g : AF) (hg : ∀ x, evA x g = edB K (w + u) x) :
    2 ^ (w * K) ≤ 4 * (ndA g + 5) ^ (3 * blA (inBi (w + u) i) g) := by
  have hd : dA (inBi (w + u) i) g = true :=
    dep_of_nonconst _ g (edB K (w + u)) hg _ _ _ (nonconst K w u i hK hu hi [])
  have hp := pw_map (fun a b : List Bool => a ≠ b ∧ a.length = w * K ∧ b.length = w * K)
    (fun z1 z2 => ∃ y, edB K (w + u) (mix (inBi (w + u) i) y z1) ≠ edB K (w + u) (mix (inBi (w + u) i) y z2))
    (zOf w u i) (fun a b h => sub_diff K w u i hw hu hi a b h.2.1 h.2.2 h.1) (allB (w * K))
    (pw_imp _ _ _ (fun a b ha hb h => ⟨h, allB_len _ a ha, allB_len _ b hb⟩) (pw_allB (w * K)))
  have hc := nech_count (inBi (w + u) i) g (edB K (w + u)) hg hd _ hp
  rw [len_map, len_allB] at hc
  exact hc

def sI (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sI f k + f k

theorem sI_add (f g : Nat → Nat) : ∀ k, sI (fun i => f i + g i) k = sI f k + sI g k
  | 0 => rfl
  | k + 1 => by
    show sI (fun i => f i + g i) k + (f k + g k) = sI f k + f k + (sI g k + g k)
    rw [sI_add f g k]
    generalize sI f k = a; generalize sI g k = b; generalize f k = c; generalize g k = d; lib_nat

theorem sI_zero (f : Nat → Nat) (h : ∀ i, f i = 0) : ∀ k, sI f k = 0
  | 0 => rfl
  | k + 1 => by show sI f k + f k = 0; rw [sI_zero f h k, h k]

theorem ind_sum (c : Nat) : ∀ k, sI (fun i => cond (Nat.beq c i) 1 0) k ≤ 1 ∧
    (k ≤ c → sI (fun i => cond (Nat.beq c i) 1 0) k = 0)
  | 0 => ⟨Nat.zero_le _, fun _ => rfl⟩
  | k + 1 => by
    have ih := ind_sum c k
    show sI (fun i => cond (Nat.beq c i) 1 0) k + cond (Nat.beq c k) 1 0 ≤ 1 ∧
      (k + 1 ≤ c → sI (fun i => cond (Nat.beq c i) 1 0) k + cond (Nat.beq c k) 1 0 = 0)
    cases e : Nat.beq c k with
    | true =>
      have ec := Nat.eq_of_beq_eq_true e
      refine ⟨?_, fun h => ?_⟩
      · rw [ih.2 (by rw [ec]; exact Nat.le_refl k)]; exact Nat.le_refl 1
      · rw [ec] at h; exact absurd h (Nat.not_succ_le_self k)
    | false => exact ⟨ih.1, fun h => by rw [ih.2 (Nat.le_of_succ_le h)]; rfl⟩

mutual
theorem lsum (r k : Nat) : ∀ g : AF, sI (fun i => blA (inBi r i) g) k ≤ blA (fun _ => true) g
  | .var p => by
    show sI (fun i => cond (Nat.beq (LibMod.dv r p) i) 1 0) k ≤ 1
    exact (ind_sum (LibMod.dv r p) k).1
  | .neg f => by show sI (fun i => blA (inBi r i) f) k ≤ blA (fun _ => true) f; exact lsum r k f
  | .andG l => by show sI (fun i => blL (inBi r i) l) k ≤ blL (fun _ => true) l; exact lsumL r k l
  | .orG l => by show sI (fun i => blL (inBi r i) l) k ≤ blL (fun _ => true) l; exact lsumL r k l
  | .modG _ l => by show sI (fun i => blL (inBi r i) l) k ≤ blL (fun _ => true) l; exact lsumL r k l
theorem lsumL (r k : Nat) : ∀ l : AFL, sI (fun i => blL (inBi r i) l) k ≤ blL (fun _ => true) l
  | .nil => Nat.le_of_eq (sI_zero _ (fun _ => rfl) k)
  | .cons f l => by
    show sI (fun i => blA (inBi r i) f + blL (inBi r i) l) k ≤ blA (fun _ => true) f + blL (fun _ => true) l
    rw [sI_add]; exact Nat.add_le_add (lsum r k f) (lsumL r k l)
end

theorem pow_add' (b : Nat) : ∀ a c, b ^ (a + c) = b ^ a * b ^ c
  | _, 0 => (Nat.mul_one _).symm
  | a, c + 1 => by
    show b ^ (a + c) * b = b ^ a * (b ^ c * b)
    rw [pow_add' b a c]
    generalize b ^ a = X; generalize b ^ c = Y; lib_nat

theorem prod_step (E B n : Nat) (bs : Nat → Nat) (h : ∀ i, i < n → 2 ^ E ≤ 4 * B ^ (3 * bs i)) :
    ∀ m, m ≤ n → 2 ^ (E * m) ≤ 4 ^ m * B ^ (3 * sI bs m)
  | 0, _ => Nat.le_refl 1
  | m + 1, hm => by
    have ih := prod_step E B n bs h m (Nat.le_of_succ_le hm)
    have hb := h m hm
    have e1 : 2 ^ (E * (m + 1)) = 2 ^ (E * m) * 2 ^ E := pow_add' 2 (E * m) E
    have e2 : 4 ^ m * B ^ (3 * sI bs m) * (4 * B ^ (3 * bs m)) = 4 ^ (m + 1) * B ^ (3 * sI bs (m + 1)) := by
      show _ = 4 ^ m * 4 * B ^ (3 * (sI bs m + bs m))
      rw [show 3 * (sI bs m + bs m) = 3 * sI bs m + 3 * bs m by generalize sI bs m = a; generalize bs m = b; lib_nat,
        pow_add']
      generalize 4 ^ m = X; generalize B ^ (3 * sI bs m) = Y; generalize B ^ (3 * bs m) = Z; lib_nat
    rw [e1, ← e2]
    exact Nat.mul_le_mul ih hb

/-- **Element distinctness needs ~n²/polylog leaves in every ACC0 formula.** -/
theorem ed_lb (K w u : Nat) (hw : 0 < w) (hK : 0 < K) (hu : K + 1 ≤ 2 ^ u) (g : AF)
    (hg : ∀ x, evA x g = edB K (w + u) x) :
    2 ^ (w * K * (K + 1)) ≤ 4 ^ (K + 1) * (ndA g + 5) ^ (3 * blA (fun _ => true) g) := by
  have hp := prod_step (w * K) (ndA g + 5) (K + 1) (fun i => blA (inBi (w + u) i) g)
    (fun i hi => ed_block K w u i hw hK hu hi g hg) (K + 1) (Nat.le_refl _)
  have hs := lsum (w + u) (K + 1) g
  match Nat.le.dest (Nat.mul_le_mul_left 3 hs) with
  | ⟨d, e⟩ =>
    refine Nat.le_trans hp (Nat.mul_le_mul_left _ ?_)
    rw [← e]
    exact pow_mono (ndA g + 4) _ d

end LibAccNechED

#print axioms LibAccNechED.rdF_congr
#print axioms LibAccNechED.len_rdF
#print axioms LibAccNechED.rdF_get
#print axioms LibAccNechED.get_rdF
#print axioms LibAccNechED.ne_get
#print axioms LibAccNechED.lenApp
#print axioms LibAccNechED.appS
#print axioms LibAccNechED.beqL_refl
#print axioms LibAccNechED.and_true_l
#print axioms LibAccNechED.cond_eq
#print axioms LibAccNechED.beqL_eq
#print axioms LibAccNechED.or_true_r
#print axioms LibAccNechED.mem_blks
#print axioms LibAccNechED.dup_true
#print axioms LibAccNechED.memL_false
#print axioms LibAccNechED.dup_false
#print axioms LibAccNechED.ne_lt
#print axioms LibAccNechED.ed_false
#print axioms LibAccNechED.ed_true
#print axioms LibAccNechED.pos_dv
#print axioms LibAccNechED.pos_md
#print axioms LibAccNechED.beq_ne
#print axioms LibAccNechED.blk_mix_in
#print axioms LibAccNechED.blk_mix_out
#print axioms LibAccNechED.blk_asg
#print axioms LibAccNechED.len_seg
#print axioms LibAccNechED.slot_unslot
#print axioms LibAccNechED.unslot_ne
#print axioms LibAccNechED.unslot_lt
#print axioms LibAccNechED.len_V
#print axioms LibAccNechED.V_id
#print axioms LibAccNechED.V_seg
#print axioms LibAccNechED.blk_case
#print axioms LibAccNechED.lt_of_mul_lt
#print axioms LibAccNechED.lt_irr_of
#print axioms LibAccNechED.sub_diff
#print axioms LibAccNechED.nonconst
#print axioms LibAccNechED.len_allB
#print axioms LibAccNechED.allB_len
#print axioms LibAccNechED.pw_app
#print axioms LibAccNechED.pw_imp
#print axioms LibAccNechED.pw_allB
#print axioms LibAccNechED.ed_block
#print axioms LibAccNechED.sI_add
#print axioms LibAccNechED.sI_zero
#print axioms LibAccNechED.ind_sum
#print axioms LibAccNechED.lsum
#print axioms LibAccNechED.lsumL
#print axioms LibAccNechED.pow_add'
#print axioms LibAccNechED.prod_step
#print axioms LibAccNechED.ed_lb
