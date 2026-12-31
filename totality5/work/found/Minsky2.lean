/-
  Line register machines → two-counter machines (Minsky), part 2.
  found/Minsky2 — gadgets for the two-counter machines of found/RegToMu
  (inc0/inc1/dec0/dec1 with jumps), with counter 1 = 0 between gadgets:
  * code placed at an address (At), reachability (Reach) and its transitivity;
  * straight chains of increments, upward and downward;
  * multiplication of counter 0 by m (mulC);
  * the divide/test gadget dtC: counter 0 is consumed in chunks of m,
    counting the chunks in counter 1; if it was a multiple m·q the machine
    jumps to Y with f·q in counter 0 (f = 1 divides, f = m restores), and if
    it was not a multiple it jumps to N with counter 0 restored.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Minsky1
import found.RegToMu

namespace Found

namespace Mk

open RM

/-! ## placed code and reachability -/

def At (prog : List Ins) : Nat → List Ins → Prop
  | _, [] => True
  | a, i :: l => fetch prog a = i ∧ At prog (a + 1) l

def len : List Ins → Nat
  | [] => 0
  | _ :: l => len l + 1

theorem len_app : (l1 l2 : List Ins) → len (l1 ++ l2) = len l1 + len l2
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show len (l1 ++ l2) + 1 = len l1 + 1 + len l2
    rw [len_app l1 l2]
    lib_nat

theorem at_app (prog : List Ins) : (a : Nat) → (l1 l2 : List Ins) → At prog a (l1 ++ l2) →
    At prog a l1 ∧ At prog (a + len l1) l2
  | _, [], _, h => ⟨trivial, h⟩
  | a, i :: l1, l2, h => match at_app prog (a + 1) l1 l2 h.2 with
    | ⟨h1, h2⟩ => ⟨⟨h.1, h1⟩, by
        rw [show a + len (i :: l1) = a + 1 + len l1 by show a + (len l1 + 1) = _; lib_nat]
        exact h2⟩

def Reach (prog : List Ins) (c c' : Cf) : Prop := ∃ t, run prog c t = c'

theorem run_add (prog : List Ins) (c : Cf) (t1 : Nat) : (t2 : Nat) → run prog c (t1 + t2) = run prog (run prog c t1) t2
  | 0 => rfl
  | t2 + 1 => by
    show step prog (run prog c (t1 + t2)) = step prog (run prog (run prog c t1) t2)
    rw [run_add prog c t1 t2]

theorem rrefl (prog : List Ins) (c : Cf) : Reach prog c c := ⟨0, rfl⟩

theorem rtrans {prog : List Ins} {a b c : Cf} (h1 : Reach prog a b) (h2 : Reach prog b c) : Reach prog a c :=
  match h1, h2 with
  | ⟨t1, e1⟩, ⟨t2, e2⟩ => ⟨t1 + t2, by rw [run_add, e1, e2]⟩

theorem rstep {prog : List Ins} {c : Cf} {i : Ins} (h : fetch prog c.pc = i) : Reach prog c (exec i c) :=
  ⟨1, by show exec (fetch prog c.pc) c = _; rw [h]⟩

theorem s_inc0 {prog : List Ins} {p g x y : Nat} (h : fetch prog p = .inc0 g) :
    Reach prog ⟨p, x, y⟩ ⟨g, x + 1, y⟩ := rstep (c := ⟨p, x, y⟩) h
theorem s_inc1 {prog : List Ins} {p g x y : Nat} (h : fetch prog p = .inc1 g) :
    Reach prog ⟨p, x, y⟩ ⟨g, x, y + 1⟩ := rstep (c := ⟨p, x, y⟩) h
theorem s_dec0z {prog : List Ins} {p a b y : Nat} (h : fetch prog p = .dec0 a b) :
    Reach prog ⟨p, 0, y⟩ ⟨a, 0, y⟩ := rstep (c := ⟨p, 0, y⟩) h
theorem s_dec0s {prog : List Ins} {p a b k y : Nat} (h : fetch prog p = .dec0 a b) :
    Reach prog ⟨p, k + 1, y⟩ ⟨b, k, y⟩ := rstep (c := ⟨p, k + 1, y⟩) h
theorem s_dec1z {prog : List Ins} {p a b x : Nat} (h : fetch prog p = .dec1 a b) :
    Reach prog ⟨p, x, 0⟩ ⟨a, x, 0⟩ := rstep (c := ⟨p, x, 0⟩) h
theorem s_dec1s {prog : List Ins} {p a b x k : Nat} (h : fetch prog p = .dec1 a b) :
    Reach prog ⟨p, x, k + 1⟩ ⟨b, x, k⟩ := rstep (c := ⟨p, x, k + 1⟩) h

theorem reach_cast {prog : List Ins} {c : Cf} {p x x' y y' : Nat} (h : Reach prog c ⟨p, x, y⟩)
    (ex : x = x') (ey : y = y') : Reach prog c ⟨p, x', y'⟩ := by
  rw [← ex, ← ey]; exact h

/-! ## chains -/

def ups0 (tgt : Nat) : Nat → Nat → List Ins
  | _, 0 => [.inc0 tgt]
  | b, n + 1 => .inc0 (b + 1) :: ups0 tgt (b + 1) n

def ups1 (tgt : Nat) : Nat → Nat → List Ins
  | _, 0 => [.inc1 tgt]
  | b, n + 1 => .inc1 (b + 1) :: ups1 tgt (b + 1) n

theorem len_ups1 (tgt : Nat) : (b n : Nat) → len (ups1 tgt b n) = n + 1
  | _, 0 => rfl
  | b, n + 1 => by show len (ups1 tgt (b + 1) n) + 1 = _; rw [len_ups1 tgt (b + 1) n]

theorem ups0_run (prog : List Ins) (tgt : Nat) : (n b x y : Nat) → At prog b (ups0 tgt b n) →
    Reach prog ⟨b, x, y⟩ ⟨tgt, x + (n + 1), y⟩
  | 0, _, _, _, h => s_inc0 h.1
  | n + 1, b, x, y, h => rtrans (s_inc0 h.1)
      (reach_cast (ups0_run prog tgt n (b + 1) (x + 1) y h.2) (by lib_nat) rfl)

theorem ups1_run (prog : List Ins) (tgt : Nat) : (n b x y : Nat) → At prog b (ups1 tgt b n) →
    Reach prog ⟨b, x, y⟩ ⟨tgt, x, y + (n + 1)⟩
  | 0, _, _, _, h => s_inc1 h.1
  | n + 1, b, x, y, h => rtrans (s_inc1 h.1)
      (reach_cast (ups1_run prog tgt n (b + 1) x (y + 1) h.2) rfl (by lib_nat))

def dt (b tgt : Nat) : Nat → Nat
  | 0 => tgt
  | i + 1 => b + i

def dn0 (b tgt : Nat) : Nat → List Ins
  | 0 => []
  | n + 1 => dn0 b tgt n ++ [.inc0 (dt b tgt n)]

theorem len_dn0 (b tgt : Nat) : (n : Nat) → len (dn0 b tgt n) = n
  | 0 => rfl
  | n + 1 => by show len (dn0 b tgt n ++ _) = _; rw [len_app, len_dn0 b tgt n]; rfl

theorem dn0_fetch (prog : List Ins) (b tgt : Nat) : (n : Nat) → At prog b (dn0 b tgt n) →
    ∀ i, i < n → fetch prog (b + i) = .inc0 (dt b tgt i)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => match at_app prog b _ _ h with
    | ⟨h1, h2⟩ => (le_cases (Nat.le_of_lt_succ hi)).elim
        (fun e => by
          subst e
          rw [len_dn0] at h2
          exact h2.1)
        (fun hl => dn0_fetch prog b tgt n h1 i hl)

theorem dn0_run (prog : List Ins) (b tgt n : Nat) (h : At prog b (dn0 b tgt n)) :
    (i x y : Nat) → i < n → Reach prog ⟨b + i, x, y⟩ ⟨tgt, x + (i + 1), y⟩
  | 0, _, _, hi => s_inc0 (dn0_fetch prog b tgt n h 0 hi)
  | i + 1, x, y, hi => rtrans (s_inc0 (dn0_fetch prog b tgt n h (i + 1) hi))
      (reach_cast (dn0_run prog b tgt n h i (x + 1) y (Nat.lt_trans (Nat.lt_succ_self i) hi)) (by lib_nat) rfl)

/-! ## the chunk loop -/

def zt (Y b : Nat) : Nat → Nat
  | 0 => Y
  | j + 1 => b + j

def chk (a Y b : Nat) : Nat → List Ins
  | 0 => []
  | j + 1 => chk a Y b j ++ [.dec0 (zt Y b j) (a + j + 1)]

theorem len_chk (a Y b : Nat) : (m : Nat) → len (chk a Y b m) = m
  | 0 => rfl
  | m + 1 => by show len (chk a Y b m ++ _) = _; rw [len_app, len_chk a Y b m]; rfl

theorem chk_fetch (prog : List Ins) (a Y b : Nat) : (m : Nat) → At prog a (chk a Y b m) →
    ∀ j, j < m → fetch prog (a + j) = .dec0 (zt Y b j) (a + j + 1)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | m + 1, h, j, hj => match at_app prog a _ _ h with
    | ⟨h1, h2⟩ => (le_cases (Nat.le_of_lt_succ hj)).elim
        (fun e => by
          subst e
          rw [len_chk] at h2
          exact h2.1)
        (fun hl => chk_fetch prog a Y b m h1 j hl)

def chunk (a Y b m : Nat) : List Ins := chk a Y b m ++ [.inc1 a]

theorem lt_of_add_lt {j k m : Nat} (h : j + k < m) : j < m := Nat.lt_of_le_of_lt (Nat.le_add_right j k) h

theorem chunk_run (prog : List Ins) (a Y b m : Nat) (h : At prog a (chunk a Y b m)) :
    ∀ q j y, j < m → Reach prog ⟨a, m * q + j, y⟩ ⟨zt Y b j, 0, y + q⟩ := by
  have hc := at_app prog a _ _ h
  have F := chk_fetch prog a Y b m hc.1
  have F2 : fetch prog (a + m) = .inc1 a := by
    have := hc.2
    rw [len_chk] at this
    exact this.1
  have part : ∀ x j y, j + x < m → Reach prog ⟨a + j, x, y⟩ ⟨zt Y b (j + x), 0, y⟩ := by
    intro x
    induction x with
    | zero => intro j y hj; exact s_dec0z (F j hj)
    | succ x ih =>
      intro j y hj
      refine rtrans (s_dec0s (F j (lt_of_add_lt hj))) ?_
      have := ih (j + 1) y (by rw [Nat.add_assoc, Nat.add_comm 1 x]; exact hj)
      rw [show j + 1 + x = j + (x + 1) by lib_nat] at this
      exact this
  have full : ∀ k j x y, j + k = m → Reach prog ⟨a + j, k + x, y⟩ ⟨a, x, y + 1⟩ := by
    intro k
    induction k with
    | zero =>
      intro j x y e
      have e' : j = m := e
      subst e'
      rw [Nat.zero_add]
      exact s_inc1 F2
    | succ k ih =>
      intro j x y e
      rw [show k + 1 + x = (k + x) + 1 by lib_nat]
      refine rtrans (s_dec0s (F j (by rw [← e]; exact Nat.lt_add_of_pos_right (Nat.succ_pos k)))) ?_
      exact ih (j + 1) x y (by rw [← e]; lib_nat)
  intro q
  induction q with
  | zero =>
    intro j y hj
    rw [Nat.mul_zero, Nat.zero_add]
    have := part j 0 y (by rw [Nat.zero_add]; exact hj)
    rw [Nat.zero_add, Nat.add_zero] at this
    exact this
  | succ q ih =>
    intro j y hj
    rw [show m * (q + 1) + j = m + (m * q + j) by lib_nat]
    have h1 := full m 0 (m * q + j) y (Nat.zero_add m)
    rw [Nat.add_zero] at h1
    exact rtrans h1 (reach_cast (ih j (y + 1) hj) rfl (by lib_nat))

/-! ## multiplying back -/

def mbC (L E f' : Nat) : List Ins := .dec1 E (L + 1) :: ups0 L (L + 1) f'

theorem len_mbC (L E : Nat) : (f' : Nat) → len (mbC L E f') = f' + 2
  | 0 => rfl
  | f' + 1 => by
    show len (ups0 L (L + 1 + 1) f') + 1 + 1 = _
    have : ∀ b n, len (ups0 L b n) = n + 1 := by
      intro b n
      induction n generalizing b with
      | zero => rfl
      | succ n ih => show len (ups0 L (b + 1) n) + 1 = _; rw [ih]
    rw [this]

/-- counter 0 += f · counter 1, then jump to E -/
theorem mb_run (prog : List Ins) (L E f' : Nat) (h : At prog L (mbC L E f')) :
    (y x : Nat) → Reach prog ⟨L, x, y⟩ ⟨E, x + (f' + 1) * y, 0⟩
  | 0, _ => s_dec1z h.1
  | y + 1, x => rtrans (s_dec1s h.1) (rtrans (ups0_run prog L f' (L + 1) x y h.2)
      (reach_cast (mb_run prog L E f' h y (x + (f' + 1))) (by lib_nat) rfl))

/-! ## multiplication -/

def mulC (a m' : Nat) : List Ins := .dec0 (a + m' + 2) (a + 1) :: (ups1 a (a + 1) m' ++ mbC (a + m' + 2) (a + m' + 4) 0)

theorem mul_spec (prog : List Ins) (a m' : Nat) (h : At prog a (mulC a m')) (x : Nat) :
    Reach prog ⟨a, x, 0⟩ ⟨a + m' + 4, (m' + 1) * x, 0⟩ := by
  have hc := at_app prog (a + 1) _ _ h.2
  have hm := hc.2
  rw [len_ups1, show a + 1 + (m' + 1) = a + m' + 2 by lib_nat] at hm
  have loop : ∀ x y, Reach prog ⟨a, x, y⟩ ⟨a + m' + 2, 0, y + (m' + 1) * x⟩ := by
    intro x
    induction x with
    | zero => intro y; exact s_dec0z h.1
    | succ x ih =>
      intro y
      exact rtrans (s_dec0s h.1) (rtrans (ups1_run prog a m' (a + 1) x y hc.1)
        (reach_cast (ih (y + (m' + 1))) rfl (by lib_nat)))
  exact rtrans (loop x 0) (reach_cast (mb_run prog _ _ 0 hm _ 0) (by lib_nat) rfl)

/-! ## the divide / test gadget -/

/-- chunk at a, chain at a+n+2, multiply-back-to-N at a+2n+2, yes-path at a+3n+4 -/
def dtC (a n f' Y N : Nat) : List Ins :=
  chunk a (a + (n + 2) + n + (n + 2)) (a + (n + 2)) (n + 1) ++
    (dn0 (a + (n + 2)) (a + (n + 2) + n) n ++
      (mbC (a + (n + 2) + n) N n ++ mbC (a + (n + 2) + n + (n + 2)) Y f'))

def dtLen (n f' : Nat) : Nat := (n + 2) + (n + ((n + 2) + (f' + 2)))

theorem len_dtC (a n f' Y N : Nat) : len (dtC a n f' Y N) = dtLen n f' := by
  unfold dtC dtLen chunk
  rw [len_app, len_app, len_app, len_app, len_chk, len_dn0, len_mbC, len_mbC]
  rfl

theorem dt_parts (prog : List Ins) (a n f' Y N : Nat) (h : At prog a (dtC a n f' Y N)) :
    At prog a (chunk a (a + (n + 2) + n + (n + 2)) (a + (n + 2)) (n + 1)) ∧
    At prog (a + (n + 2)) (dn0 (a + (n + 2)) (a + (n + 2) + n) n) ∧
    At prog (a + (n + 2) + n) (mbC (a + (n + 2) + n) N n) ∧
    At prog (a + (n + 2) + n + (n + 2)) (mbC (a + (n + 2) + n + (n + 2)) Y f') := by
  have h1 := at_app prog a _ _ h
  have l1 : len (chunk a (a + (n + 2) + n + (n + 2)) (a + (n + 2)) (n + 1)) = n + 2 := by
    unfold chunk; rw [len_app, len_chk]; rfl
  have h2 := h1.2
  rw [l1] at h2
  have h3 := at_app prog _ _ _ h2
  have h4 := h3.2
  rw [len_dn0] at h4
  have h5 := at_app prog _ _ _ h4
  have h6 := h5.2
  rw [len_mbC] at h6
  exact ⟨h1.1, h3.1, h5.1, h6⟩

/-- a multiple of m = n+1: jump to Y with f·q -/
theorem dt_yes (prog : List Ins) (a n f' Y N : Nat) (h : At prog a (dtC a n f' Y N)) (q : Nat) :
    Reach prog ⟨a, (n + 1) * q, 0⟩ ⟨Y, (f' + 1) * q, 0⟩ :=
  match dt_parts prog a n f' Y N h with
  | ⟨hc, _, _, hy⟩ =>
    rtrans (chunk_run prog a _ _ (n + 1) hc q 0 0 (Nat.succ_pos n))
      (reach_cast (mb_run prog _ Y f' hy (0 + q) 0) (by lib_nat) rfl)

/-- not a multiple: jump to N with counter 0 restored -/
theorem dt_no (prog : List Ins) (a n f' Y N : Nat) (h : At prog a (dtC a n f' Y N)) (x : Nat)
    (hn : ¬ (n + 1) ∣ x) : Reach prog ⟨a, x, 0⟩ ⟨N, x, 0⟩ :=
  match dt_parts prog a n f' Y N h, div_ex n x with
  | ⟨hc, hd, hm, _⟩, ⟨q, j, hx, hj⟩ => by
    cases j with
    | zero => exact absurd ⟨q, hx⟩ hn
    | succ j' =>
      rw [hx]
      refine rtrans (chunk_run prog a _ _ (n + 1) hc q (j' + 1) 0 hj) ?_
      refine rtrans (dn0_run prog _ _ n hd j' 0 (0 + q) (Nat.lt_of_succ_lt_succ hj)) ?_
      exact reach_cast (mb_run prog _ N n hm (0 + q) (0 + (j' + 1))) (by lib_nat) rfl

end Mk

end Found

#print axioms Found.Mk.at_app
#print axioms Found.Mk.rtrans
#print axioms Found.Mk.ups0_run
#print axioms Found.Mk.ups1_run
#print axioms Found.Mk.dn0_run
#print axioms Found.Mk.chunk_run
#print axioms Found.Mk.mb_run
#print axioms Found.Mk.mul_spec
#print axioms Found.Mk.len_dtC
#print axioms Found.Mk.dt_yes
#print axioms Found.Mk.dt_no
#print axioms Found.Mk.len_app
#print axioms Found.Mk.run_add
#print axioms Found.Mk.rrefl
#print axioms Found.Mk.rstep
#print axioms Found.Mk.s_inc0
#print axioms Found.Mk.s_inc1
#print axioms Found.Mk.s_dec0z
#print axioms Found.Mk.s_dec0s
#print axioms Found.Mk.s_dec1z
#print axioms Found.Mk.s_dec1s
#print axioms Found.Mk.reach_cast
#print axioms Found.Mk.len_ups1
#print axioms Found.Mk.len_dn0
#print axioms Found.Mk.dn0_fetch
#print axioms Found.Mk.len_chk
#print axioms Found.Mk.chk_fetch
#print axioms Found.Mk.lt_of_add_lt
#print axioms Found.Mk.len_mbC
#print axioms Found.Mk.dt_parts
