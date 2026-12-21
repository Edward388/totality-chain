/-
  T330 piece 2223. found/Pnp2223 -- the proof table of the machine tableau carries the assignment on
  every variable of the tableau CNF (gap reduction, window 5 side).

  Box T W k v: time v.1 <= T, cell v.2.1 <= W, bit v.2.2 < k. Every variable of the tableau CNF
  full delta k W T ps (Pnp11: windows, bounds, acceptance, pins) is in the box when 0 < k and the pins
  name cells <= W and bits < k (full_box; windows through Pnp237.windows_succ and the bit range of
  readV, scl_box). The table tabT s k W T lays out s time by time, cell by cell, bit by bit; with the
  position eT k W v = (v.1 (W + 1) + v.2.1) k + v.2.2 its bit at a box variable is s v (tabT_at, by
  Pnp2222.nth_forR twice). So the table carries s on the whole CNF (full_on), as Pnp2220.cnf_yesOn
  needs.
    * Box, ad1, readV_box, scl_box, AllL, allC_mem, allV_mem, mem_pinCl, full_box, len_tabFrom, tabT, eT,
      ar_e, tabT_at, onC_gen, onF_gen, full_on.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2222
import found.Pnp307
import found.Pnp11
import lib.Semi

namespace Found.Pnp2223

set_option autoImplicit false

open Found.Pnp9 (V forR readV leftIdx nbV windows bounds tab)
open Found.Pnp11 (accCl pinCl full)
open Found.Pnp237 (Mem mem_app mem_forR windows_succ scl wc_mem readV_loc)
open Found.Pnp2217 (nthB)
open Found.Pnp2220 (OnC OnF)
open Found.Pnp2221 (tabFrom AllC AllV nth_tab)
open Found.Pnp2222 (nth_forR len_forR pos_lt)

/-- Time at most T, cell at most W, bit below k. -/
def Box (T W k : Nat) (v : V) : Prop := v.1 <= T /\ v.2.1 <= W /\ v.2.2 < k

theorem ad1 (b k : Nat) : b + 1 + k = b + (k + 1) := by lib_nat

theorem readV_box (t c : Nat) (v : V) : forall k b, Mem v (readV t c b k) -> v.2.2 < b + k
  | 0, _, h => False.elim h
  | k + 1, b, h => Or.elim h
      (fun e => by rw [e]; exact Nat.lt_add_of_pos_right (Nat.zero_lt_succ k))
      (fun h' => by have r := readV_box t c v k (b + 1) h'; rw [ad1] at r; exact r)

theorem nb_box (T W k t j : Nat) (ht : t < T) (hj : j < W) (v : V) (h : Mem v (nbV k W t j)) : Box T W k v := by
  have hb : forall c, Mem v (readV t c 0 k) -> v.1 = t /\ v.2.1 = c /\ v.2.2 < k := fun c hc =>
    And.intro (readV_loc t c v k 0 hc).1 (And.intro (readV_loc t c v k 0 hc).2
      (by have r := readV_box t c v k 0 hc; rw [Nat.zero_add] at r; exact r))
  cases mem_app v _ _ h with
  | inl a =>
    have r := hb _ a
    exact And.intro (by rw [r.1]; exact Nat.le_of_lt ht)
      (And.intro (by rw [r.2.1]; exact Found.Pnp307.leftIdx_le W j hj) r.2.2)
  | inr a =>
    cases mem_app v _ _ a with
    | inl a2 =>
      have r := hb _ a2
      exact And.intro (by rw [r.1]; exact Nat.le_of_lt ht) (And.intro (by rw [r.2.1]; exact Nat.le_of_lt hj) r.2.2)
    | inr a3 =>
      have r := hb _ a3
      exact And.intro (by rw [r.1]; exact Nat.le_of_lt ht) (And.intro (by rw [r.2.1]; exact Nat.succ_le_of_lt hj) r.2.2)

theorem scl_box (delta : List Bool -> Nat -> Bool) (T W k t j b : Nat) (p : List Bool)
    (ht : t < T) (hj : j < W) (hb : b < k) (l : Bool × V) (h : Mem l (scl delta k W t j b p)) : Box T W k l.2 :=
  match wc_mem l _ (nbV k W t j) p h with
  | Or.inl a => nb_box T W k t j ht hj l.2 a
  | Or.inr (Or.inl e) => by
      rw [e]
      exact And.intro (Nat.succ_le_of_lt ht) (And.intro (Nat.le_of_lt hj) hb)
  | Or.inr (Or.inr f) => False.elim f

theorem allC_mem {α : Type} (P : α -> Prop) : forall c : List (Bool × α), (forall l, Mem l c -> P l.2) -> AllC P c
  | [], _ => True.intro
  | l :: c, h => And.intro (h l (Or.inl rfl)) (allC_mem P c (fun l' hl => h l' (Or.inr hl)))

theorem allV_mem {α : Type} (P : α -> Prop) :
    forall F : List (List (Bool × α)), (forall c, Mem c F -> forall l, Mem l c -> P l.2) -> AllV P F
  | [], _ => True.intro
  | c :: F, h => And.intro (allC_mem P c (h c (Or.inl rfl))) (allV_mem P F (fun c' hc => h c' (Or.inr hc)))

theorem mem_pinCl (c : List (Bool × V)) : forall ps : List (Nat × (Nat × Bool)), Mem c (pinCl ps) ->
    Exists fun q : Nat × (Nat × Bool) => Mem q ps /\ c = [(q.2.2, (0, (q.1, q.2.1)))]
  | [], h => False.elim h
  | (j, (b, v)) :: ps, h => Or.elim h
      (fun e => Exists.intro (j, (b, v)) (And.intro (Or.inl rfl) e))
      (fun h' => match mem_pinCl c ps h' with
        | Exists.intro q hq => Exists.intro q (And.intro (Or.inr hq.1) hq.2))

theorem full_box (delta : List Bool -> Nat -> Bool) (k W T : Nat) (ps : List (Nat × (Nat × Bool)))
    (hk : 0 < k) (hps : forall q, Mem q ps -> q.1 <= W /\ q.2.1 < k) :
    AllV (Box T W k) (full delta k W T ps) := by
  apply allV_mem
  intro c hc l hl
  cases mem_app c _ _ hc with
  | inl htab =>
    cases mem_app c _ _ htab with
    | inl hw =>
      have ⟨t, j, b, p, ht, hj, hb, _, hcs⟩ := windows_succ delta k W T c hw
      rw [hcs] at hl
      exact scl_box delta T W k t j b p ht hj hb l hl
    | inr hbd =>
      have ⟨t, ht, h1⟩ := mem_forR c _ (T + 1) hbd
      have ⟨b, hb, h2⟩ := mem_forR c _ k h1
      have hcs : c = [(false, (t, (W, b)))] := match h2 with
        | Or.inl e => e
        | Or.inr f => False.elim f
      rw [hcs] at hl
      cases hl with
      | inl e => rw [e]; exact And.intro (Nat.le_of_lt_succ ht) (And.intro (Nat.le_refl W) hb)
      | inr f => exact False.elim f
  | inr hrest =>
    cases hrest with
    | inl ea =>
      rw [ea] at hl
      cases hl with
      | inl e => rw [e]; exact And.intro (Nat.le_refl T) (And.intro (Nat.zero_le W) hk)
      | inr f => exact False.elim f
    | inr hp =>
      have ⟨q, hq, hcs⟩ := mem_pinCl c ps hp
      rw [hcs] at hl
      cases hl with
      | inl e => rw [e]; exact And.intro (Nat.zero_le T) (hps q hq)
      | inr f => exact False.elim f

theorem len_tabFrom (g : Nat -> Bool) : forall n a, (tabFrom g a n).length = n
  | 0, _ => rfl
  | n + 1, a => congrArg Nat.succ (len_tabFrom g n (a + 1))

/-- The proof table: s laid out time by time, cell by cell, bit by bit. -/
def tabT (s : V -> Bool) (k W T : Nat) : List Bool :=
  forR (T + 1) (fun t => forR (W + 1) (fun j => tabFrom (fun b => s (t, (j, b))) 0 k))

/-- The position of a variable in the proof table. -/
def eT (k W : Nat) (v : V) : Nat := (v.1 * (W + 1) + v.2.1) * k + v.2.2

theorem ar_e (t W1 j k b : Nat) : (t * W1 + j) * k + b = t * (W1 * k) + (j * k + b) := by lib_nat

theorem tabT_at (s : V -> Bool) (k W T : Nat) : forall v : V, Box T W k v -> nthB (tabT s k W T) (eT k W v) = s v
  | (t, (j, b)), hv => by
    have hG : forall i, (forR (W + 1) (fun j => tabFrom (fun b => s (i, (j, b))) 0 k)).length = (W + 1) * k :=
      fun i => len_forR _ k (fun j => len_tabFrom _ k 0) (W + 1)
    show nthB (tabT s k W T) ((t * (W + 1) + j) * k + b) = s (t, (j, b))
    rw [ar_e]
    unfold tabT
    rw [nth_forR _ ((W + 1) * k) hG (j * k + b) (pos_lt j (W + 1) k b (Nat.lt_succ_of_le hv.2.1) hv.2.2)
      (T + 1) t (Nat.lt_succ_of_le hv.1)]
    show nthB (forR (W + 1) (fun j => tabFrom (fun b => s (t, (j, b))) 0 k)) (j * k + b) = s (t, (j, b))
    rw [nth_forR _ k (fun j => len_tabFrom _ k 0) b hv.2.2 (W + 1) j (Nat.lt_succ_of_le hv.2.1)]
    show nthB (tabFrom (fun b => s (t, (j, b))) 0 k) b = s (t, (j, b))
    rw [nth_tab _ k 0 b hv.2.2, Nat.zero_add]

theorem onC_gen {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) (P : α -> Prop)
    (hP : forall v, P v -> nthB pi (e v) = s v) : forall c : List (Bool × α), AllC P c -> OnC e s pi c
  | [], _ => True.intro
  | l :: c, h => And.intro (hP l.2 h.1) (onC_gen e s pi P hP c h.2)

theorem onF_gen {α : Type} (e : α -> Nat) (s : α -> Bool) (pi : List Bool) (P : α -> Prop)
    (hP : forall v, P v -> nthB pi (e v) = s v) : forall F : List (List (Bool × α)), AllV P F -> OnF e s pi F
  | [], _ => True.intro
  | c :: F, h => And.intro (onC_gen e s pi P hP c h.1) (onF_gen e s pi P hP F h.2)

/-- The proof table carries s on the whole tableau CNF. -/
theorem full_on (s : V -> Bool) (delta : List Bool -> Nat -> Bool) (k W T : Nat) (ps : List (Nat × (Nat × Bool)))
    (hk : 0 < k) (hps : forall q, Mem q ps -> q.1 <= W /\ q.2.1 < k) :
    OnF (eT k W) s (tabT s k W T) (full delta k W T ps) :=
  onF_gen (eT k W) s (tabT s k W T) (Box T W k) (tabT_at s k W T) _ (full_box delta k W T ps hk hps)

end Found.Pnp2223

#print axioms Found.Pnp2223.Box
#print axioms Found.Pnp2223.ad1
#print axioms Found.Pnp2223.readV_box
#print axioms Found.Pnp2223.nb_box
#print axioms Found.Pnp2223.scl_box
#print axioms Found.Pnp2223.allC_mem
#print axioms Found.Pnp2223.allV_mem
#print axioms Found.Pnp2223.mem_pinCl
#print axioms Found.Pnp2223.full_box
#print axioms Found.Pnp2223.len_tabFrom
#print axioms Found.Pnp2223.tabT
#print axioms Found.Pnp2223.eT
#print axioms Found.Pnp2223.ar_e
#print axioms Found.Pnp2223.tabT_at
#print axioms Found.Pnp2223.onC_gen
#print axioms Found.Pnp2223.onF_gen
#print axioms Found.Pnp2223.full_on
