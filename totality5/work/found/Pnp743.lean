/-
  T330 piece 743. found/Pnp743 -- a cell at the start of a block read off the guessed skeleton and
  the predecessor values (route (a)-2, step (iv): the input side of the local rule).

  A node value is the pc after the block and, for each register r < k, the list of cells nodeV
  (Pnp732); valT is the true value. rdC reads cell i of register r at the start of block w from a
  skeleton H and the values of the predecessors prH H w (Pnp741): it takes the window segment x
  (0 or 1) of i, the last toucher of that segment read off H, and entry i - lowS of that
  toucher's list, or the initial cell if there is none. On the true skeleton and the true values,
  every window cell (beta <= i < beta + b, below the height) is read correctly (rdC_ok).
    * Val, nthLL, gLL, valT, v0, rdC; gLL_len, nthLL_app_l, nthLL_app_r, nthLL_gLL, prH_len,
      seg_x, rdC_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp741
import found.Pnp735
import found.Pnp56

namespace Found.Pnp743

open Found.Pnp20 (Ins Cfg)
open Found.Pnp671 (top)
open Found.Pnp672 (cellB)
open Found.Pnp692 (lastB)
open Found.Pnp701 (St)
open Found.Pnp702 (touchS)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp713 (win_seg segI_eq)
open Found.Pnp714 (beta)
open Found.Pnp690 (look)
open Found.Pnp731 (nthC)
open Found.Pnp732 (lowS nodeV add_sub_l)
open Found.Pnp735 (rd_seg rd_seg0)
open Found.Pnp740 (nthP skL skT nthP_skL touchH lastH_true)
open Found.Pnp741 (dflt segT prR prH nthN nthA prR_len nth_prH nth_look bnd)

abbrev Val := Prod Nat (List (List (Option Bool)))

def nthLL : List (List (Option Bool)) -> Nat -> List (Option Bool)
  | [], _ => []
  | x :: _, 0 => x
  | _ :: l, i + 1 => nthLL l i

def gLL (f : Nat -> List (Option Bool)) : Nat -> List (List (Option Bool))
  | 0 => []
  | k + 1 => gLL f k ++ [f k]

theorem gLL_len (f : Nat -> List (Option Bool)) : forall k, (gLL f k).length = k
  | 0 => rfl
  | k + 1 => by
    show (gLL f k ++ [f k]).length = k + 1
    rw [Found.Pnp668.len_app, gLL_len f k]
    rfl

theorem nthLL_app_l : forall (A B : List (List (Option Bool))) (i : Nat), i < A.length -> nthLL (A ++ B) i = nthLL A i
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, _, 0, _ => rfl
  | _ :: A, B, i + 1, h => nthLL_app_l A B i (Nat.lt_of_succ_lt_succ h)

theorem nthLL_app_r : forall (A : List (List (Option Bool))) (x : List (Option Bool)), nthLL (A ++ [x]) A.length = x
  | [], _ => rfl
  | _ :: A, x => nthLL_app_r A x

theorem nthLL_gLL (f : Nat -> List (Option Bool)) : forall k r, r < k -> nthLL (gLL f k) r = f r
  | 0, r, h => absurd h (Nat.not_lt_zero r)
  | k + 1, r, h => by
    show nthLL (gLL f k ++ [f k]) r = f r
    cases Nat.lt_or_ge r k with
    | inl hl => rw [nthLL_app_l _ _ r (by rw [gLL_len]; exact hl)]; exact nthLL_gLL f k r hl
    | inr hg =>
      have e : r = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      have q := nthLL_app_r (gLL f k) (f k)
      rw [gLL_len] at q
      rw [e, q]

/-- The true value of block w. -/
def valT (p : List Ins) (b : Nat) (c : Cfg) (k w : Nat) : Val :=
  ((St p b c (w + 1)).pc, gLL (fun r => nodeV p b c r w) k)

def v0 : Val := (0, [])

/-- Cell i of register r at the start of block w, read off a skeleton and predecessor values. -/
def rdC (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r i : Nat) : Option Bool :=
  match lastB (touchH b H r (segI b (nthP (H w) r).1 +
      (match Nat.beq (segI b i) (segI b (nthP (H w) r).1) with | true => 0 | false => 1))) w with
  | none => cellB (c.regs r) i
  | some w' => nthC (nthLL (nthA v0 vals (r + r +
      (match Nat.beq (segI b i) (segI b (nthP (H w) r).1) with | true => 0 | false => 1) + 1)).2 r)
      (i - segI b (nthP (H w') r).1 * b)

theorem prH_len (b k : Nat) (H : Nat -> List (Prod Nat Nat)) (j : Nat) : (prH b k H (j + 1)).length = k + k + 1 :=
  congrArg Nat.succ (prR_len b H (j + 1) j k)

/-- The segment choice of a window cell. -/
theorem seg_x (b : Nat) (hb : 1 <= b) (be i : Nat) (h1 : be <= i) (h2 : i < be + b) :
    Exists fun x => x < 2 /\ segI b i = segI b be + x /\
      (match Nat.beq (segI b i) (segI b be) with | true => 0 | false => 1) = x := by
  cases win_seg b hb be i h1 h2 with
  | inl e =>
    refine ⟨0, Nat.succ_pos 1, e, ?_⟩
    rw [e, Found.Pnp10.beq_refl]
  | inr e =>
    refine ⟨1, Nat.lt_succ_self 1, e, ?_⟩
    rw [e, Found.Pnp56.beq_gt _ _ (Nat.lt_succ_self _)]

/-- On the true skeleton and values, rdC reads the window cells correctly. -/
theorem rdC_ok (p : List Ins) (b : Nat) (hb : 1 <= b) (c : Cfg) (k j r i : Nat) (hr : r < k)
    (h1 : beta p b c r (j + 1) <= i) (h2 : i < beta p b c r (j + 1) + b)
    (hlen : i < ((St p b c (j + 1)).regs r).length) :
    rdC c b (skT p b c k) (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (j + 1) r i =
      cellB ((St p b c (j + 1)).regs r) i := by
  have hn : forall w, nthP (skT p b c k w) r = (beta p b c r w, (top b ((St p b c w).regs r)).length) :=
    fun w => nthP_skL _ k r hr
  obtain ⟨x, hx, hs, hm⟩ := seg_x b hb _ i h1 h2
  have sp := segI_spec b hb i
  rw [hs] at sp
  unfold rdC
  rw [hn (j + 1)]
  show (match lastB (touchH b (skT p b c k) r (segI b (beta p b c r (j + 1)) +
      (match Nat.beq (segI b i) (segI b (beta p b c r (j + 1))) with | true => 0 | false => 1))) (j + 1) with
    | none => cellB (c.regs r) i
    | some w' => nthC (nthLL (nthA v0 (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (r + r +
      (match Nat.beq (segI b i) (segI b (beta p b c r (j + 1))) with | true => 0 | false => 1) + 1)).2 r)
      (i - segI b (nthP (skT p b c k w') r).1 * b)) = _
  rw [hm, lastH_true p b c k r _ (j + 1) hr]
  cases hl : lastB (touchS p b c r (segI b (beta p b c r (j + 1)) + x)) (j + 1) with
  | none => exact (rd_seg0 p b c r _ (j + 1) i sp.2 hl).symm
  | some w' =>
    show nthC (nthLL (nthA v0 (look (valT p b c k) (prH b k (skT p b c k) (j + 1))) (r + r + x + 1)).2 r)
      (i - segI b (nthP (skT p b c k w') r).1 * b) = _
    have hi : r + r + x + 1 < (prH b k (skT p b c k) (j + 1)).length := by
      rw [prH_len]; exact Nat.succ_lt_succ (bnd r k x hr hx)
    rw [nth_look v0 (valT p b c k) _ _ hi, nth_prH b k _ j r x hr hx, hn w']
    have e1 : segT b (skT p b c k) r x (j + 1) j = w' := by
      show dflt (lastB (touchH b (skT p b c k) r (segI b (nthP (skT p b c k (j + 1)) r).1 + x)) (j + 1)) j = w'
      rw [hn (j + 1), lastH_true p b c k r _ (j + 1) hr, hl]
      rfl
    rw [e1]
    show nthC (nthLL (gLL (fun r => nodeV p b c r w') k) r) (i - segI b (beta p b c r w') * b) = _
    rw [nthLL_gLL _ k r hr]
    obtain ⟨e, he, hc⟩ := rd_seg p b hb c r _ (j + 1) w' i sp.1 sp.2 hlen hl
    rw [hc, <- he]
    show nthC (nodeV p b c r w') (lowS p b c r w' + e - lowS p b c r w') = _
    rw [add_sub_l]

end Found.Pnp743

#print axioms Found.Pnp743.gLL_len
#print axioms Found.Pnp743.nthLL_app_l
#print axioms Found.Pnp743.nthLL_app_r
#print axioms Found.Pnp743.nthLL_gLL
#print axioms Found.Pnp743.prH_len
#print axioms Found.Pnp743.seg_x
#print axioms Found.Pnp743.rdC_ok
