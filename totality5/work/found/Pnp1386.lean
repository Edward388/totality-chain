/-
  T330 piece 1386. found/Pnp1386 -- honest skeleton cells (route (a)-2, step (viii), PNP_MAP note 91
  progress 73): the honest witness writes the start lo of a window as the wd-bit code bitsW wd lo
  (Pnp1385) cut after s bits into the low part tkB s and the high part dpB s (own take and drop,
  tk_dp: they join back), and the length as an L-bit code. cell_lo: when lo < 2^wd and s <= wd, the
  low part has s bits and lo = binV low + 2^s binV high, the form hlo of fld_win (Pnp1383); cell_len:
  the length code has value len when len < 2^L, the form hlb).

  tkB, dpB; tk_dp, len_tkB, cell_lo, cell_len.
    * tkB, dpB; cell_lo, cell_len.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1385

namespace Found.Pnp1386

open Found.Pnp774 (binV)
open Found.Pnp1179 (pw)
open Found.Pnp1385 (bitsW len_bitsW binV_bitsW)

def tkB : Nat -> List Bool -> List Bool
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, x :: l => x :: tkB k l

def dpB : Nat -> List Bool -> List Bool
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, _ :: l => dpB k l

theorem tk_dp : forall (k : Nat) (l : List Bool), tkB k l ++ dpB k l = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: l => congrArg (List.cons x) (tk_dp k l)

theorem len_tkB : forall (k : Nat) (l : List Bool), k <= l.length -> (tkB k l).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, _ :: l, h => congrArg Nat.succ (len_tkB k l (Nat.le_of_succ_le_succ h))

/-- The honest low and high parts of a window start. -/
theorem cell_lo (s wd lo : Nat) (hs : s <= wd) (hlo : lo < pw 2 wd) :
    (tkB s (bitsW wd lo)).length = s /\
    lo = binV (tkB s (bitsW wd lo)) + pw 2 s * binV (dpB s (bitsW wd lo)) := by
  have hl : (tkB s (bitsW wd lo)).length = s := by
    apply len_tkB; rw [len_bitsW]; exact hs
  refine ⟨hl, ?_⟩
  have e := Found.Pnp1234.binV_app (tkB s (bitsW wd lo)) (dpB s (bitsW wd lo))
  rw [tk_dp, binV_bitsW wd lo hlo, hl] at e
  exact e

theorem cell_len (L len : Nat) (h : len < pw 2 L) : binV (bitsW L len) = len := binV_bitsW L len h

end Found.Pnp1386

#print axioms Found.Pnp1386.tk_dp
#print axioms Found.Pnp1386.len_tkB
#print axioms Found.Pnp1386.cell_lo
#print axioms Found.Pnp1386.cell_len
