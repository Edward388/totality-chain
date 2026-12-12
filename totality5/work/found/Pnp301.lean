/-
  T330 piece 301. found/Pnp301 -- the window-clause generator of every width (route W, step W4c (2)).

  With k = k1 + 1 tracks and K3 = k + (k + k) pattern bits, the generator gwin delta k1 sends
  w = enc (tr L1) z to clFU delta k (widxE k1 K3 w). On words whose index part has the window length
  (WPL) it is computed by one program (cf_gwin). Its outputs are exactly the window clauses of the
  tableau of depth 2^L1 and width W = 2^(L1+1) - 1, encoded with width L1 + 1: every output is one
  of them (gwin_in) and every one of them is an output (gwin_cover).
    * K3, WPL, gwin, widx_idx, gwin_val, cf_gwin, gwin_in, gwin_cover.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp300

namespace Found.Pnp301

open Found.Pnp4 (enc)
open Found.Pnp9 (pow2 V windows)
open Found.Pnp23 (tr)
open Found.Owf219 (CompF cf_comp cf_mono)
open Found.Owf295 (val)
open Found.Pnp237 (Mem scl windows_succ succ_windows)
open Found.Pnp270 (encCl)
open Found.Pnp273 (idx IdxP clF clF_val)
open Found.Pnp297 (ones ones_val)
open Found.Pnp298 (widx win_in widx_eq win_cover tw jw bw pw)
open Found.Pnp299 (clFU clFU_eq IdxU cf_clFU)
open Found.Pnp300 (WP widxE widxE_eq cf_widxE)

def K3 (k1 : Nat) : Nat := (k1 + 1) + ((k1 + 1) + (k1 + 1))

/-- A unary width L1 and an index word of the window length. -/
def WPL (k1 : Nat) (w : List Bool) : Prop :=
  Exists fun L1 => Exists fun z => w = enc (tr L1) z /\ z.length = L1 + ((L1 + 1) + (k1 + K3 k1))

def gwin (delta : List Bool -> Nat -> Bool) (k1 : Nat) (w : List Bool) : List Bool :=
  clFU delta (k1 + 1) (widxE k1 (K3 k1) w)

theorem widx_idx (k1 L1 : Nat) (z : List Bool) (hz : z.length = L1 + ((L1 + 1) + (k1 + K3 k1))) :
    IdxP (k1 + 1) (L1 + 1) (widx L1 k1 (K3 k1) z) := by
  have ⟨_, hj, hb, hp, _, _⟩ := win_in L1 k1 (K3 k1) z hz
  have hj1 : val (jw L1 z) + 1 <= pow2 (L1 + 1) := by
    rw [<- ones_val (L1 + 1)]
    exact Nat.succ_le_succ (Nat.le_of_lt hj)
  exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _
    (And.intro (widx_eq L1 k1 (K3 k1) z hz) (And.intro hj1 (And.intro hb hp)))))))

theorem gwin_val (delta : List Bool -> Nat -> Bool) (k1 L1 : Nat) (z : List Bool)
    (hz : z.length = L1 + ((L1 + 1) + (k1 + K3 k1))) :
    gwin delta k1 (enc (tr L1) z) = encCl (L1 + 1) (scl delta (k1 + 1) (val (ones (L1 + 1)))
      (val (tw L1 z)) (val (jw L1 z)) (bw L1 k1 z) (pw L1 k1 (K3 k1) z)) := by
  have ⟨_, hj, hb, hp, _, _⟩ := win_in L1 k1 (K3 k1) z hz
  have hj1 : val (jw L1 z) + 1 <= pow2 (L1 + 1) := by
    rw [<- ones_val (L1 + 1)]
    exact Nat.succ_le_succ (Nat.le_of_lt hj)
  show clFU delta (k1 + 1) (widxE k1 (K3 k1) (enc (tr L1) z)) = _
  rw [widxE_eq k1 (K3 k1) L1 z hz, clFU_eq delta (k1 + 1) (L1 + 1) _ (widx_idx k1 L1 z hz), widx_eq L1 k1 (K3 k1) z hz]
  exact clF_val delta (k1 + 1) (L1 + 1) _ _ _ _ _ hj1 hb hp

theorem cf_gwin (delta : List Bool -> Nat -> Bool) (k1 : Nat) : CompF (WPL k1) (gwin delta k1) := by
  have cW : CompF (WPL k1) (widxE k1 (K3 k1)) := cf_mono WP (WPL k1) _ (cf_widxE k1 (K3 k1))
    (fun w h => match h with
      | Exists.intro L1 (Exists.intro z hz) => Exists.intro L1 (Exists.intro z hz.1))
  exact cf_comp (WPL k1) (IdxU (k1 + 1)) (widxE k1 (K3 k1)) (clFU delta (k1 + 1)) cW (cf_clFU delta (k1 + 1)) (fun w h => match h with
    | Exists.intro L1 (Exists.intro z hz) => by
      rw [hz.1, widxE_eq k1 (K3 k1) L1 z hz.2]
      exact Exists.intro (L1 + 1) (widx_idx k1 L1 z hz.2))

/-- Every output on a word of the window length is a window clause. -/
theorem gwin_in (delta : List Bool -> Nat -> Bool) (k1 L1 : Nat) (z : List Bool)
    (hz : z.length = L1 + ((L1 + 1) + (k1 + K3 k1))) :
    Exists fun c => Mem c (windows delta (k1 + 1) (val (ones (L1 + 1))) (pow2 L1)) /\
      gwin delta k1 (enc (tr L1) z) = encCl (L1 + 1) c := by
  have ⟨ht, hj, hb, hp, _, _⟩ := win_in L1 k1 (K3 k1) z hz
  have hp' : Found.Pnp8.InL (pw L1 k1 (K3 k1) z) (Found.Pnp8.allBits ((k1 + 1) + ((k1 + 1) + (k1 + 1)))) := by
    have a := Found.Pnp8.allBits_complete (pw L1 k1 (K3 k1) z)
    rw [hp] at a
    exact a
  exact Exists.intro _ (And.intro (succ_windows delta (k1 + 1) _ _ _ _ _ _ ht hj hb hp') (gwin_val delta k1 L1 z hz))

/-- Every window clause is an output on some word of the window length. -/
theorem gwin_cover (delta : List Bool -> Nat -> Bool) (k1 L1 : Nat) (c : List (Bool × V))
    (h : Mem c (windows delta (k1 + 1) (val (ones (L1 + 1))) (pow2 L1))) :
    Exists fun z : List Bool => z.length = L1 + ((L1 + 1) + (k1 + K3 k1)) /\
      gwin delta k1 (enc (tr L1) z) = encCl (L1 + 1) c := by
  have ⟨t, j, b, p, ht, hj, hb, hp, hc⟩ := windows_succ delta (k1 + 1) _ _ c h
  have hpl : p.length = K3 k1 := Found.Pnp8.allBits_len _ p hp
  have ⟨z, hz, he⟩ := win_cover L1 k1 (K3 k1) t j b p ht hj (Nat.le_of_lt_succ hb) hpl
  refine Exists.intro z (And.intro hz ?_)
  have hj1 : j + 1 <= pow2 (L1 + 1) := by
    rw [<- ones_val (L1 + 1)]
    exact Nat.succ_le_succ (Nat.le_of_lt hj)
  show clFU delta (k1 + 1) (widxE k1 (K3 k1) (enc (tr L1) z)) = _
  rw [widxE_eq k1 (K3 k1) L1 z hz, clFU_eq delta (k1 + 1) (L1 + 1) _ (widx_idx k1 L1 z hz), he, hc]
  exact clF_val delta (k1 + 1) (L1 + 1) _ _ _ _ _ hj1 hb hpl

end Found.Pnp301

#print axioms Found.Pnp301.widx_idx
#print axioms Found.Pnp301.gwin_val
#print axioms Found.Pnp301.cf_gwin
#print axioms Found.Pnp301.gwin_in
#print axioms Found.Pnp301.gwin_cover
