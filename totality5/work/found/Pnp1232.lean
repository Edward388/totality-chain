/-
  T330 piece 1232. found/Pnp1232 -- level parameters of the PPST segregator (route (a)-2, step (vii),
  PNP_MAP note 91 progress 24, step S9 parameters: the tower gT (gT 0 = 0, gT (j+1) = s (2^(gT j) + 1)
  + w + 1) gives the logarithm g l = gT (K + 1 - l) of the number of blocks of level l; with t bits,
  the block size exponent is E l = t - g l. The exponents grow with l (E_mono), so the block maps
  sh (E l) are nested (nest_E); each level l <= K has g l = s (2^(g (l+1)) + 1) + w + 1 (g_step) and
  g l >= 1 (g_pos)).

  gT, gL, EL; sb_le, sb_succ, sb_step, e_one, gT_step, gT_mono, gT_le, g_mono, g_le_top, EL_add, E_mono, nest_E,
  g_step, g_pos.
    * gT, gL, EL; nest_E, EL_add, g_step, g_pos.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1231
import found.Pnp686
import found.Pnp1129
import lib.Semi

namespace Found.Pnp1232

open Found.Pnp1179 (pw pw_pos)
open Found.Pnp686 (sb sub_add')
open Found.Pnp1230 (sh sh_add)

/-- The tower of block-count exponents, counted from the top level. -/
def gT (s w : Nat) : Nat -> Nat
  | 0 => 0
  | j + 1 => s * (pw 2 (gT s w j) + 1) + w + 1

/-- The block-count exponent of level l (K + 2 levels). -/
def gL (s w K l : Nat) : Nat := gT s w (sb l (K + 1))

/-- The block-size exponent of level l for t bits. -/
def EL (s w K t l : Nat) : Nat := sb (gL s w K l) t

theorem sb_le : forall l n, sb l n <= n
  | 0, n => Nat.le_refl n
  | _ + 1, 0 => Nat.le_refl 0
  | l + 1, n + 1 => Nat.le_trans (sb_le l n) (Nat.le_succ n)

theorem sb_succ : forall l n, l < n -> sb l n = sb (l + 1) n + 1
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, n + 1, _ => by show n + 1 = sb 0 n + 1; rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | l + 1, n + 1, h => sb_succ l n (Nat.lt_of_succ_lt_succ h)

theorem sb_step : forall l n, sb (l + 1) n <= sb l n
  | 0, 0 => Nat.le_refl 0
  | 0, n + 1 => by show sb 0 n <= n + 1; exact Nat.le_succ n
  | _ + 1, 0 => Nat.le_refl 0
  | l + 1, n + 1 => sb_step l n

theorem e_one (a : Nat) : 1 * a = a := by lib_nat

theorem gT_step (s w : Nat) (hs : 1 <= s) (j : Nat) : gT s w j <= gT s w (j + 1) := by
  show gT s w j <= s * (pw 2 (gT s w j) + 1) + w + 1
  have a := Nat.le_of_lt (Found.Pnp1231.pw_lt (gT s w j))
  have c : pw 2 (gT s w j) + 1 <= s * (pw 2 (gT s w j) + 1) := by
    have k := Nat.mul_le_mul_right (pw 2 (gT s w j) + 1) hs
    rw [e_one] at k; exact k
  exact Nat.le_trans a (Nat.le_trans (Nat.le_succ _) (Nat.le_trans c
    (Nat.le_trans (Nat.le_add_right _ w) (Nat.le_succ _))))

theorem gT_mono (s w : Nat) (hs : 1 <= s) (i : Nat) : forall c, gT s w i <= gT s w (i + c)
  | 0 => Nat.le_refl _
  | c + 1 => Nat.le_trans (gT_mono s w hs i c) (gT_step s w hs (i + c))

theorem gT_le (s w : Nat) (hs : 1 <= s) (i j : Nat) (h : i <= j) : gT s w i <= gT s w j := by
  obtain ⟨c, ec⟩ := Found.Pnp1129.le_ex h
  rw [ec]; exact gT_mono s w hs i c

/-- Block-count exponents fall with the level. -/
theorem g_mono (s w K : Nat) (hs : 1 <= s) (l : Nat) : gL s w K (l + 1) <= gL s w K l :=
  gT_le s w hs _ _ (sb_step l (K + 1))

theorem g_le_top (s w K : Nat) (hs : 1 <= s) (l : Nat) : gL s w K l <= gT s w (K + 1) :=
  gT_le s w hs _ _ (sb_le l (K + 1))

theorem EL_add (s w K t : Nat) (hs : 1 <= s) (ht : gT s w (K + 1) <= t) (l : Nat) :
    gL s w K l + EL s w K t l = t :=
  sub_add' _ _ (Nat.le_trans (g_le_top s w K hs l) ht)

/-- Block-size exponents grow with the level. -/
theorem E_mono (s w K t : Nat) (hs : 1 <= s) (ht : gT s w (K + 1) <= t) (l : Nat) :
    EL s w K t l <= EL s w K t (l + 1) := by
  have e1 := EL_add s w K t hs ht l
  have e2 := EL_add s w K t hs ht (l + 1)
  have hg := g_mono s w K hs l
  cases Nat.lt_or_ge (EL s w K t (l + 1)) (EL s w K t l) with
  | inr g => exact g
  | inl lt =>
    have k : gL s w K (l + 1) + EL s w K t (l + 1) < gL s w K l + EL s w K t l :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_right hg _) (Nat.add_lt_add_left lt _)
    rw [e1, e2] at k
    exact absurd k (Nat.lt_irrefl t)

theorem nest_E (s w K t : Nat) (hs : 1 <= s) (ht : gT s w (K + 1) <= t) (l u v : Nat)
    (h : sh (EL s w K t l) u = sh (EL s w K t l) v) : sh (EL s w K t (l + 1)) u = sh (EL s w K t (l + 1)) v := by
  obtain ⟨c, ec⟩ := Found.Pnp1129.le_ex (E_mono s w K t hs ht l)
  rw [ec, sh_add, sh_add, h]

/-- The tower step at levels l <= K. -/
theorem g_step (s w K l : Nat) (hl : l < K + 1) :
    gL s w K l = s * (pw 2 (gL s w K (l + 1)) + 1) + w + 1 := by
  show gT s w (sb l (K + 1)) = _
  rw [sb_succ l (K + 1) hl]
  rfl

theorem g_pos (s w K l : Nat) (hl : l < K + 1) : 1 <= gL s w K l := by
  rw [g_step s w K l hl]
  exact Nat.succ_le_succ (Nat.zero_le _)

end Found.Pnp1232
#print axioms Found.Pnp1232.sb_le
#print axioms Found.Pnp1232.sb_succ
#print axioms Found.Pnp1232.sb_step
#print axioms Found.Pnp1232.e_one
#print axioms Found.Pnp1232.gT_step
#print axioms Found.Pnp1232.gT_mono
#print axioms Found.Pnp1232.gT_le
#print axioms Found.Pnp1232.g_mono
#print axioms Found.Pnp1232.g_le_top
#print axioms Found.Pnp1232.EL_add
#print axioms Found.Pnp1232.E_mono
#print axioms Found.Pnp1232.nest_E
#print axioms Found.Pnp1232.g_step
#print axioms Found.Pnp1232.g_pos
