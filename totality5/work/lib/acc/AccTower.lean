/-
  lib/acc/AccTower.lean — T46 shared library, P vs NP cell 5' (round 604, Yu ladder Y6b). A tower of finite fields of
  characteristic 3 with as many distinct scalars as needed, for Yu's Lemma 6. fld3 is F_3 = ZN 2 as a constructive
  field; F_9 = F_3(i) with i^2 = 2 (2 is a non-square of F_3, ns_two); in F_9 both 1 + i and -(1 + i) are non-squares
  (ns_b0, ns_b0'), checked over all nine elements. lv j is level j of the tower F_9, F_81, ... (Ty j = Ty (j-1)^2),
  each a quadratic extension of the one below by the previous square root (AccQExt), carrying a list cs of
  6 * 2^j distinct scalars. masks_cs: the 2^N masks of Lemma 6 plus 2 fit into the list at level N.
    fld3, fld3_one, z0, z1, z2, zn_cases, two, ns_two, fld9, pv, ns_b0, ns_b0', dist3, Ty, Lv, stepLv, lv0, lv, ext_len, masks_len_succ,
    dbl_le, masks_cs, cs_mono, masks_mono
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccQExt
import lib.acc.AccALMSol
namespace LibAccTower
set_option autoImplicit false
open DetChain
open LibAccThm5Lin (Fld)
open LibAccAvoid (Dist)
open LibAccMask (ext masks)
open LibAccQExt (pair_eq qR qF qF_one ns_s ns_negs dbl dbl_dist dbl_len)
open LibAccALMSol (dz3 dz3_t dz3_f)
open LibMod (ZN znR)

/-- F_3 as a constructive field. -/
def fld3 : Fld (znR 2) where
  dz := dz3
  hz := dz3_t
  hnz := dz3_f
  inv := fun c => c
  hinv := fun c h => by
    obtain ⟨v, hv⟩ := c
    match v, hv with
    | 0, _ => exact absurd h (fun e => Bool.noConfusion e)
    | 1, _ => rfl
    | 2, _ => rfl
    | v + 3, hv => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv))) (Nat.not_succ_le_zero v)
  three := rfl

theorem fld3_one : fld3.dz (znR 2).one = false := rfl

def z0 : ZN 2 := ⟨0, Nat.zero_lt_succ 2⟩
def z1 : ZN 2 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def z2 : ZN 2 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

theorem zn_cases (c : ZN 2) : c = z0 ∨ c = z1 ∨ c = z2 := by
  obtain ⟨v, hv⟩ := c
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr rfl)
  | v + 3, hv => exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hv))) (Nat.not_succ_le_zero v)

def two : ZN 2 := z2

theorem ns_two : ∀ c, (znR 2).mul c c ≠ two := by
  intro c
  rcases zn_cases c with h | h | h <;> rw [h] <;>
    exact fun e => absurd (congrArg Subtype.val e) (by decide)

/-- F_9 = F_3(i), i^2 = 2. -/
def fld9 : Fld (qR (znR 2) two) := qF fld3 two ns_two

def pv (p : ZN 2 × ZN 2) : Nat × Nat := (p.1.val, p.2.val)

theorem ns_b0 : ∀ c, (qR (znR 2) two).mul c c ≠ (z1, z1) := by
  intro c
  obtain ⟨a, b⟩ := c
  rcases zn_cases a with h | h | h <;> rcases zn_cases b with h' | h' | h' <;> rw [h, h'] <;>
    exact fun e => absurd (congrArg pv e) (by decide)

theorem ns_b0' : ∀ c, (qR (znR 2) two).mul c c ≠ (qR (znR 2) two).neg (z1, z1) := by
  intro c
  obtain ⟨a, b⟩ := c
  rcases zn_cases a with h | h | h <;> rcases zn_cases b with h' | h' | h' <;> rw [h, h'] <;>
    exact fun e => absurd (congrArg pv e) (by decide)

theorem dist3 : Dist fld3 [z0, z1, z2] := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro d hd
    cases hd with
    | head => rfl
    | tail _ h =>
      cases h with
      | head => rfl
      | tail _ h2 => exact nomatch h2
  · intro d hd
    cases hd with
    | head => rfl
    | tail _ h2 => exact nomatch h2
  · intro d hd; exact nomatch hd

/-- The carrier of level j. -/
def Ty (j : Nat) : Type := Nat.rec (motive := fun _ => Type) (ZN 2 × ZN 2) (fun _ T => T × T) j

/-- A level of the tower: a field of characteristic 3 with beta, -beta non-squares and a list of distinct scalars. -/
structure Lv (T : Type) where
  K : CRing T
  F : Fld K
  β : T
  h1 : F.dz K.one = false
  ns : ∀ c, K.mul c c ≠ β
  ns' : ∀ c, K.mul c c ≠ K.neg β
  cs : List T
  dist : Dist F cs

/-- One step up the tower. -/
def stepLv {T : Type} (L : Lv T) : Lv (T × T) :=
  { K := qR L.K L.β, F := qF L.F L.β L.ns, β := (L.K.zero, L.K.one),
    h1 := qF_one L.F L.h1 L.β L.ns,
    ns := ns_s L.F L.h1 L.β L.ns', ns' := ns_negs L.F L.h1 L.β L.ns',
    cs := dbl L.K L.cs, dist := dbl_dist L.F L.h1 L.β L.ns L.cs L.dist }

/-- The bottom level F_9. -/
def lv0 : Lv (ZN 2 × ZN 2) :=
  { K := qR (znR 2) two, F := fld9, β := (z1, z1), h1 := qF_one fld3 fld3_one two ns_two,
    ns := ns_b0, ns' := ns_b0', cs := dbl (znR 2) [z0, z1, z2],
    dist := dbl_dist fld3 fld3_one two ns_two _ dist3 }

/-- **The tower.** -/
def lv (j : Nat) : Lv (Ty j) := Nat.rec (motive := fun j => Lv (Ty j)) lv0 (fun _ L => stepLv L) j

theorem ext_len (N : Nat) : ∀ ms : List (Nat → Bool), (ext N ms).length = ms.length + ms.length
  | [] => rfl
  | _ :: ms => by
    show (ext N ms).length + 1 + 1 = (ms.length + 1) + (ms.length + 1)
    rw [ext_len N ms, Nat.add_succ (ms.length + 1) ms.length, Nat.succ_add ms.length ms.length]

theorem masks_len_succ (N : Nat) : (masks (N + 1)).length = (masks N).length + (masks N).length := ext_len N (masks N)

theorem dbl_le (a b : Nat) (h : a + 2 ≤ b) : (a + a) + 2 ≤ b + b := by
  have x : (a + a) + 2 ≤ (a + 2) + (a + 2) := by
    show (a + a) + 2 ≤ ((a + 2) + a) + 2
    rw [Nat.add_right_comm a 2 a]; exact Nat.le_add_right _ 2
  exact Nat.le_trans x (Nat.add_le_add h h)

/-- **The masks of Lemma 6 fit into the list of distinct scalars at level N.** -/
theorem masks_cs : ∀ N, (masks N).length + 2 ≤ (lv N).cs.length
  | 0 => Nat.le_of_ble_eq_true rfl
  | N + 1 => by
    rw [masks_len_succ]
    show _ ≤ (dbl (lv N).K (lv N).cs).length
    rw [dbl_len]
    exact dbl_le _ _ (masks_cs N)

theorem cs_mono (j : Nat) : (lv j).cs.length ≤ (lv (j + 1)).cs.length := by
  show _ ≤ (dbl (lv j).K (lv j).cs).length
  rw [dbl_len]; exact Nat.le_add_right _ _

theorem masks_mono (N : Nat) : (masks N).length ≤ (masks (N + 1)).length := by
  rw [masks_len_succ]; exact Nat.le_add_right _ _

end LibAccTower

#print axioms LibAccTower.fld3
#print axioms LibAccTower.fld3_one
#print axioms LibAccTower.z0
#print axioms LibAccTower.z1
#print axioms LibAccTower.z2
#print axioms LibAccTower.zn_cases
#print axioms LibAccTower.two
#print axioms LibAccTower.ns_two
#print axioms LibAccTower.fld9
#print axioms LibAccTower.pv
#print axioms LibAccTower.ns_b0
#print axioms LibAccTower.ns_b0'
#print axioms LibAccTower.dist3
#print axioms LibAccTower.Ty
#print axioms LibAccTower.Lv
#print axioms LibAccTower.stepLv
#print axioms LibAccTower.lv0
#print axioms LibAccTower.lv
#print axioms LibAccTower.ext_len
#print axioms LibAccTower.masks_len_succ
#print axioms LibAccTower.dbl_le
#print axioms LibAccTower.masks_cs
#print axioms LibAccTower.cs_mono
#print axioms LibAccTower.masks_mono
