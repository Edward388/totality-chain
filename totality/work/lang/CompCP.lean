/-
  lang/CompCP — the characteristic polynomial of the integer companion matrix (LGL P2d-0, K7c, MG9d-3c-3h:
  towards charPoly (mulMatT h θ) = G). For c : ℕ → ℤ the (k+1) × (k+1) integer matrix compT k c (built with the
  tables of lang/MulMatMod) has the rows
      i < k :  1 at (i, i + 1),  0 elsewhere,        i = k :  −c_j at (k, j),
  the transpose of the companion matrix of c_0 + c_1 x + … + c_k x^k + x^(k+1). Its entries are read off the
  tables (cf_lst, rowAt_mtx, entry_mtx); each entry of X I − compT k c agrees with the table Base c (k+1) of
  lang/CompDet (xe_base, by the Boolean tests only), so with lang/DetPTab.xMinus_tab, lang/DetPZero.pm_tab and
  lang/CompDet.comp_det
      charPoly (k+1) (compT k c) = Gc c (k+1) = c_0 + c_1 x + … + c_k x^k + x^(k+1)                    (comp_cp)
  coefficientwise.
    Fc, compT, cf_lst, rowAt_mtx, entry_mtx, XE, nn_one, z_one, nb_one, xe_base, comp_cp
  Lean 4 core plus lang/CompDet, lang/MulMatMod; proofs by hand (lib_int), no axioms.
-/
import lang.CompDet
import lang.MulMatMod
import lib.IntRing

namespace CompCP

open NumField GalRep CharPolyMod DetPTab DetPZero CompDet

/-- the entries of the transposed companion matrix. -/
def Fc (c : Nat → Int) (k : Nat) (i j : Nat) : Int := cond (Nat.beq i k) (-(c j)) (cond (Nat.beq j (i + 1)) 1 0)

/-- **the transposed companion matrix**, (k+1) × (k+1). -/
def compT (k : Nat) (c : Nat → Int) : Mat := MulMatMod.mtx (Fc c k) (k + 1) (k + 1)

theorem cf_lst : ∀ (t : Nat) (f : Nat → Int) (j : Nat), j < t → cf (MulMatMod.lst f t) j = f j
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, 0, _ => rfl
  | t + 1, f, j + 1, h => cf_lst t (fun j => f (j + 1)) j (Nat.lt_of_succ_lt_succ h)

theorem rowAt_mtx : ∀ (t : Nat) (F : Nat → Nat → Int) (n i : Nat), i < t →
    rowAt (MulMatMod.mtx F n t) i = MulMatMod.lst (F i) n
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, _, 0, _ => rfl
  | t + 1, F, n, i + 1, h => rowAt_mtx t (fun i => F (i + 1)) n i (Nat.lt_of_succ_lt_succ h)

theorem entry_mtx (F : Nat → Nat → Int) (n t i j : Nat) (hi : i < t) (hj : j < n) :
    entry (MulMatMod.mtx F n t) i j = F i j := by
  show cf (rowAt (MulMatMod.mtx F n t) i) j = F i j
  rw [rowAt_mtx t F n i hi]
  exact cf_lst n (F i) j hj

/-- the entry (i, j) of X I − compT k c, with the Boolean diagonal test. -/
def XE (c : Nat → Int) (k i j : Nat) : ZP :=
  if Nat.beq i j = true then [-(Fc c k i j), 1] else [-(Fc c k i j)]

theorem nn_one (x : Int) : PEqMod 0 [-(-x)] [x] := fun i =>
  match i with
  | 0 => ⟨0, by
      show -(-x) - x = 0 * 0
      lib_int⟩
  | i + 1 => ⟨0, by
      show cf [] i - cf [] i = 0 * 0
      lib_int⟩

theorem z_one : PEqMod 0 [-(0 : Int)] [] := fun i =>
  match i with
  | 0 => ⟨0, by
      show -(0 : Int) - 0 = 0 * 0
      lib_int⟩
  | i + 1 => ⟨0, by
      show cf [] i - cf [] i = 0 * 0
      lib_int⟩

theorem nb_one (x : Int) : ∀ b : Bool, PEqMod 0 [-(cond b (-x) 0)] (cond b [x] [])
  | true => nn_one x
  | false => z_one

theorem nn_two (x : Int) : PEqMod 0 [-(-x), 1] [x, 1] := fun i =>
  match i with
  | 0 => ⟨0, by
      show -(-x) - x = 0 * 0
      lib_int⟩
  | i + 1 => ⟨0, by
      show cf [1] i - cf [1] i = 0 * 0
      lib_int⟩

/-- **X I − compT k c agrees with Base c (k+1) entry by entry** (rows i ≤ k). -/
theorem xe_base : ∀ (c : Nat → Int) (i j k : Nat), i < k + 1 → PEqMod 0 (XE c k i j) (Base c (k + 1) i j)
  | c, i + 1, j + 1, k + 1, hi => xe_base (fun t => c (t + 1)) i j k (Nat.lt_of_succ_lt_succ hi)
  | _, _ + 1, _, 0, hi => absurd (Nat.le_of_succ_le_succ hi) (Nat.not_succ_le_zero _)
  | c, 0, 0, 0, _ => nn_two (c 0)
  | _, 0, 0, _ + 1, _ => pm_refl 0 _
  | c, 0, j + 1, 0, _ => nn_one (c (j + 1))
  | _, 0, 1, _ + 1, _ => pm_refl 0 _
  | _, 0, _ + 2, _ + 1, _ => z_one
  | c, i + 1, 0, k + 1, _ => nb_one (c 0) (Nat.beq i k)

/-- **the characteristic polynomial of the transposed companion matrix.** -/
theorem comp_cp (k : Nat) (c : Nat → Int) : PEqMod 0 (charPoly (k + 1) (compT k c)) (Gc c (k + 1)) := by
  show PEqMod 0 (detP (k + 1) (xMinus (k + 1) (compT k c))) (Gc c (k + 1))
  rw [xMinus_tab]
  exact IrrEx.pm_trans 0 _ _ _ (pm_tab 0 (k + 1) (xe (compT k c)) (Base c (k + 1)) (fun i j hi hj => by
    show PEqMod 0 (if (i == j) = true then [-(entry (compT k c) i j), 1] else [-(entry (compT k c) i j)])
      (Base c (k + 1) i j)
    have he : entry (compT k c) i j = Fc c k i j := entry_mtx (Fc c k) (k + 1) (k + 1) i j hi hj
    rw [he]
    exact xe_base c i j k hi)) (comp_det (k + 1) c)

end CompCP

#print axioms CompCP.Fc
#print axioms CompCP.compT
#print axioms CompCP.cf_lst
#print axioms CompCP.rowAt_mtx
#print axioms CompCP.entry_mtx
#print axioms CompCP.XE
#print axioms CompCP.nn_one
#print axioms CompCP.z_one
#print axioms CompCP.nb_one
#print axioms CompCP.nn_two
#print axioms CompCP.xe_base
#print axioms CompCP.comp_cp
