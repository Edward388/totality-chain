/-
  lib/acc/AccCube2.lean — T46 shared library, ACC0 groundwork (P vs NP cell 3), 5' round 197 (wall W34a, the
  mod-2 half of the Tardos–Barrington route): Chevalley–Warning on the Boolean cube modulo 2. For a gate with
  coefficients a on subsets (value gv0 a Y d = Σ_{0 ≤ t ≤ d} Σ_{T ⊆ Y, |T| = t} a T on the true set Y), the sum of
  the values over all subsets Y of U is even once d < |U| (cube_even; S0_cons: the sum doubles plus a degree-(d−1)
  sum for the link of the first element). Consequence: a MOD_2 gate of degree d that accepts exactly the all-false
  input on m variables has d ≥ m (or2_deg) — over a prime the asymmetric degree bound is linear, the contrast with
  the composite modulus 6 (lib/acc/AccBBRSym: degree about 2√n).
    sumL_app, sumL_map, sumL_add, sumL_congr, sumL_const, gv0, gv0_cons, gv0_gval, pw, S0, cnt1, S0_cons, S0_zero,
    cube_even, cnt1_cons, nz, nz_pw, odd_of, sum_par, or2_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDegDSym

namespace LibAccCube2
open LibMod LibAccSubs LibAccDegDSym

theorem sumL_app (g : List Nat → Nat) : ∀ A B : List (List Nat), sumLL g (A ++ B) = sumLL g A + sumLL g B
  | [], B => (Nat.zero_add _).symm
  | T :: A, B => by
    show g T + sumLL g (A ++ B) = g T + sumLL g A + sumLL g B
    rw [sumL_app g A B, Nat.add_assoc]

theorem sumL_map (g : List Nat → Nat) (x : Nat) : ∀ A : List (List Nat),
    sumLL g (A.map (List.cons x)) = sumLL (fun T => g (x :: T)) A
  | [] => rfl
  | T :: A => congrArg (g (x :: T) + ·) (sumL_map g x A)

theorem sumL_add (f g : List Nat → Nat) : ∀ A : List (List Nat),
    sumLL (fun T => f T + g T) A = sumLL f A + sumLL g A
  | [] => rfl
  | T :: A => by
    show f T + g T + sumLL (fun T => f T + g T) A = f T + sumLL f A + (g T + sumLL g A)
    rw [sumL_add f g A]
    generalize f T = p; generalize g T = q; generalize sumLL f A = r; generalize sumLL g A = s
    lib_nat

theorem sumL_congr (f g : List Nat → Nat) : ∀ A : List (List Nat), (∀ T, T ∈ A → f T = g T) → sumLL f A = sumLL g A
  | [], _ => rfl
  | T :: A, h => by
    show f T + sumLL f A = g T + sumLL g A
    rw [h T (List.Mem.head _), sumL_congr f g A (fun U hU => h U (List.Mem.tail _ hU))]

theorem sumL_const (k : Nat) : ∀ A : List (List Nat), sumLL (fun _ => k) A = k * sumLL (fun _ => 1) A
  | [] => rfl
  | _ :: A => by
    show k + sumLL (fun _ => k) A = k * (1 + sumLL (fun _ => 1) A)
    rw [sumL_const k A, Nat.left_distrib, Nat.mul_one]

/-- Σ_{0 ≤ t ≤ d} Σ_{T ⊆ Y, |T| = t} a T. -/
def gv0 (a : List Nat → Nat) (Y : List Nat) : Nat → Nat
  | 0 => sumLL a (subs 0 Y)
  | d + 1 => gv0 a Y d + sumLL a (subs (d + 1) Y)

theorem gv0_cons (a : List Nat → Nat) (x : Nat) (Y : List Nat) :
    ∀ d, gv0 a (x :: Y) (d + 1) = gv0 a Y (d + 1) + gv0 (fun T => a (x :: T)) Y d
  | 0 => by
    show sumLL a (subs 0 (x :: Y)) + sumLL a ((subs 0 Y).map (List.cons x) ++ subs 1 Y)
      = sumLL a (subs 0 Y) + sumLL a (subs 1 Y) + sumLL (fun T => a (x :: T)) (subs 0 Y)
    rw [sumL_app, sumL_map, subs_zero, subs_zero]
    show a [] + 0 + ((a [x] + 0) + sumLL a (subs 1 Y)) = a [] + 0 + sumLL a (subs 1 Y) + (a [x] + 0)
    generalize a [] = p; generalize a [x] = q; generalize sumLL a (subs 1 Y) = r
    lib_nat
  | d + 1 => by
    show gv0 a (x :: Y) (d + 1) + sumLL a ((subs (d + 1) Y).map (List.cons x) ++ subs (d + 2) Y)
      = gv0 a Y (d + 1) + sumLL a (subs (d + 2) Y) + (gv0 (fun T => a (x :: T)) Y d + sumLL (fun T => a (x :: T)) (subs (d + 1) Y))
    rw [gv0_cons a x Y d, sumL_app, sumL_map]
    generalize gv0 a Y (d + 1) = p; generalize gv0 (fun T => a (x :: T)) Y d = q
    generalize sumLL (fun T => a (x :: T)) (subs (d + 1) Y) = r; generalize sumLL a (subs (d + 2) Y) = s
    lib_nat

theorem gv0_gval (a : List Nat → Nat) (Y : List Nat) : ∀ d, gv0 a Y d = a [] + gval a Y d
  | 0 => by
    show sumLL a (subs 0 Y) = a [] + 0
    rw [subs_zero]; rfl
  | d + 1 => by
    show gv0 a Y d + sumLL a (subs (d + 1) Y) = a [] + (gval a Y d + sumLL a (subs (d + 1) Y))
    rw [gv0_gval a Y d, Nat.add_assoc]

/-- all subsets of a list. -/
def pw : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => pw l ++ (pw l).map (List.cons x)

def S0 (a : List Nat → Nat) (U : List Nat) (d : Nat) : Nat := sumLL (fun Y => gv0 a Y d) (pw U)

def cnt1 (U : List Nat) : Nat := sumLL (fun _ => 1) (pw U)

theorem S0_cons (a : List Nat → Nat) (x : Nat) (U : List Nat) (d : Nat) :
    S0 a (x :: U) (d + 1) = 2 * S0 a U (d + 1) + S0 (fun T => a (x :: T)) U d := by
  show sumLL (fun Y => gv0 a Y (d + 1)) (pw U ++ (pw U).map (List.cons x)) = _
  rw [sumL_app, sumL_map,
    sumL_congr (fun T => gv0 a (x :: T) (d + 1)) (fun T => gv0 a T (d + 1) + gv0 (fun T => a (x :: T)) T d) (pw U)
      (fun T _ => gv0_cons a x T d), sumL_add]
  show S0 a U (d + 1) + (S0 a U (d + 1) + S0 (fun T => a (x :: T)) U d) = 2 * S0 a U (d + 1) + S0 (fun T => a (x :: T)) U d
  generalize S0 a U (d + 1) = p; generalize S0 (fun T => a (x :: T)) U d = q
  lib_nat

theorem S0_zero (a : List Nat → Nat) (x : Nat) (U : List Nat) : S0 a (x :: U) 0 = 2 * S0 a U 0 := by
  show sumLL (fun Y => gv0 a Y 0) (pw U ++ (pw U).map (List.cons x)) = _
  rw [sumL_app, sumL_map,
    sumL_congr (fun T => gv0 a (x :: T) 0) (fun T => gv0 a T 0) (pw U)
      (fun T _ => by show sumLL a (subs 0 (x :: T)) = sumLL a (subs 0 T); rw [subs_zero, subs_zero])]
  show S0 a U 0 + S0 a U 0 = 2 * S0 a U 0
  generalize S0 a U 0 = p; lib_nat

/-- **Chevalley–Warning on the cube mod 2.** -/
theorem cube_even : ∀ (U : List Nat) (a : List Nat → Nat) (d : Nat), d < U.length → md 2 (S0 a U d) = 0
  | [], _, d, h => absurd h (Nat.not_lt_zero d)
  | x :: U, a, 0, _ => by
    rw [S0_zero]
    exact (md_unique (by decide : 0 < 2) (show 2 * S0 a U 0 = 2 * S0 a U 0 + 0 from rfl)).1
  | x :: U, a, d + 1, h => by
    rw [S0_cons]
    have ih := cube_even U (fun T => a (x :: T)) d (Nat.lt_of_succ_lt_succ h)
    rw [Nat.add_comm, md_add_mul (by decide : 0 < 2)]
    exact ih

theorem cnt1_cons (x : Nat) (U : List Nat) : cnt1 (x :: U) = 2 * cnt1 U := by
  show sumLL (fun _ => 1) (pw U ++ (pw U).map (List.cons x)) = _
  rw [sumL_app, sumL_map]
  show cnt1 U + cnt1 U = 2 * cnt1 U
  generalize cnt1 U = p; lib_nat

/-- indicator of a nonempty set. -/
def nz : List Nat → Nat
  | [] => 0
  | _ :: _ => 1

theorem nz_pw : ∀ U : List Nat, sumLL nz (pw U) + 1 = cnt1 U
  | [] => rfl
  | x :: U => by
    show sumLL nz (pw U ++ (pw U).map (List.cons x)) + 1 = cnt1 (x :: U)
    rw [sumL_app, sumL_map, cnt1_cons]
    show sumLL nz (pw U) + sumLL (fun _ => 1) (pw U) + 1 = 2 * cnt1 U
    have e := nz_pw U
    have e2 : sumLL nz (pw U) + sumLL (fun _ => 1) (pw U) + 1 = (sumLL nz (pw U) + 1) + cnt1 U := by
      show sumLL nz (pw U) + cnt1 U + 1 = (sumLL nz (pw U) + 1) + cnt1 U
      generalize sumLL nz (pw U) = p; generalize cnt1 U = q; lib_nat
    rw [e2, e]; generalize cnt1 U = q; lib_nat

theorem odd_of (s c : Nat) (h : s + 1 = 2 * c) : md 2 s = 1 :=
  match c, h with
  | 0, h => absurd (Nat.le_of_eq h) (Nat.not_succ_le_zero s)
  | c + 1, h => by
    have e : s = 1 + 2 * c := Nat.succ.inj (h.trans (by lib_nat : 2 * (c + 1) = 1 + 2 * c + 1))
    rw [e, md_add_mul (by decide : 0 < 2)]; rfl

theorem sum_par (f g : List Nat → Nat) : ∀ A : List (List Nat), (∀ T, T ∈ A → md 2 (f T) = md 2 (g T)) →
    md 2 (sumLL f A) = md 2 (sumLL g A)
  | [], _ => rfl
  | T :: A, h => by
    show md 2 (f T + sumLL f A) = md 2 (g T + sumLL g A)
    rw [md_add (by decide : 0 < 2), h T (List.Mem.head _), sum_par f g A (fun U hU => h U (List.Mem.tail _ hU)),
      ← md_add (by decide : 0 < 2)]

/-- **A MOD_2 gate of degree d accepting exactly the all-false input on the variables U has |U| ≤ d.** -/
theorem or2_deg (a : List Nat → Nat) (d : Nat) (U : List Nat)
    (H : ∀ Y, Y ∈ pw U → md 2 (gval a Y d) = nz Y) : U.length ≤ d :=
  match Nat.lt_or_ge d U.length with
  | Or.inr hge => hge
  | Or.inl hlt => by
    have h2 : 0 < 2 := by decide
    have ev := cube_even U a d hlt
    match U, hlt with
    | x :: U', _ =>
      have e1 : S0 a (x :: U') d = a [] * cnt1 (x :: U') + sumLL (fun Y => gval a Y d) (pw (x :: U')) := by
        show sumLL (fun Y => gv0 a Y d) (pw (x :: U')) = _
        rw [sumL_congr (fun Y => gv0 a Y d) (fun Y => a [] + gval a Y d) _ (fun Y _ => gv0_gval a Y d), sumL_add,
          sumL_const]
        rfl
      have e2 : md 2 (sumLL (fun Y => gval a Y d) (pw (x :: U'))) = 1 := by
        rw [sum_par (fun Y => gval a Y d) nz (pw (x :: U')) (fun Y hY => (H Y hY).trans (md_of_lt h2 (by
          show nz Y < 2
          match Y with
          | [] => exact Nat.zero_lt_succ 1
          | _ :: _ => exact Nat.lt_succ_self 1)).symm)]
        exact odd_of _ (cnt1 U') ((nz_pw (x :: U')).trans (cnt1_cons x U'))
      have e3 : S0 a (x :: U') d = sumLL (fun Y => gval a Y d) (pw (x :: U')) + 2 * (a [] * cnt1 U') := by
        rw [e1, cnt1_cons]
        generalize a [] = p; generalize cnt1 U' = q; generalize sumLL (fun Y => gval a Y d) (pw (x :: U')) = r
        lib_nat
      rw [e3, md_add_mul h2, e2] at ev
      exact Nat.noConfusion ev

end LibAccCube2

#print axioms LibAccCube2.sumL_app
#print axioms LibAccCube2.sumL_map
#print axioms LibAccCube2.sumL_add
#print axioms LibAccCube2.sumL_congr
#print axioms LibAccCube2.sumL_const
#print axioms LibAccCube2.gv0_cons
#print axioms LibAccCube2.gv0_gval
#print axioms LibAccCube2.S0_cons
#print axioms LibAccCube2.S0_zero
#print axioms LibAccCube2.cube_even
#print axioms LibAccCube2.cnt1_cons
#print axioms LibAccCube2.nz_pw
#print axioms LibAccCube2.odd_of
#print axioms LibAccCube2.sum_par
#print axioms LibAccCube2.or2_deg
