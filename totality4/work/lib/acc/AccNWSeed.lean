/-
  lib/acc/AccNWSeed.lean — T46 shared library, P vs NP cell 4 (A3-EW), PRG counting side: the seed layout of the
  Nisan–Wigderson reconstruction for the explicit generator AccNWGen (q = n + 1). The input y is written on the design
  set of pi (position x·q + pi(x)), every other seed position keeps a fixed bit w t. Then the output bit of any pj reads,
  at its point x, the input bit y_x when pj(x) = pi(x) and the fixed bit otherwise; so it is a function of y at the
  agreement points agrQ pi pj only (fewer than k of them by AccNWFq.nw_design_fp).
    seedF, genF, bt_gen               the seed as a function and as a list of length q·q
    evq_lt, md_pos, dv_pos            pi(x) < q, md q (x·q + e) = e, dv q (x·q + e) = x
    seed_at                           value of the seed at a point of S_pj
    agrQ, fillQ, fill_eq              the local view of S_pj (seed bits at its points) is refilled from the values of y
                                      at the agreement points: fillQ … (valsN (asgB y) (agrQ pi pj l)) = view
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccNWAssemble

namespace LibAccNWSeed
open LibMod LibAccPrgLink LibAccNWGen LibAccAFTable LibAccEwDegOps LibAccEwAF2

variable (n : Nat)

def seedF (pi : List Nat) (y : List Bool) (w : Nat → Bool) (t : Nat) : Bool :=
  match Nat.decEq (md (n + 1) t) (evq (n + 1) pi (dv (n + 1) t)) with
  | isTrue _ => bt (dv (n + 1) t) y
  | isFalse _ => w t

def genF (g : Nat → Bool) (s : Nat) : Nat → List Bool
  | 0 => []
  | N + 1 => g s :: genF g (s + 1) N

omit n in
theorem bt_gen (g : Nat → Bool) : ∀ (N s t : Nat), t < N → bt t (genF g s N) = g (s + t)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, s, 0, _ => rfl
  | N + 1, s, t + 1, h => by
    show bt t (genF g (s + 1) N) = g (s + (t + 1))
    rw [bt_gen g N (s + 1) t (Nat.lt_of_succ_lt_succ h), Nat.add_right_comm, Nat.add_assoc]

theorem evq_lt (p : List Nat) (x : Nat) : evq (n + 1) p x < n + 1 := by
  cases p with
  | nil => exact Nat.succ_pos n
  | cons c p => exact Nat.mod_lt _ (Nat.succ_pos n)

theorem md_pos (x e : Nat) (he : e < n + 1) : md (n + 1) (x * (n + 1) + e) = e :=
  (md_unique he (show x * (n + 1) + e = (n + 1) * x + e by lib_nat)).1

theorem dv_pos (x e : Nat) (he : e < n + 1) : dv (n + 1) (x * (n + 1) + e) = x :=
  (md_unique he (show x * (n + 1) + e = (n + 1) * x + e by lib_nat)).2

/-- **The seed at a point of S_pj.** -/
theorem seed_at (pi pj : List Nat) (y : List Bool) (w : Nat → Bool) (x : Nat) :
    seedF n pi y w (x * (n + 1) + evq (n + 1) pj x) =
      (match Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
      | isTrue _ => bt x y
      | isFalse _ => w (x * (n + 1) + evq (n + 1) pj x)) := by
  unfold seedF
  have hm := md_pos n x _ (evq_lt n pj x)
  have hv := dv_pos n x _ (evq_lt n pj x)
  cases h1 : Nat.decEq (md (n + 1) (x * (n + 1) + evq (n + 1) pj x)) (evq (n + 1) pi (dv (n + 1) (x * (n + 1) + evq (n + 1) pj x))) with
  | isTrue e1 =>
    have e1' : evq (n + 1) pj x = evq (n + 1) pi x := by rw [hm, hv] at e1; exact e1
    cases h2 : Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
    | isTrue _ => show bt (dv (n + 1) (x * (n + 1) + evq (n + 1) pj x)) y = bt x y; rw [hv]
    | isFalse n2 => exact absurd e1' n2
  | isFalse n1 =>
    cases h2 : Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
    | isTrue e2 => exact absurd (by rw [hm, hv]; exact e2) n1
    | isFalse _ => rfl

def agrQ (pi pj : List Nat) : List Nat → List Nat
  | [] => []
  | x :: l => match Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
    | isTrue _ => x :: agrQ pi pj l
    | isFalse _ => agrQ pi pj l

/-- refill the local view of S_pj from the values at the agreement points. -/
def fillQ (pi pj : List Nat) (w : Nat → Bool) : List Nat → List Bool → List Bool
  | [], _ => []
  | x :: l, vals => match Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
    | isTrue _ => LibAccPrgTable.hd' vals :: fillQ pi pj w l (vals.drop 1)
    | isFalse _ => w (x * (n + 1) + evq (n + 1) pj x) :: fillQ pi pj w l vals

omit n in
theorem projB_bt : ∀ (i : Nat) (y : List Bool), projB i y = bt i y
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i + 1, _ :: y => projB_bt i y

theorem fill_eq (pi pj : List Nat) (y : List Bool) (w : Nat → Bool) : ∀ l : List Nat,
    fillQ n pi pj w l (valsN (asgB y) (agrQ n pi pj l)) =
      mpN (fun x => seedF n pi y w (x * (n + 1) + evq (n + 1) pj x)) l
  | [] => rfl
  | x :: l => by
    show fillQ n pi pj w (x :: l) (valsN (asgB y) (match Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
      | isTrue _ => x :: agrQ n pi pj l
      | isFalse _ => agrQ n pi pj l)) = seedF n pi y w (x * (n + 1) + evq (n + 1) pj x) :: mpN _ l
    rw [seed_at]
    cases hd : Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
    | isTrue e =>
      show (match Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
        | isTrue _ => LibAccPrgTable.hd' (asgB y x :: valsN (asgB y) (agrQ n pi pj l)) ::
            fillQ n pi pj w l ((asgB y x :: valsN (asgB y) (agrQ n pi pj l)).drop 1)
        | isFalse _ => w (x * (n + 1) + evq (n + 1) pj x) :: fillQ n pi pj w l (asgB y x :: valsN (asgB y) (agrQ n pi pj l))) = _
      rw [hd]
      show asgB y x :: fillQ n pi pj w l (valsN (asgB y) (agrQ n pi pj l)) = bt x y :: _
      rw [fill_eq pi pj y w l]
      exact congrArg (· :: _) (projB_bt x y)
    | isFalse ne =>
      show (match Nat.decEq (evq (n + 1) pj x) (evq (n + 1) pi x) with
        | isTrue _ => LibAccPrgTable.hd' (valsN (asgB y) (agrQ n pi pj l)) ::
            fillQ n pi pj w l ((valsN (asgB y) (agrQ n pi pj l)).drop 1)
        | isFalse _ => w (x * (n + 1) + evq (n + 1) pj x) :: fillQ n pi pj w l (valsN (asgB y) (agrQ n pi pj l))) = _
      rw [hd]
      show _ :: fillQ n pi pj w l (valsN (asgB y) (agrQ n pi pj l)) = _
      rw [fill_eq pi pj y w l]

end LibAccNWSeed

#print axioms LibAccNWSeed.bt_gen
#print axioms LibAccNWSeed.evq_lt
#print axioms LibAccNWSeed.md_pos
#print axioms LibAccNWSeed.dv_pos
#print axioms LibAccNWSeed.seed_at
#print axioms LibAccNWSeed.projB_bt
#print axioms LibAccNWSeed.fill_eq
