/-
  lib/SmithCheck.lean — T46 shared library (Boolean Smith-form certificates for integer determinants):
    nthI, matL         integer matrices given as lists of rows (missing entries are 0)
    allLt, allLt_spec  Boolean "for all i < n"
    mmul_congr         U·X and U·Y agree on i < n when X, Y agree on rows < n
    smithB             one Boolean: U·U′ = I, V·V′ = I, P·V = W, U·W = D, D lower triangular (all on n × n)
    smith_check        smithB … = true  ⇒  det P = ±Π D_ii          (LibSmithDet.smith_det_int)
    smith_check_ne     … and every D_ii ≠ 0 (Boolean)  ⇒  det P ≠ 0
    smith_check_unit   … and every D_ii = ±1 (Boolean)  ⇒  det P = ±1   (perfect pairing)
    test3              a 3 × 3 example by decide
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SmithDet
import lib.Binom

namespace LibSmithCheck
open DetChain LibRing LibSum LibSemi LibMat LibDet LibInt LibSmithDet

def nthI : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => nthI xs j

def nthR : List (List Int) → Nat → List Int
  | [], _ => []
  | r :: _, 0 => r
  | _ :: rs, i + 1 => nthR rs i

def matL (A : List (List Int)) : Nat → Nat → Int := fun i j => nthI (nthR A i) j

def allLt (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allLt f n && f n

theorem and_split {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | true => exact ⟨rfl, h⟩
  | false => exact Bool.noConfusion h

theorem allLt_spec (f : Nat → Bool) : ∀ n, allLt f n = true → ∀ i, i < n → f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := and_split h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl e => rw [e]; exact h2
    | inr l => exact allLt_spec f n h1 i l

theorem mmul_congr (n : Nat) (U X Y : Nat → Nat → Int) (i k : Nat) (h : ∀ j, j < n → X j k = Y j k) :
    mmul (toSemi intR) n U X i k = mmul (toSemi intR) n U Y i k :=
  sum_ext_mem (toSemi intR) _ _ (rng n) (fun j hj => by
    show intR.mul (U i j) (X j k) = intR.mul (U i j) (Y j k)
    rw [h j (LibBinom.mem_rng hj)])

theorem or_split {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

def eqB (a b : Int) : Bool := decide (a = b)

theorem of_eqB {a b : Int} (h : eqB a b = true) : a = b := of_decide_eq_true h

/-- The certificate check at entry (i, k). -/
def entryB (n : Nat) (U U' P V V' W D : List (List Int)) (i k : Nat) : Bool :=
  eqB (mmul (toSemi intR) n (matL U) (matL U') i k) (idM intR i k) &&
  eqB (mmul (toSemi intR) n (matL V) (matL V') i k) (idM intR i k) &&
  eqB (mmul (toSemi intR) n (matL P) (matL V) i k) (matL W i k) &&
  eqB (mmul (toSemi intR) n (matL U) (matL W) i k) (matL D i k) &&
  (!(Nat.blt i k) || eqB (matL D i k) 0)

def smithB (n : Nat) (U U' P V V' W D : List (List Int)) : Bool :=
  allLt (fun i => allLt (fun k => entryB n U U' P V V' W D i k) n) n

theorem entry_of (n : Nat) (U U' P V V' W D : List (List Int)) (h : smithB n U U' P V V' W D = true)
    (i k : Nat) (hi : i < n) (hk : k < n) : entryB n U U' P V V' W D i k = true :=
  allLt_spec _ n (allLt_spec _ n h i hi) k hk

/-- **Boolean Smith certificate ⇒ det P = ±Π D_ii.** -/
theorem smith_check (n : Nat) (U U' P V V' W D : List (List Int)) (h : smithB n U U' P V V' W D = true) :
    det intR n (matL P) = diagProd intR (matL D) n ∨ det intR n (matL P) = -diagProd intR (matL D) n := by
  have E := entry_of n U U' P V V' W D h
  have hU : ∀ i k, i < n → k < n → mmul (toSemi intR) n (matL U) (matL U') i k = idM intR i k := fun i k hi hk =>
    of_eqB (and_split (and_split (and_split (and_split (E i k hi hk)).1).1).1).1
  have hV : ∀ i k, i < n → k < n → mmul (toSemi intR) n (matL V) (matL V') i k = idM intR i k := fun i k hi hk =>
    of_eqB (and_split (and_split (and_split (and_split (E i k hi hk)).1).1).1).2
  have hW : ∀ i k, i < n → k < n → mmul (toSemi intR) n (matL P) (matL V) i k = matL W i k := fun i k hi hk =>
    of_eqB (and_split (and_split (and_split (E i k hi hk)).1).1).2
  have hD0 : ∀ i k, i < n → k < n → mmul (toSemi intR) n (matL U) (matL W) i k = matL D i k := fun i k hi hk =>
    of_eqB (and_split (and_split (E i k hi hk)).1).2
  have hM : ∀ i k, i < n → k < n →
      mmul (toSemi intR) n (matL U) (mmul (toSemi intR) n (matL P) (matL V)) i k = matL D i k := fun i k hi hk => by
    rw [mmul_congr n (matL U) _ (matL W) i k (fun j hj => hW j k hj hk)]
    exact hD0 i k hi hk
  have hT : ∀ i j, i < j → j < n → matL D i j = 0 := fun i j hij hj => by
    have t := (and_split (E i j (Nat.lt_trans hij hj) hj)).2
    have b : Nat.blt i j = true := Nat.le_of_lt_succ (Nat.succ_lt_succ hij) |> fun x => Nat.ble_eq_true_of_le x
    rw [b] at t
    exact of_eqB t
  exact smith_det_int n (matL U) (matL U') (matL P) (matL V) (matL V') (matL D) hU hV hM hT

def diagNZ (D : List (List Int)) (n : Nat) : Bool := allLt (fun i => !(eqB (matL D i i) 0)) n
def diagPM (D : List (List Int)) (n : Nat) : Bool := allLt (fun i => eqB (matL D i i) 1 || eqB (matL D i i) (-1)) n

theorem ne_of_not_eqB {a b : Int} (h : (!(eqB a b)) = true) : a ≠ b := fun e => by
  have t : eqB a b = true := decide_eq_true e
  rw [t] at h; exact Bool.noConfusion h

/-- **Boolean Smith certificate with nonzero diagonal ⇒ det P ≠ 0.** -/
theorem smith_check_ne (n : Nat) (U U' P V V' W D : List (List Int)) (h : smithB n U U' P V V' W D = true)
    (hd : diagNZ D n = true) : det intR n (matL P) ≠ 0 := by
  have hne := diag_ne_zero intR int_noZD one_ne_zero_int n (matL D)
    (fun i hi => ne_of_not_eqB (allLt_spec _ n hd i hi))
  cases smith_check n U U' P V V' W D h with
  | inl e => rw [e]; exact hne
  | inr e => rw [e]; exact neg_ne_zero_int hne

/-- **Boolean Smith certificate with unit diagonal ⇒ det P = ±1 (perfect pairing).** -/
theorem smith_check_unit (n : Nat) (U U' P V V' W D : List (List Int)) (h : smithB n U U' P V V' W D = true)
    (hd : diagPM D n = true) : det intR n (matL P) = 1 ∨ det intR n (matL P) = -1 := by
  have hu := diag_unit n (matL D) (fun i hi => by
    cases or_split (allLt_spec _ n hd i hi) with
    | inl e => exact Or.inl (of_eqB e)
    | inr e => exact Or.inr (of_eqB e))
  cases smith_check n U U' P V V' W D h with
  | inl e => rw [e]; exact hu
  | inr e =>
    rw [e]
    cases hu with
    | inl e1 => rw [e1]; exact Or.inr rfl
    | inr e1 => rw [e1]; exact Or.inl rfl

/-- Example: P = [[2,1,0],[1,1,0],[0,0,3]], V = [[1,-1,0],[-1,2,0],[0,0,1]], P·V = diag(1,1,3), U = I: det P = ±3, ≠ 0. -/
theorem test3 : smithB 3 [[1,0,0],[0,1,0],[0,0,1]] [[1,0,0],[0,1,0],[0,0,1]] [[2,1,0],[1,1,0],[0,0,3]]
    [[1,-1,0],[-1,2,0],[0,0,1]] [[2,1,0],[1,1,0],[0,0,1]] [[1,0,0],[0,1,0],[0,0,3]] [[1,0,0],[0,1,0],[0,0,3]] = true := by
  decide

theorem test3_ne : det intR 3 (matL [[2,1,0],[1,1,0],[0,0,3]]) ≠ 0 :=
  smith_check_ne 3 _ _ _ _ _ _ _ test3 (by decide)

end LibSmithCheck

#print axioms LibSmithCheck.allLt_spec
#print axioms LibSmithCheck.mmul_congr
#print axioms LibSmithCheck.smith_check
#print axioms LibSmithCheck.smith_check_ne
#print axioms LibSmithCheck.smith_check_unit
#print axioms LibSmithCheck.test3
#print axioms LibSmithCheck.test3_ne

#print axioms LibSmithCheck.and_split
#print axioms LibSmithCheck.or_split
#print axioms LibSmithCheck.of_eqB
#print axioms LibSmithCheck.entry_of
#print axioms LibSmithCheck.ne_of_not_eqB
