/-
  lib/acc/AccB2GatesL.lean — T46 shared library, P vs NP cell 5' (round 1396). **Linear gate bound in the wall-W67
  circuit model.** A depth-2 circuit whose top reads the number of MOD_6 gates that are on, mod 6 (cntGW, any weights,
  any top map psi), and computes the second count bit on n inputs has n < 500 (G.length + 1) (b2_gatesL): the zero-sum
  selection of AccW65ZsPf gives an input on which every gate sees weighted count 0 mod 6, so the top reads the same
  number as at 0^n, while the count of ones is 2 or 3 mod 4. The list model is tied to the function model by lstS, wa,
  gat (cntW_lst, cntB_lst, cntF). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW67Stmt
import lib.acc.AccB2Gates
import lib.acc.AccUnitW
namespace LibAccB2GatesL
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccXm6W (cntGW gW cntW)
open LibAccFull1Chk (b2t)

/-- The first n values of z as a list. -/
def lstS : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, z => z 0 :: lstS n (fun i => z (i + 1))

/-- A weight list as a function (0 beyond its end). -/
def wa : List Nat → Nat → Nat
  | [], _ => 0
  | w :: ws, i => match i with
    | 0 => w
    | j + 1 => wa ws j

/-- The weight list of gate g. -/
def gat : List (List Nat × Nat) → Nat → List Nat
  | [], _ => []
  | p :: G, g => match g with
    | 0 => p.1
    | j + 1 => gat G j

theorem len_lst : ∀ (n : Nat) (z : Nat → Bool), (lstS n z).length = n
  | 0, _ => rfl
  | n + 1, z => by
    show (lstS n (fun i => z (i + 1))).length + 1 = n + 1
    rw [len_lst n]

theorem sw_cons (a : Nat → Nat) (z : Nat → Bool) : ∀ n,
    sw a z (n + 1) = sw (fun i => a (i + 1)) (fun i => z (i + 1)) n + cond (z 0) (a 0) 0
  | 0 => rfl
  | n + 1 => by
    show sw a z (n + 1) + cond (z (n + 1)) (a (n + 1)) 0 =
      (sw (fun i => a (i + 1)) (fun i => z (i + 1)) n + cond (z (n + 1)) (a (n + 1)) 0) + cond (z 0) (a 0) 0
    rw [sw_cons a z n, Nat.add_right_comm]

theorem sw_nil (z : Nat → Bool) : ∀ n, sw (wa []) z n = 0
  | 0 => rfl
  | n + 1 => by
    show sw (wa []) z n + cond (z n) 0 0 = 0
    rw [sw_nil z n]
    cases z n <;> rfl

theorem cntW_lst : ∀ (n : Nat) (ws : List Nat) (z : Nat → Bool), cntW ws (lstS n z) = sw (wa ws) z n
  | 0, [], _ => rfl
  | 0, _ :: _, _ => rfl
  | n + 1, [], z => (sw_nil z (n + 1)).symm
  | n + 1, w :: ws, z => by
    show cond (z 0) (w + cntW ws (lstS n (fun i => z (i + 1)))) (cntW ws (lstS n (fun i => z (i + 1)))) =
      sw (wa (w :: ws)) z (n + 1)
    rw [cntW_lst n ws (fun i => z (i + 1)), sw_cons (wa (w :: ws)) z n]
    show cond (z 0) (w + sw (wa ws) (fun i => z (i + 1)) n) (sw (wa ws) (fun i => z (i + 1)) n) =
      sw (wa ws) (fun i => z (i + 1)) n + cond (z 0) w 0
    cases z 0
    · rfl
    · exact Nat.add_comm _ _

theorem cntB_lst : ∀ (n : Nat) (z : Nat → Bool), LibAccB2Walsh.cntB (lstS n z) = sw (fun _ => 1) z n
  | 0, _ => rfl
  | n + 1, z => by
    show cond (z 0) (LibAccB2Walsh.cntB (lstS n (fun i => z (i + 1))) + 1)
      (LibAccB2Walsh.cntB (lstS n (fun i => z (i + 1)))) = sw (fun _ => 1) z (n + 1)
    rw [cntB_lst n (fun i => z (i + 1)), sw_cons (fun _ => 1) z n]
    cases z 0 <;> rfl

theorem cntF : ∀ (z : Nat → Bool) (n : Nat), LibAccSubXor.cntB z n = sw (fun _ => 1) z n
  | _, 0 => rfl
  | z, n + 1 => by
    show LibAccSubXor.cntB z n + cond (z n) 1 0 = sw (fun _ => 1) z n + cond (z n) 1 0
    rw [cntF z n]

theorem gval6 (t : Nat) : LibAccSymLCirc.gval (t + 6) = LibAccSymLCirc.gval t := by
  show ((!(!(!(!(!(!(LibAccB2Walsh.par t))))))) || LibAccXm3Par.triB false true true t) =
    (LibAccB2Walsh.par t || LibAccXm3Par.triB false true true t)
  cases LibAccB2Walsh.par t <;> rfl

theorem gval_mul (c : Nat) : ∀ q, LibAccSymLCirc.gval (c + 6 * q) = LibAccSymLCirc.gval c
  | 0 => rfl
  | q + 1 => by
    show LibAccSymLCirc.gval ((c + 6 * q) + 6) = _
    rw [gval6, gval_mul c q]

theorem gate_eq (ws : List Nat) (c n : Nat) (z : Nat → Bool) (h : md 6 (sw (wa ws) z n) = 0) :
    gW ws c (lstS n z) = gW ws c (lstS n (fun _ => false)) := by
  show LibAccSymLCirc.gval (cntW ws (lstS n z) + c) = LibAccSymLCirc.gval (cntW ws (lstS n (fun _ => false)) + c)
  rw [cntW_lst n ws z, cntW_lst n ws (fun _ => false), LibAccB2Gates.sw_false (wa ws) n, Nat.zero_add]
  have e := LibMod.spec 6 (sw (wa ws) z n)
  rw [h] at e
  generalize LibMod.dv 6 (sw (wa ws) z n) = d at e
  rw [e]
  show LibAccSymLCirc.gval (6 * d + c) = _
  rw [Nat.add_comm (6 * d) c, gval_mul c d]

theorem cntGW_eq (n : Nat) (z : Nat → Bool) : ∀ G : List (List Nat × Nat),
    (∀ g, g < G.length → md 6 (sw (wa (gat G g)) z n) = 0) →
    cntGW G (lstS n z) = cntGW G (lstS n (fun _ => false))
  | [], _ => rfl
  | (ws, c) :: G, h => by
    show cond (gW ws c (lstS n z)) (cntGW G (lstS n z) + 1) (cntGW G (lstS n z)) =
      cond (gW ws c (lstS n (fun _ => false))) (cntGW G (lstS n (fun _ => false)) + 1)
        (cntGW G (lstS n (fun _ => false)))
    rw [gate_eq ws c n z (h 0 (Nat.zero_lt_succ _)),
      cntGW_eq n z G (fun g hg => h (g + 1) (Nat.succ_lt_succ hg))]

/-- **b2_gatesL**: the wall-W67 model needs n < 500 (number of gates + 1) gates for the second count bit. -/
theorem b2_gatesL (n : Nat) (G : List (List Nat × Nat)) (psi : Nat → Bool)
    (hC : ∀ x : List Bool, x.length = n → psi (md 6 (cntGW G x)) = b2t (LibAccB2Walsh.cntB x)) :
    n < 500 * (G.length + 1) := by
  cases Nat.lt_or_ge n (500 * (G.length + 1)) with
  | inl q => exact q
  | inr q =>
    obtain ⟨z, hz, h23⟩ := LibAccW65ZsPf.w65zs_23 G.length n (fun g => wa (gat G g)) q
    have e1 := hC (lstS n z) (len_lst n z)
    have e0 := hC (lstS n (fun _ => false)) (len_lst n _)
    rw [cntGW_eq n z G hz, e0, cntB_lst, cntB_lst, LibAccB2Gates.sw_false, ← cntF z n] at e1
    have hb : b2t (LibAccSubXor.cntB z n) = true := by
      show (LibAccSubXor.cntB z n % 4 == 2 || LibAccSubXor.cntB z n % 4 == 3) = true
      rw [LibNatMod.mod_eq_md (show (0:Nat) < 4 by decide)]
      cases h23 with
      | inl h => rw [h]; rfl
      | inr h => rw [h]; rfl
    rw [hb] at e1
    exact absurd e1 (by decide)

end LibAccB2GatesL

#print axioms LibAccB2GatesL.lstS
#print axioms LibAccB2GatesL.wa
#print axioms LibAccB2GatesL.gat
#print axioms LibAccB2GatesL.len_lst
#print axioms LibAccB2GatesL.sw_cons
#print axioms LibAccB2GatesL.sw_nil
#print axioms LibAccB2GatesL.cntW_lst
#print axioms LibAccB2GatesL.cntB_lst
#print axioms LibAccB2GatesL.cntF
#print axioms LibAccB2GatesL.gval6
#print axioms LibAccB2GatesL.gval_mul
#print axioms LibAccB2GatesL.gate_eq
#print axioms LibAccB2GatesL.cntGW_eq
#print axioms LibAccB2GatesL.b2_gatesL
