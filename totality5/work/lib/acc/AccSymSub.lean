/-
  lib/acc/AccSymSub.lean — T46 shared library, P vs NP cell 5' (round 1211, W66fixlog / W66fixlin bridge).
  sym_sub: if some input y with exactly six ones gives every gate of G one common weight on the positions of its
  ones (allCol, ColC), then no depth-2 circuit of standard MOD_6 gates G, with any top, computes the second count bit:
  y and the all-zero input get the same gate count (cnt_eq), while e2 differs.
    getB, cntW_col (cntW ws y = v * |y| under ColC), zeros_cntW.
  With pigeonhole over the 6^s weight colourings this gives s >= log_6(n/5) gates (W66fixlog, next).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccSymFail
namespace LibAccSymSub
open LibAccB2Walsh (par cntB)
open LibAccXm6W (cntW gW cntGW)
open LibAccXm6Sep (ch2)
open LibAccE2Polar (e2)
open LibAccSqAdd (wAt)
open LibAccSymFail (par6 tri6)

/-- Position i of a Boolean list (false past the end). -/
def getB : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: x, k + 1 => getB x k

/-- y is constant-weight v for the gate ws. -/
def ColC (ws : List Nat) (y : List Bool) (v : Nat) : Prop := ∀ i, getB y i = true → wAt ws i = v

theorem cntW_col : ∀ (ws : List Nat) (y : List Bool) (v : Nat), ws.length = y.length → ColC ws y v →
    cntW ws y = v * cntB y
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => Nat.noConfusion h
  | _ :: _, [], _, h, _ => Nat.noConfusion h
  | w :: ws, b :: y, v, h, hc => by
    have ih := cntW_col ws y v (Nat.succ.inj h) (fun i hi => hc (i + 1) hi)
    show cond b (w + cntW ws y) (cntW ws y) = v * cond b (cntB y + 1) (cntB y)
    rw [ih]
    cases hb : b
    · rfl
    · have hw : w = v := hc 0 hb
      rw [hw]
      show v + v * cntB y = v * (cntB y + 1)
      generalize cntB y = k; lib_nat

theorem zeros_cntW : ∀ (ws : List Nat) (k : Nat), cntW ws (List.replicate k false) = 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: ws, k + 1 => zeros_cntW ws k

def allCol (n : Nat) (y : List Bool) : List (List Nat × Nat) → Prop
  | [] => True
  | (ws, _) :: G => ws.length = n ∧ (∃ v, ColC ws y v) ∧ allCol n y G

theorem cnt_eq (n : Nat) (y : List Bool) (hy : y.length = n) (h6 : cntB y = 6) :
    ∀ G, allCol n y G → cntGW G y = cntGW G (List.replicate n false)
  | [], _ => rfl
  | (ws, c) :: G, h => by
    obtain ⟨v, hv⟩ := h.2.1
    have ih := cnt_eq n y hy h6 G h.2.2
    have hg : gW ws c y = gW ws c (List.replicate n false) := by
      unfold gW
      rw [cntW_col ws y v (by rw [h.1, hy]) hv, h6, zeros_cntW, Nat.zero_add,
        show v * 6 + c = c + 6 * v by generalize v = a; lib_nat,
        LibAccB2Walsh.par_add c (6 * v), par6 v, tri6]
      cases par c <;> rfl
    show cond (gW ws c y) (cntGW G y + 1) (cntGW G y) =
      cond (gW ws c (List.replicate n false)) (cntGW G (List.replicate n false) + 1) (cntGW G (List.replicate n false))
    rw [ih, hg]

/-- **sym_sub.** If some input y with exactly six ones gives every gate one common weight on its ones, no depth-2
    circuit of standard MOD_6 gates G (any top) computes the second count bit. -/
theorem sym_sub (n : Nat) (G : List (List Nat × Nat)) (y : List Bool) (hy : y.length = n) (h6 : cntB y = 6)
    (hG : allCol n y G) (φ : Nat → Bool) (hc : ∀ x : List Bool, x.length = n → φ (cntGW G x) = e2 x) : False := by
  have hz : (List.replicate n false).length = n := LibAccSymFail.lenRep false n
  have h1 := hc y hy
  have h2 := hc _ hz
  rw [cnt_eq n y hy h6 G hG, h2] at h1
  have ez : e2 (List.replicate n false) = false := by
    show par (ch2 (cntB (List.replicate n false))) = false
    rw [LibAccSymFail.cntB_rep]; rfl
  have ey : e2 y = true := by
    show par (ch2 (cntB y)) = true
    rw [h6]; rfl
  rw [ez, ey] at h1
  exact Bool.noConfusion h1

end LibAccSymSub

#print axioms LibAccSymSub.sym_sub
#print axioms LibAccSymSub.cnt_eq
#print axioms LibAccSymSub.cntW_col
#print axioms LibAccSymSub.zeros_cntW
