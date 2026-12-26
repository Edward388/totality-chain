/-
  T330 piece 2920. found/Pnp2920 -- cell 3, step C2e-3c: the long-division step program, first two phases.
  divS (68 instructions, registers R = 21, T = 22, A = 23, B = 24, NM = 25, C2 = 26, S = 27 and the constant C = 40)
  does one step red m (2 r + b) of Pnp2916 after b has been pushed onto R. Phase A (phA, 0 -> 25): R is turned over
  onto T, its top bit (a zero) dropped, T copied onto A and B, and the constant C (notL M, most significant bit on
  top) copied onto NM and restored. Phase B (phB, 25 -> 48): the adder of Pnp2881 with carry-in true adds A and NM
  onto S. The choice made from the top bit of S is Pnp2921.
    * preD, postD, divS, len_snoc, rr, app_nil', rr0, lenR, fAdd, phA, phB.
  CIC dependence: none.
-/
import found.Pnp2881
import found.Pnp2883
import found.Pnp2917
import found.Pnp2918
import found.Pnp2919
import lib.Semi
namespace Found.Pnp2920
set_option autoImplicit false
open Found.Pnp20 (Ins upd nthI revApp upd_same upd_other)
open Found.Pnp2879 (RunsI runsI_seq run1I_jmp run1I_pop0 run1I_pop1 run1I_popE run1I_push)
open Found.Pnp2882 (shiftL)
open Found.Pnp2883 (FragAt fragAt_head fragAt_skip runsI_fragI len_revApp)
open Found.Pnp2872 (addBits addP)
open Found.Pnp2881 (add_run)
open Found.Pnp2917 (notL len_notL)
open Found.Pnp2918 (mv1_run mv2_run)

/-- the instructions before the adder (0 .. 25). -/
def preD : List Ins :=
  [.pop 21 5 1 3, .push 22 false, .jmp 0, .push 22 true, .jmp 0,
   .pop 22 6 6 6,
   .pop 22 13 7 10, .push 23 false, .push 24 false, .jmp 6, .push 23 true, .push 24 true, .jmp 6,
   .pop 40 20 14 17, .push 25 false, .push 26 false, .jmp 13, .push 25 true, .push 26 true, .jmp 13,
   .pop 26 25 21 23, .push 40 false, .jmp 20, .push 40 true, .jmp 20,
   .jmp 37]

/-- the instructions after the adder (48 .. 67). -/
def postD : List Ins :=
  [.pop 27 49 49 57,
   .push 27 false,
   .pop 27 55 51 53, .push 21 false, .jmp 50, .push 21 true, .jmp 50,
   .pop 24 56 55 55,
   .jmp 68,
   .pop 27 58 57 57,
   .pop 24 63 59 61, .push 22 false, .jmp 58, .push 22 true, .jmp 58,
   .pop 22 68 64 66, .push 21 false, .jmp 63, .push 21 true, .jmp 63]

/-- **one long-division step; exit 68.** -/
def divS : List Ins := preD ++ (shiftL 26 (addP 23 25 27) ++ postD)

theorem len_snoc (c : Bool) : forall (L : List Bool), (L ++ [c]).length = L.length + 1
  | [] => rfl
  | _ :: L => congrArg (fun t => t + 1) (len_snoc c L)

theorem rr : forall (l a b : List Bool), revApp (revApp l a) b = revApp a (l ++ b)
  | [], _, _ => rfl
  | c :: l, a, b => rr l (c :: a) b

theorem app_nil' : forall (l : List Bool), l ++ [] = l
  | [] => rfl
  | c :: l => congrArg (List.cons c) (app_nil' l)

theorem rr0 (l : List Bool) : revApp (revApp l []) [] = l := by
  rw [rr]
  exact app_nil' l

theorem lenR (l : List Bool) : (revApp l []).length = l.length := by
  rw [len_revApp]
  rfl

theorem fAdd : Found.Pnp21.Frag divS 26 (addP 23 25 27) := by
  have f := fragAt_skip preD _ 0 26 (addP 23 25 27) (fragAt_head 26 (addP 23 25 27) postD)
  exact f

/-- **Phase A: turn R over, drop its top zero, copy onto A and B, copy the constant onto NM.** -/
theorem phA (W : Nat) (b : Bool) (r1 M : List Bool) (hr : r1.length = W) (hM : M.length = W + 1)
    (x : Nat -> List Bool) (h21 : x 21 = (b :: r1) ++ [false]) (h22 : x 22 = []) (h23 : x 23 = [])
    (h24 : x 24 = []) (h25 : x 25 = []) (h26 : x 26 = []) (h40 : x 40 = revApp (notL M) []) :
    Exists fun y : Nat -> List Bool => RunsI divS (14 * W + 22) 0 x 25 y /\ y 21 = [] /\ y 22 = [] /\
      y 23 = b :: r1 /\ y 24 = b :: r1 /\ y 25 = notL M /\ y 26 = [] /\ y 40 = revApp (notL M) [] /\
      (forall i, Nat.beq i 21 = false -> Nat.beq i 22 = false -> Nat.beq i 23 = false -> Nat.beq i 24 = false ->
        Nat.beq i 25 = false -> Nat.beq i 26 = false -> Nat.beq i 40 = false -> y i = x i) := by
  have ⟨x1, q1, a21, a22, ao⟩ := mv1_run divS 0 21 22 rfl rfl rfl rfl rfl rfl _ x h21
  rw [h22, Found.Pnp2919.revApp_snoc] at a22
  have a22' : x1 22 = false :: revApp (b :: r1) [] := a22
  have q2 := run1I_pop0 divS 5 22 6 6 6 rfl x1 _ a22'
  let x2 := upd x1 22 (revApp (b :: r1) [])
  have b22 : x2 22 = revApp (b :: r1) [] := upd_same x1 22 _
  have bo : forall i, Nat.beq i 22 = false -> x2 i = x1 i := fun i hi => upd_other x1 22 i _ hi
  have ⟨x3, q3, c22, c23, c24, co⟩ := mv2_run divS 6 22 23 24 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ x2 b22
  have e23 : x2 23 = [] := (bo 23 rfl).trans ((ao 23 rfl rfl).trans h23)
  have e24 : x2 24 = [] := (bo 24 rfl).trans ((ao 24 rfl rfl).trans h24)
  rw [e23, rr0] at c23
  rw [e24, rr0] at c24
  have e40 : x3 40 = revApp (notL M) [] := (co 40 rfl rfl rfl).trans ((bo 40 rfl).trans ((ao 40 rfl rfl).trans h40))
  have ⟨x4, q4, d40, d25, d26, dO⟩ := mv2_run divS 13 40 25 26 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl _ x3 e40
  have e25 : x3 25 = [] := (co 25 rfl rfl rfl).trans ((bo 25 rfl).trans ((ao 25 rfl rfl).trans h25))
  have e26 : x3 26 = [] := (co 26 rfl rfl rfl).trans ((bo 26 rfl).trans ((ao 26 rfl rfl).trans h26))
  rw [e25, rr0] at d25
  rw [e26, rr0] at d26
  have ⟨x5, q5, f26, f40, fO⟩ := mv1_run divS 20 26 40 rfl rfl rfl rfl rfl rfl _ x4 d26
  rw [d40] at f40
  have all := runsI_seq _ _ _ 0 20 25 x x4 x5 (runsI_seq _ _ _ 0 13 20 x x3 x4
    (runsI_seq _ _ _ 0 6 13 x x2 x3 (runsI_seq _ _ 1 0 5 6 x x1 x2 q1 q2) q3) q4) q5
  have L1 : ((b :: r1) ++ [false]).length = W + 2 := by rw [len_snoc]; exact congrArg (fun t => t + 1 + 1) hr
  have L2 : (revApp (b :: r1) []).length = W + 1 := by rw [lenR]; exact congrArg (fun t => t + 1) hr
  have L3 : (revApp (notL M) []).length = W + 1 := by rw [lenR, len_notL]; exact hM
  have L4 : (notL M).length = W + 1 := by rw [len_notL]; exact hM
  rw [L1, L2, L3, L4] at all
  have e : 3 * (W + 2) + 1 + 1 + (4 * (W + 1) + 1) + (4 * (W + 1) + 1) + (3 * (W + 1) + 1) = 14 * W + 22 := by
    lib_nat
  rw [e] at all
  refine ⟨x5, all, ?_, ?_, ?_, ?_, ?_, f26, f40, ?_⟩
  · rw [fO 21 rfl rfl, dO 21 rfl rfl rfl, co 21 rfl rfl rfl, bo 21 rfl]; exact a21
  · rw [fO 22 rfl rfl, dO 22 rfl rfl rfl]; exact c22
  · rw [fO 23 rfl rfl, dO 23 rfl rfl rfl]; exact c23
  · rw [fO 24 rfl rfl, dO 24 rfl rfl rfl]; exact c24
  · rw [fO 25 rfl rfl]; exact d25
  · intro i i21 i22 i23 i24 i25 i26 i40
    rw [fO i i26 i40, dO i i40 i25 i26, co i i22 i23 i24, bo i i22, ao i i21 i22]

/-- **Phase B: the adder with carry-in true.** -/
theorem phB (A N : List Bool) (hl : A.length = N.length) (x : Nat -> List Bool)
    (h23 : x 23 = A) (h25 : x 25 = N) (h27 : x 27 = []) :
    Exists fun y : Nat -> List Bool => RunsI divS (1 + (4 * A.length + 1)) 25 x 48 y /\
      y 27 = revApp (addBits true A N) [] /\ y 23 = [] /\ y 25 = [] /\
      (forall i, Nat.beq i 23 = false -> Nat.beq i 25 = false -> Nat.beq i 27 = false -> y i = x i) := by
  have j := run1I_jmp divS 25 37 rfl x
  have ⟨y, q, ys, ya, yb, yo⟩ := add_run 23 25 27 rfl rfl rfl A N true [] x hl h23 h25 h27
  have q' := runsI_fragI divS 26 (addP 23 25 27) fAdd _ _ _ x y q
  exact ⟨y, runsI_seq _ 1 _ 25 37 48 x x y j q', ys, ya, yb, yo⟩

end Found.Pnp2920

#print axioms Found.Pnp2920.len_snoc
#print axioms Found.Pnp2920.rr
#print axioms Found.Pnp2920.app_nil'
#print axioms Found.Pnp2920.rr0
#print axioms Found.Pnp2920.lenR
#print axioms Found.Pnp2920.fAdd
#print axioms Found.Pnp2920.phA
#print axioms Found.Pnp2920.phB
