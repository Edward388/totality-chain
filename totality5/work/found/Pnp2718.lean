/-
  T330 piece 2718. found/Pnp2718 -- H67 path (i), piece K6f-15e3: one round as a circuit.
  After allC (Pnp2717) the selection of Pnp2709 runs over the recorded pairs (base, point): the unary count formulas
  UYp read the wires base + j (only for j <= M and below the circuit length K, constant false otherwise), the point
  bits are constants. Starting from the first candidate, the final bit formulas carry the bits of the candidate with
  the least count (aminA_snd), which is the round's choice amin (ctrH ps) y0 pts of Pnp2685 by Pnp2716.round_cnt
  (round_val). So one round of the rounds of Pnp2685 is computed by the circuit roundC = allC ++ selection.
    * bitAt, UYp, YBp, aminA_snd, roundC, round_val.
  CIC dependence: none.
-/
import found.Pnp2717
namespace Found.Pnp2718
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2696 (V RB)
open Found.Pnp2636 (aminA amin)
open Found.Pnp2709 (sel)
open Found.Pnp2716 (cntV)
open Found.Pnp2717 (allC)

/-- Bit i of a point (false past its end). -/
def bitAt : List Bool -> Nat -> Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: y, i + 1 => bitAt y i

/-- Unary count formulas of a recorded pair, reading only wires below K. -/
def UYp (M K : Nat) (p : Prod Nat (List Bool)) (j : Nat) : V :=
  cond (Nat.blt j (M + 1) && Nat.blt (p.1 + j) K) (FmV.var (.inr (p.1 + j))) (FmV.cst false)

def YBp (p : Prod Nat (List Bool)) (i : Nat) : Bool := bitAt p.2 i

theorem aminA_snd (A : List Bool -> Nat) : forall (ys : List (Prod Nat (List Bool))) (b : Prod Nat (List Bool)),
    (aminA (fun p => A p.2) b ys).2 = aminA A b.2 (ys.map Prod.snd)
  | [], _ => rfl
  | y :: ys, b => by
    show (aminA (fun p => A p.2) (cond (Nat.ble (A b.2) (A y.2)) b y) ys).2 =
      aminA A (cond (Nat.ble (A b.2) (A y.2)) b.2 y.2) (ys.map Prod.snd)
    rw [aminA_snd A ys]
    cases Nat.ble (A b.2) (A y.2) <;> rfl

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W0 : List (List Nat))
  (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

/-- One round: the candidates' counts, then the selection from the first candidate. -/
def roundC (C : Circ) (y1 : List Bool) (ys : List (List Bool)) : Circ :=
  (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1 ++
    (sel M k (UYp M (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1.length) YBp
      (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1.length
      (UYp M (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1.length
        (Found.Pnp2717.baseOf n L l f Cf k base W0 ps g hh M C y1, y1))
      (fun i => FmV.cst (bitAt y1 i))
      (allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y1)).2).1

/-- Its final bit formulas. -/
def roundB (C : Circ) (y1 : List Bool) (ys : List (List Bool)) : Nat -> V :=
  (sel M k (UYp M (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1.length) YBp
      (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1.length
      (UYp M (allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C).1.length
        (Found.Pnp2717.baseOf n L l f Cf k base W0 ps g hh M C y1, y1))
      (fun i => FmV.cst (bitAt y1 i))
      (allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y1)).2).2.2

theorem uy_val (x : Nat -> Bool) (vs : List Bool) (p : Prod Nat (List Bool)) (c : Nat) (hc : c ≤ M)
    (hv : forall j, j < M + 1 -> p.1 + j < vs.length /\ rdW vs (p.1 + j) = Nat.ble j c) :
    forall j, evV (rdV x vs) (UYp M vs.length p j) = Nat.ble j c := by
  intro j
  unfold UYp
  cases e : Nat.blt j (M + 1) with
  | false => exact (Found.Pnp2709.ble_big j c M hc e).symm
  | true =>
    have hj : j < M + 1 := Nat.le_of_ble_eq_true e
    rw [show Nat.blt (p.1 + j) vs.length = true from Nat.ble_eq_true_of_le (hv j hj).1]
    exact (hv j hj).2

theorem uy_rb (K : Nat) (p : Prod Nat (List Bool)) (j : Nat) : RB K (UYp M K p j) := by
  unfold UYp
  cases e1 : Nat.blt j (M + 1) with
  | false => exact True.intro
  | true =>
    cases e2 : Nat.blt (p.1 + j) K with
    | false => exact True.intro
    | true => exact Nat.le_of_ble_eq_true e2

/-- **One round as a circuit.** -/
theorem round_val (hC : Found.Pnp2679.CSpec n L l f Cf) (x : Nat -> Bool) (C0 : Circ)
    (hWk : forall ws, List.Mem ws W0 -> ws.length = k)
    (hWK : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W0.map (Found.Pnp2712.readW x (evalC x C0)) = ps)
    (ho : forall (y : List Bool) m, (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (C : Circ) (hC0 : Exists fun rest => evalC x C = evalC x C0 ++ rest) (c : Nat) (y0 y1 : List Bool) (ys : List (List Bool))
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = k) :
    forall i, i < k -> evV (rdV x (evalC x (roundC n L l f Cf k base W0 ps g hh M C y1 ys))) (roundB n L l f Cf k base W0 ps g hh M C y1 ys i) =
      bitAt (amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys)) i := by
  intro i hi
  obtain ⟨_, hmap, hall⟩ := Found.Pnp2717.all_val n L l f Cf k base W0 ps g hh M hC x C0 hWk hWK hx hP ho hT (y1 :: ys) C hC0 hyk
  generalize hF : allC n L l f Cf k base W0 ps g hh M (y1 :: ys) C = F at hmap hall
  have hF2 : F.2 = (Found.Pnp2717.baseOf n L l f Cf k base W0 ps g hh M C y1, y1) ::
      (allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y1)).2 := by
    rw [<- hF]; rfl
  generalize hR : (allC n L l f Cf k base W0 ps g hh M ys (Found.Pnp2717.candOf n L l f Cf k base W0 ps g hh M C y1)).2 = R at hF2
  generalize hp1 : (Found.Pnp2717.baseOf n L l f Cf k base W0 ps g hh M C y1, y1) = p1 at hF2
  have hRC : roundC n L l f Cf k base W0 ps g hh M C y1 ys =
      F.1 ++ (sel M k (UYp M F.1.length) YBp F.1.length (UYp M F.1.length p1) (fun i => FmV.cst (bitAt y1 i)) R).1 := by
    unfold roundC; rw [hF, hR, hp1]
  have hRB : roundB n L l f Cf k base W0 ps g hh M C y1 ys =
      (sel M k (UYp M F.1.length) YBp F.1.length (UYp M F.1.length p1) (fun i => FmV.cst (bitAt y1 i)) R).2.2 := by
    unfold roundB; rw [hF, hR, hp1]
  rw [hRC, hRB, Found.Pnp679.evalC_app]
  have hK : (evalC x F.1).length = F.1.length := Found.Pnp2697.len_evalC x F.1
  have hmemF : forall p, List.Mem p F.2 -> forall j, evV (rdV x (evalC x F.1)) (UYp M F.1.length p j) =
      Nat.ble j (cntV n L l M hh f g ps p.2) := by
    intro p hp
    have := uy_val M x (evalC x F.1) p (cntV n L l M hh f g ps p.2) (Found.Pnp2646.cntB_le _ M) (hall p hp)
    rw [hK] at this
    exact this
  have hp1y : p1.2 = y1 := by rw [<- hp1]
  have hsel := Found.Pnp2709.sel_val M k (UYp M F.1.length) YBp x (fun p => cntV n L l M hh f g ps p.2) YBp
    (fun _ _ => rfl) R F.1.length (evalC x F.1) (UYp M F.1.length p1) (fun i => FmV.cst (bitAt y1 i)) p1 hK
    (Found.Pnp2646.cntB_le _ M) (fun _ _ => Found.Pnp2646.cntB_le _ M)
    (uy_rb M F.1.length p1) (fun _ => True.intro) (uy_rb M F.1.length)
    (hmemF p1 (by rw [hF2]; exact .head _))
    (fun i _ => by show bitAt y1 i = bitAt p1.2 i; rw [hp1y])
    (fun p hp => hmemF p (by rw [hF2]; exact .tail _ hp))
  rw [hsel.2 i hi]
  show bitAt (aminA (fun p => cntV n L l M hh f g ps p.2) p1 R).2 i = _
  rw [aminA_snd, Found.Pnp2716.round_cnt]
  have hRs : R.map Prod.snd = ys := by
    have h1 : F.2.map Prod.snd = y1 :: ys := hmap
    rw [hF2] at h1
    exact congrArg List.tail h1
  rw [hRs, hp1y]
  rfl
end

end Found.Pnp2718

#print axioms Found.Pnp2718.aminA_snd
#print axioms Found.Pnp2718.uy_val
#print axioms Found.Pnp2718.uy_rb
#print axioms Found.Pnp2718.round_val
