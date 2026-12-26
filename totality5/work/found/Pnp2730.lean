/-
  T330 piece 2730. found/Pnp2730 -- H67 path (i), piece K6f-18d: one round, locally.
  The local form of Pnp2718.round_val: the bits of the round circuit are the bits of the chosen point
  amin (ctrH ps) y0 (y1 :: ys) when the counter spec (Pnp2727.LSpec) and the output wire bound hold at hash lengths
  m < M and at the questions (ps, y) of the candidates y (round_valL).
    * round_valL.
  CIC dependence: none.
-/
import found.Pnp2729
namespace Found.Pnp2730
set_option autoImplicit false
open Found.Pnp314 (FmV evV)
open Found.Pnp679 (Circ rdW rdV accC evalC)
open Found.Pnp2696 (V RB)
open Found.Pnp2636 (aminA amin)
open Found.Pnp2709 (sel)
open Found.Pnp2716 (cntV)
open Found.Pnp2717 (allC)
open Found.Pnp2718 (roundC roundB bitAt UYp YBp uy_val uy_rb aminA_snd)

section
variable (n L l : Nat) (f : List Bool -> Bool) (Cf : Nat -> Nat -> Prod Circ Nat) (k base : Nat) (W0 : List (List Nat))
  (ps : List (List Bool)) (g : Nat -> List (List Bool)) (hh M : Nat)

theorem round_valL (hC : forall (y : List Bool), y.length = k -> forall m, m < M -> Found.Pnp2727.LSpec n L l f Cf m (ps, y))
    (x : Nat -> Bool) (C0 : Circ)
    (hWk : forall ws, List.Mem ws W0 -> ws.length = k)
    (hWK : forall ws, List.Mem ws W0 -> forall w, List.Mem w ws -> w < C0.length)
    (hx : forall z : List Bool, z.length = k -> x (base + Found.Pnp2694.idx z) = f z)
    (hP : W0.map (Found.Pnp2712.readW x (evalC x C0)) = ps)
    (ho : forall (y : List Bool), y.length = k -> forall m, m < M -> (Cf m (Found.Pnp2679.Qof f (ps, y)).length).2 < (Cf m (Found.Pnp2679.Qof f (ps, y)).length).1.length)
    (hT : forall m z, List.Mem z (g m) -> z.length = m * (l * L + 1) + m)
    (C : Circ) (hC0 : Exists fun rest => evalC x C = evalC x C0 ++ rest) (c : Nat) (y0 y1 : List Bool) (ys : List (List Bool))
    (hyk : forall y, List.Mem y (y1 :: ys) -> y.length = k) :
    forall i, i < k -> evV (rdV x (evalC x (roundC n L l f Cf k base W0 ps g hh M C y1 ys))) (roundB n L l f Cf k base W0 ps g hh M C y1 ys i) =
      bitAt (amin (Found.Pnp2685.ctrH n L l M c hh f g ps) y0 (y1 :: ys)) i := by
  intro i hi
  obtain ⟨_, hmap, hall⟩ := Found.Pnp2729.all_valL n L l f Cf k base W0 ps g hh M hC x C0 hWk hWK hx hP ho hT (y1 :: ys) C hC0 hyk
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

end Found.Pnp2730

#print axioms Found.Pnp2730.round_valL
