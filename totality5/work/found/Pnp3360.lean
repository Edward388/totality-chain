/-
  T330 piece 3360. found/Pnp3360 -- H67 route (i), near-linear decider, step (b3a) of the scan plan: preparing one call.
  Between two bodies of the table scan the state v lives in a register S, the call registers from s on are empty and the
  clock register C is empty. The preparation moves v through T into the call's input register Y (two moves, so Y holds v
  again, rev_rev), pushes the table bit b onto Y, and writes the clock onesC m into C (emit). It takes
  (3 |v| + 1) + (3 |v| + 1) + 1 + m steps and leaves Y = b :: v, C = onesC m, S and T empty, every other register as it
  was (prep_run). With Y = 13 + s and the call region empty this is exactly the input that call_comp (Pnp3354) asks for
  (inp_ok).
    * pushAll_ones, prep_run, inp_ok.
  CIC dependence: none.
-/
import found.Pnp3354
import found.Pnp2869
import found.Pnp24
import found.Owf147
namespace Found.Pnp3360
set_option autoImplicit false
open Found.Pnp20 (Ins upd upd_same upd_other move revApp beq_refl')
open Found.Pnp21 (Frag Runs runs_seq emit pushAll frag_emit_run)
open Found.Pnp59 (inpR)
open Found.Owf126 (onesC)
open Found.Owf148 (mvR)

theorem revApp_ones : forall (m : Nat) (u : List Bool), revApp (onesC m) u = onesC m ++ u
  | 0, _ => rfl
  | m + 1, u => (revApp_ones m (true :: u)).trans (ones_snoc m u)
where ones_snoc : forall (m : Nat) (u : List Bool), onesC m ++ (true :: u) = true :: (onesC m ++ u)
  | 0, _ => rfl
  | m + 1, u => congrArg (List.cons true) (ones_snoc m u)

theorem pushAll_ones (x : Nat -> List Bool) (C m : Nat) (hC : x C = []) (i : Nat) :
    pushAll x C (onesC m) i = upd x C (onesC m) i :=
  (Found.Pnp24.pushAll_eq C (onesC m) x i).trans (by rw [hC, revApp_ones, Found.Owf125.app_nil'])

/-- **the preparation of one call.** -/
theorem prep_run (prog : List Ins) (z S T Y C m : Nat) (b : Bool)
    (h1 : Frag prog z (move S T)) (h2 : Frag prog (z + 5) (move T Y))
    (h3 : Found.Pnp20.nthI prog (z + 10) = some (.push Y b)) (h4 : Frag prog (z + 11) (emit C (onesC m)))
    (hST : Nat.beq S T = false) (hTY : Nat.beq T Y = false) (hSY : Nat.beq S Y = false)
    (hCS : Nat.beq C S = false) (hCT : Nat.beq C T = false) (hCY : Nat.beq C Y = false)
    (v : List Bool) (x : Nat -> List Bool) (hS : x S = v) (hT : x T = []) (hY : x Y = []) (hC : x C = []) :
    Exists fun R => Runs prog ((3 * v.length + 1) + (3 * v.length + 1) + 1 + m) z x (z + 11 + m) R /\
      R Y = b :: v /\ R C = onesC m /\ R S = [] /\ R T = [] /\
      (forall i, Nat.beq i S = false -> Nat.beq i T = false -> Nat.beq i Y = false -> Nat.beq i C = false -> R i = x i) := by
  have hTS := Found.Pnp70.nsym S T hST
  have hYT := Found.Pnp70.nsym T Y hTY
  have hYS := Found.Pnp70.nsym S Y hSY
  have hSC := Found.Pnp70.nsym C S hCS
  have hTC := Found.Pnp70.nsym C T hCT
  have hYC := Found.Pnp70.nsym C Y hCY
  have ⟨x1, r1, e1T, e1S, e1o⟩ := mvR prog z S T h1 hST v x hS hT
  have h1Y : x1 Y = [] := (e1o Y hYS hYT).trans hY
  have ⟨x2, r2, e2Y, e2T, e2o⟩ := mvR prog (z + 5) T Y h2 hTY (revApp v []) x1 e1T h1Y
  rw [Found.Owf147.len_revApp_nil] at r2
  have r3 := Found.Pnp2869.run1_push prog (z + 10) Y b h3 x2
  have x3C : upd x2 Y (b :: x2 Y) C = [] := (upd_other x2 Y C _ hCY).trans ((e2o C hCT hCY).trans ((e1o C hCS hCT).trans hC))
  have r4 := frag_emit_run prog C (onesC m) (z + 11) (upd x2 Y (b :: x2 Y)) h4
  have hlen : (onesC m).length = m := ones_len m
  rw [hlen] at r4
  refine Exists.intro (pushAll (upd x2 Y (b :: x2 Y)) C (onesC m)) (And.intro ?_ ?_)
  · have r12 := runs_seq prog _ _ z (z + 5) (z + 10) x x1 x2 r1 r2
    have r123 := runs_seq prog _ _ z (z + 10) (z + 10 + 1) x x2 _ r12 r3
    exact runs_seq prog _ _ z (z + 10 + 1) (z + 11 + m) x _ _ r123 r4
  · have pY : pushAll (upd x2 Y (b :: x2 Y)) C (onesC m) Y = b :: v := by
      rw [pushAll_ones _ C m x3C Y, upd_other _ C Y _ hYC, upd_same, e2Y, Found.Owf125.rev_rev]
    have pC : pushAll (upd x2 Y (b :: x2 Y)) C (onesC m) C = onesC m := by
      rw [pushAll_ones _ C m x3C C, upd_same]
    have pS : pushAll (upd x2 Y (b :: x2 Y)) C (onesC m) S = [] := by
      rw [pushAll_ones _ C m x3C S, upd_other _ C S _ hSC, upd_other _ Y S _ hSY, e2o S hST hSY, e1S]
    have pT : pushAll (upd x2 Y (b :: x2 Y)) C (onesC m) T = [] := by
      rw [pushAll_ones _ C m x3C T, upd_other _ C T _ hTC, upd_other _ Y T _ hTY, e2T]
    refine And.intro pY (And.intro pC (And.intro pS (And.intro pT ?_)))
    intro i hiS hiT hiY hiC
    rw [pushAll_ones _ C m x3C i, upd_other _ C i _ hiC, upd_other _ Y i _ hiY, e2o i hiT hiY, e1o i hiS hiT]
where ones_len : forall m : Nat, (onesC m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (ones_len m)

/-- **with the call region empty, the prepared registers are the call input.** -/
theorem inp_ok (R : Nat -> List Bool) (s : Nat) (y : List Bool) (hY : R (13 + s) = y)
    (hE : forall d, Nat.beq d 13 = false -> R (d + s) = []) : forall i, R (i + s) = inpR y i := by
  intro i
  cases e : Nat.beq i 13 with
  | true =>
    have hi : i = 13 := Found.Pnp2.beq_eq i 13 e
    rw [hi]
    exact hY.trans (Found.Pnp59.inpR_13 y).symm
  | false =>
    show R (i + s) = Found.Pnp20.selR (Nat.beq i 13) y []
    rw [e]
    exact hE i e

end Found.Pnp3360

#print axioms Found.Pnp3360.revApp_ones
#print axioms Found.Pnp3360.pushAll_ones
#print axioms Found.Pnp3360.prep_run
#print axioms Found.Pnp3360.inp_ok
