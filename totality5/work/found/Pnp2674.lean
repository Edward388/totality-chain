/-
  T330 piece 2674. found/Pnp2674 -- H67 path (i), piece K6d-13i: the block test over l blocks is computed.
  The verifier for the counter's question must run the block test pB (Pnp2673) on each of the l blocks of length L of
  the witness and check that nothing is left. The state enc C (enc flag W) keeps the context C = enc 1^(n+1) (enc 1^L
  Q), a one-bit flag and the unread part W; one step stB ANDs the flag with the test of the first L bits and drops
  them (stB_val). After l steps the flag is the AND of the l block tests and the unread part is what is left
  (iter_stB); blocksF adds the test that nothing is left, and its bit is exactly blocksOK of Pnp2671 for the test
  w |-> pB-bit (blocksF_val, via blocks_split). blocksF is computed on every string (cf_blocksF).
    * drop_dp', blk, dropN, nilB, blocks_split, stB, stB_val, stB_shape, iter_stB, x0B, blocksF, blocksF_val, cf_stB,
      cf_x0B, cf_itB, cf_blocksF.
  CIC dependence: none.
-/
import found.Pnp2673
import found.Owf324
namespace Found.Pnp2674
set_option autoImplicit false
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp679 (rdW)
open Found.Owf1 (beqL)
open Found.Owf305 (bitv)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf37 (tk dp)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1013 (fET_le sET_le)
open Found.Pnp1049 (T)
open Found.Pnp2671 (blocksOK)
open Found.Pnp2672 (andL band_assoc and_true')
open Found.Pnp2673 (pB andL_gen rdW_bit bitv_tr)

/-- The AND of the block tests, without the end test. -/
def blk (p : List Bool -> Bool) (L : Nat) : Nat -> List Bool -> Bool
  | 0, _ => true
  | l + 1, W => p (List.take L W) && blk p L l (List.drop L W)

def dropN (L : Nat) : Nat -> List Bool -> List Bool
  | 0, W => W
  | l + 1, W => dropN L l (List.drop L W)

def nilB : List Bool -> Bool
  | [] => true
  | _ :: _ => false

theorem blocks_split (p : List Bool -> Bool) (L : Nat) : forall (l : Nat) (W : List Bool),
    blocksOK p L l W = (blk p L l W && nilB (dropN L l W))
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | l + 1, W => by
    show (p (List.take L W) && blocksOK p L l (List.drop L W)) = ((p (List.take L W) && blk p L l (List.drop L W)) && nilB (dropN L l (List.drop L W)))
    rw [blocks_split p L l, band_assoc]

/-- One step: AND the flag with the test of the first L bits, then drop them. -/
def stB (st : List Bool) : List Bool :=
  enc (fET st) (enc (andL (fET (sET st)) (pB (fET (fET st)) (fET (sET (fET st))) (sET (sET (fET st)))
      (tk (fET (sET (fET st))).length (sET (sET st))))) (dp (fET (sET (fET st))).length (sET (sET st))))

theorem stB_val (N1 Q W fl : List Bool) (L : Nat) :
    stB (enc (enc N1 (enc (tr L) Q)) (enc fl W)) = enc (enc N1 (enc (tr L) Q))
      (enc [rdW fl 0 && rdW (pB N1 (tr L) Q (List.take L W)) 0] (List.drop L W)) := by
  unfold stB
  rw [fET_enc (enc N1 (enc (tr L) Q)) (enc fl W), sET_enc (enc N1 (enc (tr L) Q)) (enc fl W),
    fET_enc N1 (enc (tr L) Q), sET_enc N1 (enc (tr L) Q), fET_enc (tr L) Q, sET_enc (tr L) Q, fET_enc fl W, sET_enc fl W,
    Found.Owf147.tr_len, andL_gen, <- Found.Owf324.take_tk, <- Found.Owf324.drop_dp]

theorem stB_shape : forall (i : Nat) (C fl W : List Bool), fl.length = 1 ->
    Exists fun fl' => Exists fun W' => iterL stB i (enc C (enc fl W)) = enc C (enc fl' W') /\ fl'.length = 1 /\ W'.length ≤ W.length
  | 0, _, fl, W, h => ⟨fl, W, rfl, h, Nat.le_refl _⟩
  | i + 1, C, fl, W, _ => by
    have e : stB (enc C (enc fl W)) = enc C (enc (andL (fET (enc fl W)) (pB (fET C) (fET (sET C)) (sET (sET C))
        (tk (fET (sET C)).length W))) (dp (fET (sET C)).length W)) := by
      unfold stB; rw [fET_enc C (enc fl W), sET_enc C (enc fl W), sET_enc fl W]
    obtain ⟨fl', W', h1, h2, h3⟩ := stB_shape i C (andL (fET (enc fl W)) (pB (fET C) (fET (sET C)) (sET (sET C))
        (tk (fET (sET C)).length W))) (dp (fET (sET C)).length W) rfl
    refine ⟨fl', W', ?_, h2, Nat.le_trans h3 (Found.Owf337.dp_le _ W)⟩
    show iterL stB i (stB (enc C (enc fl W))) = _
    rw [e]; exact h1

theorem iter_stB (N1 Q : List Bool) (L : Nat) : forall (l : Nat) (W : List Bool) (b : Bool),
    iterL stB l (enc (enc N1 (enc (tr L) Q)) (enc [b] W)) = enc (enc N1 (enc (tr L) Q))
      (enc [b && blk (fun w => rdW (pB N1 (tr L) Q w) 0) L l W] (dropN L l W))
  | 0, W, b => by
    show enc _ (enc [b] W) = enc _ (enc [b && true] W)
    rw [and_true']
  | l + 1, W, b => by
    show iterL stB l (stB (enc (enc N1 (enc (tr L) Q)) (enc [b] W))) = _
    rw [stB_val, rdW_bit, iter_stB N1 Q L l, band_assoc]
    rfl

def x0B (z : List Bool) : List Bool := enc (fET (sET z)) (enc [true] (sET (sET z)))

/-- **The l-block test with the end test.** -/
def blocksF (z : List Bool) : List Bool :=
  andL (fET (sET (iterL stB (fET z).length (x0B z)))) (tr (bitv (beqL (sET (sET (iterL stB (fET z).length (x0B z)))) [])))

theorem beqL_nil (W : List Bool) : beqL W [] = nilB W := by cases W <;> rfl

theorem blocksF_val (N1 Q W : List Bool) (l L : Nat) :
    rdW (blocksF (enc (tr l) (enc (enc N1 (enc (tr L) Q)) W))) 0 =
      blocksOK (fun w => rdW (pB N1 (tr L) Q w) 0) L l W := by
  unfold blocksF x0B
  rw [fET_enc, sET_enc, fET_enc, sET_enc, Found.Owf147.tr_len, iter_stB, sET_enc, fET_enc, sET_enc, andL_gen, rdW_bit,
    rdW_bit, bitv_tr, beqL_nil, blocks_split]
  show ((true && _) && _) = _
  rfl

theorem cf_stB : CompF T stB := by
  have cC : CompF T (fun st => fET (fET st)) := Found.Pnp1013.cf_fs fET fET cf_fET cf_fET
  have cLt : CompF T (fun st => fET (sET (fET st))) := Found.Pnp1013.cf_fs fET (fun y => fET (sET y)) cf_fET (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET)
  have cQ : CompF T (fun st => sET (sET (fET st))) := Found.Pnp1013.cf_fs fET (fun y => sET (sET y)) cf_fET (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET)
  have cW : CompF T (fun st => sET (sET st)) := Found.Pnp1013.cf_fs sET sET cf_sET cf_sET
  have cF : CompF T (fun st => fET (sET st)) := Found.Pnp1013.cf_fs sET fET cf_sET cf_fET
  have cK : CompF T (fun st => tr (fET (sET (fET st))).length) := Found.Pnp1057.cf_len _ cLt
  have cTk : CompF T (fun st => tk (fET (sET (fET st))).length (sET (sET st))) :=
    Found.Owf275.cf_tk2 T _ _ cK cW (fun st => (fET (sET (fET st))).length) (fun _ _ => rfl)
  have cDp : CompF T (fun st => dp (fET (sET (fET st))).length (sET (sET st))) :=
    Found.Owf275.cf_dp2 T _ _ cK cW (fun st => (fET (sET (fET st))).length) (fun _ _ => rfl)
  exact Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp2672.cf_andL _ _ cF (Found.Pnp2673.cf_pB _ _ _ _ cC cLt cQ cTk)) cDp)

theorem cf_x0B : CompF T x0B :=
  Found.Owf274.cf_cons2 T _ _ (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET)
    (Found.Owf274.cf_cons2 T _ _ (Found.Pnp271.cf_const T [true]) (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET))

theorem cf_itB : CompF T (fun z => iterL stB (fET z).length (x0B z)) :=
  Found.Owf229.cf_iterG T T stB x0B (fun z => tr (fET z).length) (fun z => (fET z).length) cf_stB cf_x0B
    (Found.Pnp1057.cf_len fET cf_fET) (fun _ _ => rfl) (.add (.mul (.c 3) .x) (.c 6)) (fun z _ i _ => by
      refine ⟨True.intro, ?_⟩
      obtain ⟨fl', W', e, h1, h2⟩ := stB_shape i (fET (sET z)) [true] (sET (sET z)) rfl
      show (iterL stB i (enc (fET (sET z)) (enc [true] (sET (sET z))))).length ≤ 3 * z.length + 6
      rw [e, Found.Owf140.enc_len, Found.Owf140.enc_len, h1]
      have hC : (fET (sET z)).length ≤ z.length := Nat.le_trans (fET_le _) (sET_le z)
      have hW : W'.length ≤ z.length := Nat.le_trans h2 (Nat.le_trans (sET_le _) (sET_le z))
      have e2 : 3 * z.length + 6 = z.length + z.length + 2 + (1 + 1 + 2 + z.length) := by lib_nat
      rw [e2]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hC hC) 2) (Nat.add_le_add_left hW _))

/-- **The l-block test is computed on every string.** -/
theorem cf_blocksF : CompF T blocksF := by
  have cR := cf_itB
  have cA : CompF T (fun z => fET (sET (iterL stB (fET z).length (x0B z)))) :=
    Found.Pnp1013.cf_fs (fun z => iterL stB (fET z).length (x0B z)) (fun y => fET (sET y)) cR (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET)
  have cB : CompF T (fun z => tr (bitv (beqL (sET (sET (iterL stB (fET z).length (x0B z)))) []))) :=
    Found.Owf310.cf_eq2 T _ _ (Found.Pnp1013.cf_fs (fun z => iterL stB (fET z).length (x0B z)) (fun y => sET (sET y)) cR
      (Found.Pnp1013.cf_fs sET sET cf_sET cf_sET)) (Found.Pnp271.cf_const T [])
  exact Found.Pnp2672.cf_andL _ _ cA cB

end Found.Pnp2674

#print axioms Found.Pnp2674.blocks_split
#print axioms Found.Pnp2674.stB_val
#print axioms Found.Pnp2674.stB_shape
#print axioms Found.Pnp2674.iter_stB
#print axioms Found.Pnp2674.beqL_nil
#print axioms Found.Pnp2674.blocksF_val
#print axioms Found.Pnp2674.cf_stB
#print axioms Found.Pnp2674.cf_x0B
#print axioms Found.Pnp2674.cf_itB
#print axioms Found.Pnp2674.cf_blocksF
