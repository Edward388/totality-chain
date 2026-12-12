/-
  T330 piece 303. found/Pnp303 -- binary codes of unary counts, and the acceptance clause
  (route W, step W4c (2)).

  binB L n is n increments of the zero word of length L. If L and n are given in unary by
  programs and L is at most the input length, one program computes binB L n (cf_binU: the
  increments keep the length). With it the acceptance clause of the tableau of depth 2^L1 is
  computed from enc (tr L1) z for every L1 (gpos, cf_gpos, gpos_val): the clause
  posCl (2^L1) [(1, N), (2, N)] of Pnp287 coded with width L1 + 1, for a fixed bit N.
    * iter_len, cf_binU, enc_fst_le, gpos, gpos_val, cf_gpos.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp302
import found.Pnp287

namespace Found.Pnp303

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2 V)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono IsE)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf295 (val)
open Found.Owf308 (inc inc_len cf_inc binB binB_len binB_val)
open Found.Pnp253 (trk)
open Found.Pnp270 (encCl)
open Found.Pnp271 (cf_const)
open Found.Pnp272 (cmpl cf_cmpl)
open Found.Pnp287 (posCl)
open Found.Pnp297 (bin_of)
open Found.Pnp299 (zs_cmpl)
open Found.Pnp300 (WP fE_tr)
open Found.Pnp302 (top_val zs_len' len_snoc)

theorem iter_len : forall (i : Nat) (q : List Bool), (iterL inc i q).length = q.length
  | 0, _ => rfl
  | i + 1, q => (iter_len i (inc q)).trans (inc_len q)

/-- The L-bit code of n, from unary L and n. -/
theorem cf_binU (P : List Bool -> Prop) (Lf nf : List Bool -> Nat) (cL : CompF P (fun z => tr (Lf z)))
    (cN : CompF P (fun z => tr (nf z))) (hL : forall z, P z -> Lf z <= z.length) :
    CompF P (fun z => binB (Lf z) (nf z)) := by
  have c0 : CompF P (fun z => zs (Lf z)) :=
    cf_ext P _ _ (cf_cmpl P _ cL) (fun z _ => (zs_cmpl (Lf z)).symm)
  exact Found.Owf229.cf_iterG P (fun _ => True) inc (fun z => zs (Lf z)) (fun z => tr (nf z)) nf
    (cf_inc _) c0 cN (fun _ _ => rfl) .x (fun z hz i _ => And.intro True.intro (by
      show (iterL inc i (zs (Lf z))).length <= z.length
      rw [iter_len, zs_len']
      exact hL z hz))

theorem enc_fst_le (x r : List Bool) : x.length + 1 <= (enc x r).length := by
  rw [Found.Owf140.enc_len]
  exact Nat.le_trans (Nat.le_add_left (x.length + 1) x.length)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_succ 1) _) (Nat.le_add_right _ _))

/-- The acceptance-clause generator for the fixed bit N. -/
def gpos (N w : List Bool) : List Bool :=
  enc (enc [true] (enc (cmpl (fE w) ++ [true]) (enc (binB ((fE w).length + 1) 1) N))) [] ++
    (enc (enc [true] (enc (cmpl (fE w) ++ [true]) (enc (binB ((fE w).length + 1) 2) N))) [] ++ [])

theorem gpos_val (n L1 : Nat) (z : List Bool) :
    gpos (tr n) (enc (tr L1) z) = encCl (L1 + 1) (posCl (pow2 L1) [(1, n), (2, n)]) := by
  have h1 : fE (enc (tr L1) z) = tr L1 := fE_enc _ _
  have e0 : binB (L1 + 1) (pow2 L1) = zs L1 ++ [true] := by
    have b := bin_of (zs L1 ++ [true])
    rw [len_snoc, zs_len', top_val] at b
    exact b
  unfold gpos
  rw [h1, tr_len, zs_cmpl]
  show _ = enc (enc [true] (enc (binB (L1 + 1) (pow2 L1)) (enc (binB (L1 + 1) 1) (tr n)))) [] ++
    (enc (enc [true] (enc (binB (L1 + 1) (pow2 L1)) (enc (binB (L1 + 1) 2) (tr n)))) [] ++ [])
  rw [e0]

theorem cf_gpos (n : Nat) : CompF WP (gpos (tr n)) := by
  have hE : forall w, WP w -> IsE w := fun w h => match h with
    | Exists.intro L1 (Exists.intro z e) => Exists.intro (tr L1) (Exists.intro z e)
  have cL : CompF WP fE := cf_mono IsE WP fE Found.Owf219.cf_fst hE
  have cL1 : CompF WP (fun w => tr ((fE w).length + 1)) :=
    cf_ext WP _ _ (cf_app2 WP _ _ (cf_const WP [true]) cL) (fun w h => by
      show tr ((fE w).length + 1) = true :: fE w
      exact congrArg (List.cons true) (fE_tr w h).symm)
  have hL : forall w, WP w -> (fE w).length + 1 <= w.length := fun w h => match h with
    | Exists.intro L1 (Exists.intro z e) => by rw [e, fE_enc]; exact enc_fst_le _ _
  have cB1 := cf_binU WP (fun w => (fE w).length + 1) (fun _ => 1) cL1 (trk WP 1) hL
  have cB2 := cf_binU WP (fun w => (fE w).length + 1) (fun _ => 2) cL1 (trk WP 2) hL
  have cT : CompF WP (fun w => cmpl (fE w) ++ [true]) := cf_app2 WP _ _ (cf_cmpl WP fE cL) (cf_const WP [true])
  have cn : CompF WP (fun _ => tr n) := trk WP n
  have l1 := cf_cons2 WP _ _ (cf_cons2 WP _ _ (cf_const WP [true]) (cf_cons2 WP _ _ cT (cf_cons2 WP _ _ cB1 cn))) (cf_const WP [])
  have l2 := cf_cons2 WP _ _ (cf_cons2 WP _ _ (cf_const WP [true]) (cf_cons2 WP _ _ cT (cf_cons2 WP _ _ cB2 cn))) (cf_const WP [])
  exact cf_app2 WP _ _ l1 (cf_app2 WP _ _ l2 (cf_const WP []))

end Found.Pnp303

#print axioms Found.Pnp303.iter_len
#print axioms Found.Pnp303.cf_binU
#print axioms Found.Pnp303.enc_fst_le
#print axioms Found.Pnp303.gpos_val
#print axioms Found.Pnp303.cf_gpos
