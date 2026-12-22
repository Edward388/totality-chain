/-
  T330 piece 2481. found/Pnp2481 -- W37 tool (b'), step 4: the exact input length of the IP -> Sigma_3 template.
  |tI m W| = W + 2 + 2(7m + 4) + (2 + 2W)(19m + 4) (len_tI), so with 2^W about 2m + 4 the input length is
  N = Theta(m log m) and Pnp2480.sig3_sparse reads: a decider of Sig3Lang whose F_3 table on length N is a sum of
  B characters has B + 1 >= 4^m = 2^(Omega(N / log N)) (sig3_sparseN).
    * len_tLit, len_tCl, len_tCnf, litN_chain, clN_chain, len_tI, sig3_sparseN.
  CIC dependence: none.
-/
import found.Pnp2480
import lib.acc.AccBinLen
import lib.Semi
namespace Found.Pnp2481
set_option autoImplicit false
open LibAccBinCnf (TLit tLitB tClB tCnfB cst)
open LibAccBinLen (litN litN_mapmap)
open LibAccNechCount (len_map)
open LibAccNechED (lenApp)
open Found.Pnp2479 (chainI iT tI)

theorem len_tLit (W : Nat) (l : TLit) : (tLitB W l).length = 1 + (W + W) := by
  show (cst (LibAccHadAgree.binT W l.2.1 ++ LibAccHadAgree.binT W l.2.2)).length + 1 = 1 + (W + W)
  rw [LibAccBinCnf.len_cst, lenApp, LibAccHadAgree.len_binT, LibAccHadAgree.len_binT, Nat.add_comm]

theorem len_tCl (W : Nat) : forall c : List TLit, (tClB W c).length = 1 + c.length * (2 + (W + W))
  | [] => by show 1 = 1 + 0 * _; rw [Nat.zero_mul]
  | l :: c => by
    show (tLitB W l ++ tClB W c).length + 1 = 1 + (c.length + 1) * (2 + (W + W))
    rw [lenApp, len_tLit, len_tCl W c]
    generalize c.length = a; generalize W + W = e; lib_nat

theorem len_tCnf (W : Nat) : forall T : List (List TLit), (tCnfB W T).length = 1 + 2 * T.length + (2 + (W + W)) * litN T
  | [] => rfl
  | c :: T => by
    show (tClB W c ++ tCnfB W T).length + 1 = 1 + 2 * (T.length + 1) + (2 + (W + W)) * (c.length + litN T)
    rw [lenApp, len_tCl, len_tCnf W T]
    generalize c.length = a; generalize T.length = b; generalize litN T = d; generalize W + W = e; lib_nat

theorem clN_chain : forall (k r q : Nat), (chainI r q k).length = 7 * k + 1
  | 0, _, _ => rfl
  | k + 1, r, q => by
    show (chainI (r + 2) (q + 2) k).length + 7 = 7 * (k + 1) + 1
    rw [clN_chain k (r + 2) (q + 2)]; lib_nat

theorem litN_chain : forall (k r q : Nat), litN (chainI r q k) = 19 * k + 1
  | 0, _, _ => rfl
  | k + 1, r, q => by
    show 2 + (2 + (3 + (3 + (3 + (3 + (3 + litN (chainI (r + 2) (q + 2) k))))))) = 19 * (k + 1) + 1
    rw [litN_chain k (r + 2) (q + 2)]; lib_nat

/-- **Exact input length of the IP template.** -/
theorem len_tI (m W : Nat) : (tI m W).length = W + 2 + 2 * (7 * m + 4) + (2 + (W + W)) * (19 * m + 4) := by
  show (cst (LibAccSig3Bin.hdr W) ++ tCnfB W (LibAccMcsp.mapB (LibAccMcsp.mapB LibAccSig3Bin.shT) (iT m))).length = _
  rw [lenApp, LibAccBinCnf.len_cst, LibAccSig3Bin.len_hdr, len_tCnf, len_map, litN_mapmap]
  have h1 : (iT m).length = 7 * m + 4 := by
    show (chainI 0 2 m).length + 3 = _
    rw [clN_chain]
  have h2 : litN (iT m) = 19 * m + 4 := by
    show 1 + (1 + (1 + litN (chainI 0 2 m))) = _
    rw [litN_chain]; lib_nat
  rw [h1, h2]
  generalize 7 * m + 4 = a; generalize (2 + (W + W)) * (19 * m + 4) = b; lib_nat

/-- **Sig3Lang needs 4^m characters on input length W + 2 + 2(7m+4) + (2W+2)(19m+4).** -/
theorem sig3_sparseN (L : List Bool -> Bool)
    (hL : forall y, (L y = true -> LibAccSig3Bin.Sig3Lang y) /\ (LibAccSig3Bin.Sig3Lang y -> L y = true))
    (m W : Nat) (hW : m + m + 4 <= 2 ^ W) (Ls : List (Prod Found.Pnp2466.Z3 (Nat -> Bool)))
    (hs : forall y : List Bool, y.length = W + 2 + 2 * (7 * m + 4) + (2 + (W + W)) * (19 * m + 4) ->
      Found.Pnp2468.emb (L y) = Found.Pnp2469.sumF (W + 2 + 2 * (7 * m + 4) + (2 + (W + W)) * (19 * m + 4)) Ls
        (LibAccEwAF2.asgB y)) :
    2 ^ Found.Pnp2475.dbl m <= Ls.length + 1 :=
  Found.Pnp2480.sig3_sparse L hL m W hW Ls (by rw [len_tI]; exact hs)

end Found.Pnp2481

#print axioms Found.Pnp2481.len_tLit
#print axioms Found.Pnp2481.len_tCl
#print axioms Found.Pnp2481.len_tCnf
#print axioms Found.Pnp2481.clN_chain
#print axioms Found.Pnp2481.litN_chain
#print axioms Found.Pnp2481.len_tI
#print axioms Found.Pnp2481.sig3_sparseN
